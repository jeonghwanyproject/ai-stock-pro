from __future__ import annotations
import streamlit as st
import yfinance as yf
import FinanceDataReader as fdr
import json
import requests
import re
import os
import time
import urllib.parse
import zipfile
import io
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta
from bs4 import BeautifulSoup
import plotly.graph_objects as go
from plotly.subplots import make_subplots
from dotenv import load_dotenv
from langchain_openai import ChatOpenAI
from langchain_core.prompts import PromptTemplate
import pandas as pd
import csv
import math
from abc import ABC, abstractmethod
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from pathlib import Path

# ==========================================
# 0. 초기 설정 및 API 키 로드
# ==========================================
load_dotenv()
st.set_page_config(layout="wide", page_title="AI 리서치 워크스테이션 (Pro)")

st.markdown("""
    <style>
        .block-container { padding-top: 2.4rem; padding-bottom: 1rem; }
    </style>
""", unsafe_allow_html=True)

st.markdown("### 🏛️ AI 투자 의사결정 워크스테이션 [PRO v2.25 · 안전장치]")


# >>> ENGINE-SHARED START  (engine.py 가 여기부터 아래 END 표시까지 그대로 읽어서 씁니다. 이 표시 줄은 지우지 마세요)
# ╔══════════════════════════════════════════════════════════════════════╗
# ║ v2.4.1 안전장치 (원래 bot_v2/ 폴더와 app_safety.py 였던 코드를 이 파일에 합침) ║
# ║ 규칙 숫자를 바꾸려면 아래 "class C" 안의 값만 고치면 됩니다.              ║
# ╚══════════════════════════════════════════════════════════════════════╝

# ───────────── 설정 (모든 규칙 숫자) ─────────────
# v2.25: 내 매매기준(⚙️) 값이 있으면 C.이름 을 읽을 때 그 값을 돌려줌 (없으면 아래 기본값 그대로)
import threading as _rules_threading
_RULES_TL = _rules_threading.local()     # 앱: 접속한 사람(스레드)마다 따로
_RULES_GLOBAL = {}                       # 엔진: 프로그램 전체


class _RulesMeta(type):
    def __getattribute__(cls, name):
        if name[:1] != "_":
            ov = getattr(_RULES_TL, "ov", None)
            if ov is None:
                ov = _RULES_GLOBAL
            if name in ov:
                return ov[name]
        return type.__getattribute__(cls, name)


class C(metaclass=_RulesMeta):
    # ───────────── 감시 종목 (yfinance 코드 → 이름) ─────────────
    WATCHLIST = {
        "005930.KS": "삼성전자",
        "000660.KS": "SK하이닉스",
        "035420.KS": "NAVER",
        "005380.KS": "현대차",
        "068270.KS": "셀트리온",
    }
    MARKET_INDEX = "^KS11"          # 시장 필터 기준 지수 (KOSPI). 코스닥 위주면 "^KQ11"

    # ───────────── 계좌 · 비용 (한국 시장) ─────────────
    START_CASH = 10_000_000          # 모의 시작 자금 (원)
    FEE = 0.00015                    # 매매 수수료 편도 0.015% (증권사마다 다름, 토스 이벤트 요율 확인)
    SELL_TAX = 0.0020                # 매도 세금: 2026년 코스피 거래세 0.05% + 농특세 0.15% = 0.20%, 코스닥 0.20%
    SLIPPAGE = 0.001                 # 체결 미끄러짐 가정 0.1%
    PRICE_LIMIT = 0.30               # 상하한가 ±30%
    LIMIT_UP_BUFFER = 0.29           # 전일 대비 +29% 이상이면 상한가 근처로 보고 매수 금지

    # ───────────── ① 서킷브레이커 (계좌 단위 손실 제한) ─────────────
    DAILY_LOSS_LIMIT = -0.02         # 오늘 시작 자산 대비 -2%
    WEEKLY_LOSS_LIMIT = -0.05        # 이번 주 시작 자산 대비 -5%
    MONTHLY_LOSS_LIMIT = -0.08       # 이번 달 시작 자산 대비 -8%
    LOSING_STREAK = 2                # 연속 손실 거래 수
    STREAK_COOLDOWN_HOURS = 24       # 연속 손실 후 신규 진입 쉬는 시간

    # ───────────── ② 주문 전 게이트 ─────────────
    MAX_WEIGHT = 0.20                # 종목당 최대 비중 20%
    MIN_CASH_RATIO = 0.20            # 현금 20% 의무 보유
    MAX_CHASE_ABOVE_PIVOT = 0.02     # 피벗(돌파 기준가) 위 2% 넘으면 추격 금지
    MIN_REWARD_RISK = 2.0            # 목표가까지 손익비 최소 2R
    MAX_ORDER_KRW = 3_000_000        # 1회 주문 한도 (원). 실계좌 연결 초기엔 더 낮추길 권장
    ORDER_LOCK_MINUTES = 30          # 같은 종목 주문 후 잠금 시간 (중복 주문 방지)
    REENTRY_COOLDOWN_DAYS = 5        # 손절한 종목은 5일간 재진입 금지 (복수 매매 방지)
    STALE_DATA_DAYS = 4              # 마지막 시세가 이 일수보다 오래되면 데이터 불완전

    # ───────────── ③ 포지션 사이저 ─────────────
    RISK_PER_TRADE = 0.005           # 거래당 계좌의 0.5%만 위험에 노출
    MAX_OPEN_RISK = 0.06             # 모든 보유 종목 손절 시 합계 손실 상한 6%
    ATR_PERIOD = 14
    ATR_STOP_MULT = 2.0              # 손절 = 진입가 - 2×ATR
    MIN_STOP_PCT = 0.03              # 손절폭 최소 3% (너무 촘촘하면 잡음에 털림)
    MAX_STOP_PCT = 0.08              # 손절폭이 8%를 넘는 종목은 진입하지 않음

    # ───────────── ④ 청산 매니저 ─────────────
    HARD_STOP_PCT = 0.08             # 칼손절: 장중 저가가 진입가 -8%에 닿으면 즉시 정리
    TARGET1_R = 2.0                  # 1차 목표 = 진입가 + 2R
    TARGET1_SELL_FRACTION = 0.5      # 1차 목표에서 절반 매도, 손절선은 본전으로
    TRAIL_ATR_MULT = 2.5             # 1차 목표 이후 트레일링 스탑 = 최고 종가 - 2.5×ATR
    TIMEOUT_DAYS = 3                 # 3거래일 동안
    TIMEOUT_MIN_R = 0.5              # 최고 종가가 +0.5R에도 못 가면 미반응으로 정리

    # ───────────── ⑤ 시장 필터 (위험 점수 0~100) ─────────────
    DIST_DAY_LOOKBACK = 25           # 최근 25거래일
    DIST_DAY_DROP = -0.002           # 지수 -0.2% 이상 하락 + 거래량 증가 = 분배일
    # 점수 구간 → (국면 이름, 신규 매수 위험 배수)
    REGIME_ZONES = [
        (25, "GREEN", 1.0),          # 0~25: 정상
        (45, "YELLOW", 0.75),        # 26~45: 주의, 위험 75%로 축소
        (65, "ORANGE", 0.5),         # 46~65: 경계, 50%로 축소 + 사람 검토 필요
        (100, "RED", 0.0),           # 66~100: 신규 매수 중단 + 보유 종목 청산 검토
    ]

    # ───────────── 신호 · AI ─────────────
    PIVOT_LOOKBACK = 20              # 피벗 = 직전 20일 최고가
    USE_AI_DEFAULT = False
    CLAUDE_MODEL = "claude-opus-5-5"

    # ───────────── 파일 위치 ─────────────
    DATA_DIR = Path(__file__).resolve().parent / "data"
    PAPER_ACCOUNT_FILE = DATA_DIR / "paper_account.json"   # 모의 계좌 (현금·보유)
    STATE_FILE = DATA_DIR / "bot_state.json"               # 봇 상태 (손절선·스냅샷·잠금)
    TRADES_FILE = DATA_DIR / "trades.csv"                  # 체결 기록
    SIGNALS_FILE = DATA_DIR / "signals.csv"                # 신호 사후 기록 (채택·거절 모두)
    RUN_LOCK_FILE = DATA_DIR / "run.lock"                  # 동시 실행 방지


# ───────────── v2.25 ⚙️ 내 매매기준 (계좌마다 다르게) ─────────────
# 앱 '⚙️ 내 매매기준' 화면에서 저장 → app_data/accounts/<계좌>/my_rules.json
# 파일이 없거나 값이 이상하면 → 아래 기본값(지금까지 쓰던 숫자). 범위를 벗어난 값은 최소~최대로 잘라서 씀.
# 앱(여러 친구가 동시에 접속)에서는 '그 사람 화면'에만, 엔진에서는 엔진 전체에 적용돼요.

USER_RULES_FILE = "my_rules.json"
# key, 묶음, 이름, 단위(%면 화면에 ×100), 기본값, 최소, 최대, 한 칸, 설명
USER_RULE_SPECS = [
    ("max_weight", "💰 돈 나누기", "한 종목에 최대", "%", 0.20, 0.05, 0.30, 0.01,
     "한 종목을 계좌의 몇 %까지 살지. 작을수록 여러 종목에 나눠 담아요."),
    ("min_cash", "💰 돈 나누기", "항상 남겨 둘 현금", "%", 0.20, 0.0, 0.50, 0.05,
     "이만큼은 늘 현금으로 둬요. 클수록 안전하지만 덜 벌어요."),
    ("risk_per_trade", "💰 돈 나누기", "한 번 매매에 걸 위험", "%", 0.005, 0.002, 0.015, 0.001,
     "손절에 걸리면 계좌의 몇 %를 잃을지. 이걸로 사는 수량이 정해져요."),
    ("max_new_per_day", "💰 돈 나누기", "하루 새로 살 최대 종목 수", "개", 5, 1, 10, 1,
     "엔진이 하루에 새로 사는 종목 수 상한이에요."),
    ("hard_stop", "🛑 손절·익절", "칼손절 (산 값에서 빠지면 바로 팔기)", "%", 0.08, 0.03, 0.15, 0.01,
     "이만큼 빠지면 무조건 팔아요. 손절폭이 이보다 넓은 종목은 아예 안 사요."),
    ("target1_r", "🛑 손절·익절", "1차 익절 위치 (손절폭의 몇 배)", "배", 2.0, 1.0, 4.0, 0.5,
     "손절폭이 5%고 2배면 +10%에서 1차 익절해요."),
    ("target1_sell", "🛑 손절·익절", "1차 익절 때 팔 비율", "%", 0.5, 0.25, 1.0, 0.25,
     "1차 익절 가격에서 보유 수량 중 이만큼 팔아요. 나머지는 트레일링으로 따라가요."),
    ("trail_atr", "🛑 손절·익절", "트레일링 여유 (ATR 몇 배)", "배", 2.5, 1.5, 4.0, 0.5,
     "1차 익절 뒤 최고가에서 이만큼 내려오면 팔아요. 클수록 오래 들고 가요."),
    ("timeout_days", "🛑 손절·익절", "반응 없으면 며칠 뒤 정리", "일", 3, 2, 10, 1,
     "산 뒤 이 기간 동안 거의 안 오르면 정리해요."),
    ("daily_loss", "🌧️ 시장이 나쁠 때", "하루 손실이 이만큼이면 그날 매매 정지", "%", 0.02, 0.01, 0.05, 0.005,
     "오늘 시작 자산 대비 손실 한도예요 (서킷브레이커)."),
    ("crash_stop", "🌧️ 시장이 나쁠 때", "코스피가 이만큼 빠지면 그날 새 매수 멈춤", "%", 0.015, 0.005, 0.04, 0.005,
     "장중 코스피 하락폭 기준이에요."),
    ("breadth_min", "🌧️ 시장이 나쁠 때", "시장 폭이 이 % 넘으면 관망 날도 매매", "%", 0.40, 0.25, 0.70, 0.05,
     "50일선 위 종목 비율이에요. 높일수록 까다롭게 골라요."),
    ("flip_size", "🌧️ 시장이 나쁠 때", "관망→매매로 바뀐 날 비중", "%", 0.5, 0.25, 1.0, 0.25,
     "평소 수량의 몇 %만 살지."),
    ("scout_size", "🌧️ 시장이 나쁠 때", "관망일 정찰 비중 (0이면 안 함)", "%", 0.5, 0.0, 1.0, 0.25,
     "관망인 날에도 스캐너 돌파 종목을 평소의 몇 %만큼 사 볼지."),
    ("use_scanner", "🔎 종목 고르기 (장중 스캐너)", "장중 스캐너 돌파 종목도 사기", "bool", True, None, None, None,
     "끄면 아침 계획 종목만 사요 (스캐너 알림은 계속 와요)."),
    ("use_leaders", "🔎 종목 고르기 (장중 스캐너)", "시장 폭 좋은 날 주도주도 사기", "bool", True, None, None, None,
     "끄면 주도주는 안 사요."),
    ("scan_vcp_min", "🔎 종목 고르기 (장중 스캐너)", "VCP 점수 최소", "점", 50, 30, 80, 5,
     "높일수록 모양이 더 예쁜 종목만 골라요 (덜 사요)."),
    ("scan_vol_min", "🔎 종목 고르기 (장중 스캐너)", "거래량 최소 (평소의 몇 배)", "배", 1.5, 1.0, 3.0, 0.1,
     "돌파할 때 거래량이 평소보다 이만큼 많아야 해요."),
    ("scan_max_add", "🔎 종목 고르기 (장중 스캐너)", "스캐너로 하루 추가할 최대 종목 수", "개", 2, 0, 5, 1,
     "0이면 스캐너 종목은 안 사요."),
    ("exclude", "🔎 종목 고르기 (장중 스캐너)", "절대 안 살 종목 (6자리 코드, 쉼표로)", "list", [], None, None, None,
     "예: 005930, 000660 — 여기 적은 종목은 엔진이 안 사요."),
]
USER_RULE_DEFAULTS = {s[0]: s[4] for s in USER_RULE_SPECS}
USER_RULE_PRESETS = {
    "🐢 안전형": {"max_weight": 0.10, "min_cash": 0.40, "risk_per_trade": 0.003, "max_new_per_day": 2,
                 "hard_stop": 0.06, "target1_r": 2.0, "target1_sell": 0.5, "trail_atr": 2.0, "timeout_days": 3,
                 "daily_loss": 0.01, "crash_stop": 0.01, "breadth_min": 0.50, "flip_size": 0.25, "scout_size": 0.0,
                 "scan_vcp_min": 60, "scan_vol_min": 2.0, "scan_max_add": 1},
    "⚖️ 기본": dict(USER_RULE_DEFAULTS),
    "🐇 공격형": {"max_weight": 0.25, "min_cash": 0.10, "risk_per_trade": 0.008, "max_new_per_day": 6,
                 "hard_stop": 0.10, "target1_r": 2.5, "target1_sell": 0.25, "trail_atr": 3.0, "timeout_days": 5,
                 "daily_loss": 0.03, "crash_stop": 0.025, "breadth_min": 0.35, "flip_size": 0.75, "scout_size": 0.75,
                 "scan_vcp_min": 40, "scan_vol_min": 1.3, "scan_max_add": 3},
}


def clean_user_rules(raw) -> dict:
    """저장된 값 → 기본값 위에 덮고, 범위 밖이면 잘라 냄. 이상한 값은 기본값."""
    import re as _re
    out = dict(USER_RULE_DEFAULTS)
    raw = raw if isinstance(raw, dict) else {}
    for key, _g, _n, unit, dft, lo, hi, step, _h in USER_RULE_SPECS:
        if key not in raw:
            continue
        v = raw[key]
        try:
            if unit == "bool":
                out[key] = bool(v)
            elif unit == "list":
                items = v if isinstance(v, list) else str(v).split(",")
                codes = []
                for x in items:
                    m = _re.search(r"\d{6}", str(x))
                    if m and m.group(0) not in codes:
                        codes.append(m.group(0))
                out[key] = codes[:50]
            else:
                f = float(v)
                if f != f:            # NaN
                    continue
                f = min(hi, max(lo, f))
                f = lo + round((f - lo) / step) * step
                f = min(hi, max(lo, f))
                out[key] = int(round(f)) if isinstance(dft, int) else round(f, 4)
        except Exception:
            pass
    return out


def user_rules_file(account: str) -> Path:
    return account_dir(account) / USER_RULES_FILE


def load_user_rules(account: str) -> dict:
    f = user_rules_file(account)
    try:
        if f.exists():
            d = json.loads(f.read_text(encoding="utf-8"))
            return clean_user_rules(d.get("rules", d) if isinstance(d, dict) else {})
    except Exception:
        pass
    return dict(USER_RULE_DEFAULTS)


def save_user_rules(account: str, rules: dict) -> dict:
    r = clean_user_rules(rules)
    f = user_rules_file(account)
    f.parent.mkdir(parents=True, exist_ok=True)
    tmp = f.with_suffix(".tmp")
    tmp.write_text(json.dumps({"version": 1, "saved_at": datetime.now().isoformat(timespec="seconds"),
                               "rules": r}, ensure_ascii=False, indent=1), encoding="utf-8")
    tmp.replace(f)
    return r


def user_rules_to_c(r: dict) -> dict:
    """내 매매기준 → class C 숫자들."""
    return {"MAX_WEIGHT": r["max_weight"], "MIN_CASH_RATIO": r["min_cash"], "RISK_PER_TRADE": r["risk_per_trade"],
            "HARD_STOP_PCT": r["hard_stop"], "MAX_STOP_PCT": r["hard_stop"],
            "TARGET1_R": r["target1_r"], "MIN_REWARD_RISK": min(2.0, r["target1_r"]),
            "TARGET1_SELL_FRACTION": r["target1_sell"], "TRAIL_ATR_MULT": r["trail_atr"],
            "TIMEOUT_DAYS": int(r["timeout_days"]), "DAILY_LOSS_LIMIT": -abs(r["daily_loss"])}


def set_user_rules(rules: dict | None, this_thread_only: bool = True):
    """C.MAX_WEIGHT 같은 값을 내 매매기준으로 바꿔 보이게 함.
    앱: this_thread_only=True → 지금 이 사람 화면(스레드)에만. 엔진: False → 엔진 전체."""
    ov = user_rules_to_c(clean_user_rules(rules)) if rules is not None else {}
    if this_thread_only:
        _RULES_TL.ov = ov
    else:
        _RULES_GLOBAL.clear()
        _RULES_GLOBAL.update(ov)


# ───────────── 브로커 (모의 계좌 · 토스증권 자리) · 호가 단위 ─────────────
# ───────────────────── 한국 시장 유틸 ─────────────────────
def tick_size(price: float) -> int:
    """KRX 호가 단위 (2023년 개편 기준, 코스피·코스닥 공통)."""
    for limit, tick in ((2_000, 1), (5_000, 5), (20_000, 10), (50_000, 50),
                        (200_000, 100), (500_000, 500)):
        if price < limit:
            return tick
    return 1_000


def round_to_tick(price: float, up: bool = False) -> float:
    t = tick_size(price)
    return float((math.ceil if up else math.floor)(price / t) * t)


def to_krx_code(ticker: str) -> str:
    """'005930.KS' → '005930'. 토스 API가 다른 형식(예: 'A005930')을 쓰면 여기만 고치면 됩니다."""
    return ticker.split(".")[0]


# ───────────────────── 공통 자료형 ─────────────────────
@dataclass
class Position:
    qty: int
    avg_price: float


@dataclass
class OrderRequest:
    ticker: str
    side: str            # "BUY" | "SELL"
    qty: int
    price: float         # 지정가 기준가 (모의에서는 이 가격 ± 슬리피지로 체결)
    memo: str = ""


@dataclass
class OrderResult:
    ok: bool
    filled_qty: int = 0
    fill_price: float = 0.0
    cost: float = 0.0     # 수수료 + 세금 (원)
    message: str = ""
    order_id: str = ""


class Broker(ABC):
    """증권사 공통 인터페이스. 새 증권사를 붙일 때 이 6개만 구현하면 됩니다."""
    name = "base"

    @abstractmethod
    def get_cash(self) -> float: ...

    @abstractmethod
    def get_positions(self) -> dict[str, Position]: ...

    @abstractmethod
    def get_open_orders(self) -> list[dict]:
        """미체결 주문 목록. 각 항목에 최소 'ticker' 키. 중복 주문 잠금에 사용."""

    @abstractmethod
    def place_order(self, order: OrderRequest) -> OrderResult: ...

    def equity(self, prices: dict[str, float]) -> float:
        pos = self.get_positions()
        return self.get_cash() + sum(p.qty * prices.get(t, p.avg_price) for t, p in pos.items())

    def save(self) -> None:
        """상태를 저장할 필요가 있는 브로커만 구현 (모의 계좌)."""


# ───────────────────── 모의 계좌 ─────────────────────
@dataclass
class PaperBroker(Broker):
    cash: float = C.START_CASH
    positions: dict = field(default_factory=dict)    # ticker -> {"qty", "avg_price"}
    persist: bool = True                              # 백테스트에서는 False
    name: str = "paper"
    log_trades: bool = True
    now: datetime | None = None                       # 백테스트용 가상 시각

    @classmethod
    def load(cls) -> "PaperBroker":
        if C.PAPER_ACCOUNT_FILE.exists():
            d = json.loads(C.PAPER_ACCOUNT_FILE.read_text(encoding="utf-8"))
            return cls(cash=d["cash"], positions=d["positions"])
        return cls()

    def save(self) -> None:
        if not self.persist:
            return
        C.DATA_DIR.mkdir(parents=True, exist_ok=True)
        C.PAPER_ACCOUNT_FILE.write_text(json.dumps(
            {"cash": self.cash, "positions": self.positions}, ensure_ascii=False, indent=2),
            encoding="utf-8")

    def get_cash(self) -> float:
        return self.cash

    def get_positions(self) -> dict[str, Position]:
        return {t: Position(int(p["qty"]), float(p["avg_price"])) for t, p in self.positions.items()}

    def get_open_orders(self) -> list[dict]:
        return []   # 모의 계좌는 즉시 체결

    def place_order(self, o: OrderRequest) -> OrderResult:
        if o.qty <= 0:
            return OrderResult(False, message="수량 0")
        if o.side == "BUY":
            px = round_to_tick(o.price * (1 + C.SLIPPAGE), up=True)
            fee = o.qty * px * C.FEE
            total = o.qty * px + fee
            if total > self.cash:
                return OrderResult(False, message="현금 부족")
            self.cash -= total
            old = self.positions.get(o.ticker)
            if old:
                q = old["qty"] + o.qty
                old["avg_price"] = (old["qty"] * old["avg_price"] + o.qty * px) / q
                old["qty"] = q
            else:
                self.positions[o.ticker] = {"qty": o.qty, "avg_price": px}
            res = OrderResult(True, o.qty, px, fee)
        elif o.side == "SELL":
            pos = self.positions.get(o.ticker)
            if not pos or pos["qty"] < o.qty:
                return OrderResult(False, message="보유 수량 부족")
            px = round_to_tick(o.price * (1 - C.SLIPPAGE))
            cost = o.qty * px * (C.FEE + C.SELL_TAX)
            self.cash += o.qty * px - cost
            pos["qty"] -= o.qty
            if pos["qty"] == 0:
                del self.positions[o.ticker]
            res = OrderResult(True, o.qty, px, cost)
        else:
            return OrderResult(False, message=f"알 수 없는 주문 {o.side}")
        if self.log_trades:
            log_trade(self.now or datetime.now(), o, res)
        return res


def log_trade(when: datetime, o: OrderRequest, r: OrderResult) -> None:
    C.DATA_DIR.mkdir(parents=True, exist_ok=True)
    new = not C.TRADES_FILE.exists()
    with C.TRADES_FILE.open("a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        if new:
            w.writerow(["time", "side", "ticker", "name", "qty", "price", "cost", "memo"])
        w.writerow([when.strftime("%Y-%m-%d %H:%M"), o.side, o.ticker, C.WATCHLIST.get(o.ticker, ""),
                    r.filled_qty, round(r.fill_price), round(r.cost), o.memo])
    print(f"  [{o.side}] {C.WATCHLIST.get(o.ticker, o.ticker)} {r.filled_qty}주 @ {r.fill_price:,.0f}  {o.memo}")


# ───────────────────── 토스증권 자리 ─────────────────────
class TossBroker(Broker):
    """토스증권 Open API 연결용 뼈대. 함수 안의 TODO 만 채우면 봇 전체가 그대로 동작합니다.

    참고(2026-12 기준, 공식 문서로 꼭 다시 확인):
      - 기본 주소 https://openapi.tossinvest.com
      - 인증: POST /oauth2/token (client credentials) → access token
      - 계좌 관련 호출에는 X-Tossinvest-Account 헤더
      - 환경변수: TOSSINVEST_CLIENT_ID, TOSSINVEST_CLIENT_SECRET, TOSSINVEST_ACCOUNT
    키는 코드에 쓰지 말고 환경변수(또는 Streamlit Secrets)로만 넣으세요.
    """
    name = "toss"
    BASE_URL = "https://openapi.tossinvest.com"

    def __init__(self) -> None:
        self.client_id = os.environ.get("TOSSINVEST_CLIENT_ID", "")
        self.client_secret = os.environ.get("TOSSINVEST_CLIENT_SECRET", "")
        self.account = os.environ.get("TOSSINVEST_ACCOUNT", "")
        if not (self.client_id and self.client_secret and self.account):
            raise RuntimeError("TOSSINVEST_CLIENT_ID / _SECRET / _ACCOUNT 환경변수를 먼저 설정하세요.")
        self._token: str | None = None
        self._token_expiry: datetime | None = None

    # TODO ① 인증: requests.post(f"{BASE_URL}/oauth2/token", data={grant_type, client_id, client_secret})
    #          응답의 access_token, expires_in 을 저장하고 만료 전에 재발급.
    def _headers(self) -> dict:
        raise NotImplementedError("토스 인증 구현 필요: _headers()가 Authorization과 X-Tossinvest-Account를 돌려주게")

    # TODO ② 조회 (조회 API부터 붙여서 PaperBroker와 숫자가 맞는지 확인하는 것을 권장)
    def get_cash(self) -> float:
        raise NotImplementedError("토스 예수금(주문 가능 금액) 조회 구현 필요")

    def get_positions(self) -> dict[str, Position]:
        raise NotImplementedError("토스 보유 종목 조회 구현 필요: {'005930.KS': Position(qty, avg_price)} 형태로")

    def get_open_orders(self) -> list[dict]:
        raise NotImplementedError("토스 미체결 주문 조회 구현 필요: [{'ticker': '005930.KS', ...}]")

    # TODO ③ 주문: 아래 안전장치는 지우지 말고, 그 아래에 실제 호출을 넣으세요.
    def place_order(self, order: OrderRequest) -> OrderResult:
        if os.environ.get("BOT_LIVE") != "1":
            return OrderResult(False, message="BOT_LIVE=1 이 아니라 실주문 차단")
        if order.qty * order.price > C.MAX_ORDER_KRW:
            return OrderResult(False, message="1회 주문 한도 초과")
        raise NotImplementedError("토스 주문 API는 직접 구현하세요 (지정가, to_krx_code(order.ticker) 사용)")


def make_broker(kind: str) -> Broker:
    if kind == "paper":
        return PaperBroker.load()
    if kind == "toss":
        return TossBroker()
    raise ValueError(kind)


# ───────────── 시세 지표 · 매수 신호 · 시장 위험 점수 ─────────────
# ───────────────────── 시세 ─────────────────────
def fetch_prices(ticker: str, period: str = "1y") -> pd.DataFrame:
    import yfinance as yf
    df = yf.download(ticker, period=period, interval="1d", progress=False, auto_adjust=False)
    if isinstance(df.columns, pd.MultiIndex):
        df.columns = df.columns.get_level_values(0)
    return df.dropna(subset=["Open", "High", "Low", "Close"])


def add_indicators(df: pd.DataFrame) -> pd.DataFrame:
    df = df.copy()
    c = df["Close"]
    df["MA5"] = c.rolling(5).mean()
    df["MA20"] = c.rolling(20).mean()
    df["MA50"] = c.rolling(50).mean()
    delta = c.diff()
    gain = delta.clip(lower=0).rolling(14).mean()
    loss = (-delta.clip(upper=0)).rolling(14).mean()
    df["RSI"] = 100 - 100 / (1 + gain / loss.replace(0, 1e-9))
    df["VOL_RATIO"] = df["Volume"] / df["Volume"].rolling(20).mean()
    prev_close = c.shift(1)
    tr = pd.concat([df["High"] - df["Low"], (df["High"] - prev_close).abs(),
                    (df["Low"] - prev_close).abs()], axis=1).max(axis=1)
    df["ATR"] = tr.rolling(C.ATR_PERIOD).mean()
    df["PIVOT"] = df["High"].shift(1).rolling(C.PIVOT_LOOKBACK).max()   # 오늘 제외 직전 20일 고가
    df["CHG"] = c / prev_close - 1
    return df


def validate(df: pd.DataFrame | None, today: pd.Timestamp) -> str | None:
    """데이터가 믿을 만하면 None, 아니면 이유 문자열."""
    if df is None or df.empty:
        return "시세 없음"
    if len(df) < 60:
        return f"시세 {len(df)}일뿐 (60일 필요)"
    if (pd.Timestamp(today).normalize() - df.index[-1].normalize()).days > C.STALE_DATA_DAYS:
        return f"마지막 시세 {df.index[-1].date()} (오래됨)"
    last = df.iloc[-1]
    if pd.isna(last.get("ATR")) or last["Close"] <= 0:
        return "지표 계산 불가"
    # 상하한가 ±30%를 넘는 움직임은 액면분할·오류일 가능성 → 그날은 판단하지 않음
    if abs(last["CHG"]) > C.PRICE_LIMIT + 0.005:
        return f"전일 대비 {last['CHG']:.0%} (상하한가 초과, 분할·오류 의심)"
    return None


# ───────────────────── 매수 신호 ─────────────────────
def rule_signal(df: pd.DataFrame) -> str:
    """BUY / SELL / NONE.
    BUY : 5일선이 20일선 위 + 종가가 피벗(직전 20일 고가) 돌파 + RSI 50~75 + 거래량 1.2배 이상
    SELL: 5일선이 20일선을 하향 돌파 (데드크로스)"""
    if len(df) < 22:
        return "NONE"
    prev, now = df.iloc[-2], df.iloc[-1]
    if prev["MA5"] >= prev["MA20"] and now["MA5"] < now["MA20"]:
        return "SELL"
    if (now["MA5"] > now["MA20"] and now["Close"] > now["PIVOT"]
            and 50 <= now["RSI"] <= 75 and now["VOL_RATIO"] >= 1.2):
        return "BUY"
    return "NONE"


# ───────────────────── 시장 필터 ─────────────────────
@dataclass
class Regime:
    score: int | None               # 0~100, None 이면 판단 불가
    zone: str                       # GREEN / YELLOW / ORANGE / RED / UNKNOWN
    risk_mult: float                # 신규 매수 위험 배수
    reasons: list[str] = field(default_factory=list)

    def __str__(self) -> str:
        s = "?" if self.score is None else self.score
        return f"{self.zone}({s}점, 위험배수 {self.risk_mult:.2f}) " + "; ".join(self.reasons)


def distribution_days(idx: pd.DataFrame, lookback: int = C.DIST_DAY_LOOKBACK) -> int | None:
    """지수가 -0.2% 이상 하락하면서 거래량이 전일보다 늘어난 날 수. 거래량 없으면 None."""
    tail = idx.tail(lookback + 1)
    if "Volume" not in tail or (tail["Volume"].fillna(0) <= 0).mean() > 0.2:
        return None
    chg = tail["Close"].pct_change()
    vol_up = tail["Volume"] > tail["Volume"].shift(1)
    return int(((chg <= C.DIST_DAY_DROP) & vol_up).iloc[1:].sum())


def market_regime(idx: pd.DataFrame | None, today: pd.Timestamp | None = None) -> Regime:
    """지수 기반 간단 위험 점수. (market-top-detector 아이디어를 축약)
    분배일 최대 40 + 50일선 아래 20 + 200일선 아래 15 + 50일선 하락 15 + 고점 대비 -7% 이상 10"""
    if idx is None or len(idx) < 200:
        return Regime(None, "UNKNOWN", 0.0, ["지수 데이터 부족 → 신규 매수 중단"])
    if today is not None and (pd.Timestamp(today).normalize() - idx.index[-1].normalize()).days > C.STALE_DATA_DAYS:
        return Regime(None, "UNKNOWN", 0.0, ["지수 데이터 오래됨 → 신규 매수 중단"])
    c = idx["Close"]
    ma50, ma200 = c.rolling(50).mean(), c.rolling(200).mean()
    score, why = 0, []
    dd = distribution_days(idx)
    if dd is None:
        score += 15
        why.append("지수 거래량 없음(+15)")
    else:
        pts = min(40, dd * 7)
        score += pts
        why.append(f"분배일 {dd}개(+{pts})")
    if c.iloc[-1] < ma50.iloc[-1]:
        score += 20
        why.append("50일선 아래(+20)")
    if c.iloc[-1] < ma200.iloc[-1]:
        score += 15
        why.append("200일선 아래(+15)")
    if ma50.iloc[-1] < ma50.iloc[-6]:
        score += 15
        why.append("50일선 하락 중(+15)")
    off_high = c.iloc[-1] / c.tail(60).max() - 1
    if off_high <= -0.07:
        score += 10
        why.append(f"60일 고점 대비 {off_high:.0%}(+10)")
    score = min(100, score)
    for upper, zone, mult in C.REGIME_ZONES:
        if score <= upper:
            return Regime(score, zone, mult, why)
    return Regime(score, "RED", 0.0, why)


# ───────────── 봇 상태 저장 (손절선 · 기준 자산 · 잠금) ─────────────
@dataclass
class TradePlan:
    entry: float
    stop: float           # 종가 기준 손절선 (1차 목표 후 본전 → 트레일링으로 올라감)
    hard_stop: float      # 칼손절선 (장중 저가 기준)
    target1: float
    r: float              # 1R = 진입가 - 최초 손절선 (원)
    entry_date: str
    initial_qty: int
    highest_close: float
    bars_held: int = 0
    t1_done: bool = False
    realized: float = 0.0     # 부분 매도로 이미 확정한 손익 (원)
    signal_id: str = ""
    last_bar: str = ""        # 마지막으로 반영한 일봉 날짜 (하루 여러 번 실행해도 보유일은 하루만 증가)


@dataclass
class BotState:
    snapshots: dict = field(default_factory=dict)       # {"day": [key, equity], "week": ..., "month": ...}
    closed_trades: list = field(default_factory=list)   # [{"ticker","time","pnl","pnl_pct","reason"}]
    cooldown_until: str | None = None
    streak_counted_until: str | None = None             # 이 시각 이전 손실은 연속 손실 계산에서 제외
    order_locks: dict = field(default_factory=dict)     # ticker -> 만료 시각 ISO
    reentry_block: dict = field(default_factory=dict)   # ticker -> 재진입 가능 날짜 ISO
    plans: dict = field(default_factory=dict)           # ticker -> TradePlan(dict)
    last_equity: float | None = None                    # 직전 실행 종료 시 총자산 (새 기간의 기준점)

    # ── 저장/불러오기 ──
    @classmethod
    def load(cls, path=None) -> "BotState":
        """path 를 주면 그 파일을 사용 (앱에서 계좌별로 따로 저장할 때). 없으면 config.STATE_FILE."""
        p = path or C.STATE_FILE
        obj = cls(**json.loads(p.read_text(encoding="utf-8"))) if p.exists() else cls()
        obj._path = p
        return obj

    def save(self) -> None:
        p = getattr(self, "_path", None) or C.STATE_FILE
        p.parent.mkdir(parents=True, exist_ok=True)
        tmp = p.with_suffix(".tmp")
        tmp.write_text(json.dumps(asdict(self), ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(p)                  # 쓰다가 꺼져도 파일이 깨지지 않게

    # ── 보조 ──
    def plan(self, ticker: str) -> TradePlan | None:
        d = self.plans.get(ticker)
        return TradePlan(**d) if d else None

    def set_plan(self, ticker: str, p: TradePlan | None) -> None:
        if p is None:
            self.plans.pop(ticker, None)
        else:
            self.plans[ticker] = asdict(p)

    def is_locked(self, ticker: str, now: datetime) -> bool:
        until = self.order_locks.get(ticker)
        return bool(until) and now < datetime.fromisoformat(until)

    def lock(self, ticker: str, until: datetime) -> None:
        self.order_locks[ticker] = until.isoformat()

    def purge_expired_locks(self, now: datetime) -> None:
        self.order_locks = {t: u for t, u in self.order_locks.items() if now < datetime.fromisoformat(u)}
        self.reentry_block = {t: u for t, u in self.reentry_block.items()
                              if now.date() < datetime.fromisoformat(u).date()}


# ───────────── 서킷브레이커 · 포지션 사이저 · 주문 전 게이트 ─────────────
OK, BLOCKED, HALTED = "OK", "BLOCKED", "HALTED"
GO, NO_GO, REVIEW = "GO", "NO_GO", "REVIEW_REQUIRED"


# ───────────────────── ① 서킷브레이커 ─────────────────────
@dataclass
class BreakerStatus:
    status: str                         # OK / BLOCKED / HALTED
    reasons: list[str] = field(default_factory=list)
    metrics: dict = field(default_factory=dict)

    @property
    def allows_new_risk(self) -> bool:
        return self.status == OK

    def __str__(self) -> str:
        return f"{self.status}" + (f" ({'; '.join(self.reasons)})" if self.reasons else "")


def period_keys(now: datetime) -> dict[str, str]:
    y, w, _ = now.isocalendar()
    return {"day": now.strftime("%Y-%m-%d"), "week": f"{y}-W{w:02d}", "month": now.strftime("%Y-%m")}


def update_snapshots(state: BotState, equity: float, now: datetime) -> None:
    """새 날·주·달이 시작되면 직전 실행 종료 시점 총자산(=전일 종가 기준)을 기준점으로 저장.
    처음 실행이라 기록이 없으면 지금 총자산을 쓴다. 거래 전에 호출해야 합니다."""
    base = state.last_equity if state.last_equity else equity
    for period, key in period_keys(now).items():
        snap = state.snapshots.get(period)
        if not snap or snap[0] != key:
            state.snapshots[period] = [key, base]


def record_closed_trade(state: BotState, ticker: str, now: datetime, pnl: float, cost_basis: float,
                        reason: str) -> None:
    state.closed_trades.append({"ticker": ticker, "time": now.isoformat(), "pnl": round(pnl),
                                "pnl_pct": round(pnl / cost_basis, 4) if cost_basis else 0.0,
                                "reason": reason})
    state.closed_trades = state.closed_trades[-200:]


def evaluate_breaker(state: BotState, equity: float, now: datetime,
                     data_issues: list[str] | None = None) -> BreakerStatus:
    """drawdown-circuit-breaker 규칙. 평가손익을 포함한 총자산 기준(더 보수적)."""
    keys = period_keys(now)
    reasons, metrics = [], {}

    # 데이터가 불완전하면 판단 자체를 멈춤
    halts = list(data_issues or [])
    for period in ("day", "week", "month"):
        snap = state.snapshots.get(period)
        if not snap or snap[0] != keys[period] or not snap[1] or snap[1] <= 0:
            halts.append(f"{period} 기준 자산 없음")
    if equity is None or not math.isfinite(equity) or equity <= 0:
        halts.append("총자산 계산 불가")
    if halts:
        return BreakerStatus(HALTED, halts)

    for period, limit, label in (("day", C.DAILY_LOSS_LIMIT, "일"),
                                 ("week", C.WEEKLY_LOSS_LIMIT, "주"),
                                 ("month", C.MONTHLY_LOSS_LIMIT, "월")):
        chg = equity / state.snapshots[period][1] - 1
        metrics[period] = round(chg, 4)
        if chg <= limit:
            reasons.append(f"{label} 손실 {chg:.2%} ≤ {limit:.0%}")

    # 연속 손실 → 쿨다운
    counted_from = datetime.fromisoformat(state.streak_counted_until) if state.streak_counted_until else None
    streak, last_loss = 0, None
    for t in reversed(state.closed_trades):
        tt = datetime.fromisoformat(t["time"])
        if counted_from and tt <= counted_from:
            break
        if t["pnl"] < 0:
            streak += 1
            last_loss = last_loss or tt
        else:
            break
    metrics["losing_streak"] = streak
    if streak >= C.LOSING_STREAK and last_loss:
        state.cooldown_until = (last_loss + timedelta(hours=C.STREAK_COOLDOWN_HOURS)).isoformat()
        state.streak_counted_until = last_loss.isoformat()     # 같은 연속 손실로 재발동하지 않게
    if state.cooldown_until and now < datetime.fromisoformat(state.cooldown_until):
        reasons.append(f"연속 {C.LOSING_STREAK}패 쿨다운 ~{state.cooldown_until[:16]}")

    return BreakerStatus(BLOCKED if reasons else OK, reasons, metrics)


# ───────────────────── ② 포지션 사이저 ─────────────────────
@dataclass
class SizePlan:
    qty: int
    entry: float
    stop: float
    hard_stop: float
    target1: float
    risk_per_share: float
    binding: str          # 수량을 결정한 제약
    notes: list[str] = field(default_factory=list)

    @property
    def r(self) -> float:
        return self.entry - self.stop


def round_trip_cost(price: float) -> float:
    return price * (2 * C.FEE + C.SELL_TAX + 2 * C.SLIPPAGE)


def open_risk(state: BotState, positions: dict) -> float:
    """보유 종목이 모두 손절선에서 정리될 때 진입가 대비 잃는 돈의 합(원). 본전 이상 손절선은 0."""
    total = 0.0
    for t, pos in positions.items():
        p = state.plan(t)
        stop = p.stop if p else pos.avg_price * (1 - C.HARD_STOP_PCT)   # 계획 없는 종목은 칼손절선 가정
        total += max(0.0, pos.avg_price - stop) * pos.qty
    return total


def size_position(equity: float, cash: float, entry: float, atr: float, risk_mult: float,
                  current_open_risk: float) -> SizePlan:
    """ATR 기반 손절(2×ATR, 최소 3%)을 정한 뒤 size_with_stop 으로 수량 계산."""
    stop_dist = max(C.ATR_STOP_MULT * atr, entry * C.MIN_STOP_PCT)
    return size_with_stop(equity, cash, entry, round_to_tick(entry - stop_dist), risk_mult, current_open_risk)


def size_with_stop(equity: float, cash: float, entry: float, stop: float, risk_mult: float,
                   current_open_risk: float) -> SizePlan:
    """손절선이 정해져 있을 때 수량 계산 (app.py의 차트 손절선·칼손절선에도 사용).
    거래당 계좌 0.5% 위험, 총 오픈 리스크 6% 상한, 비중 20%·현금 20%·1회 주문 한도까지 반영."""
    hard_stop = min(stop, round_to_tick(entry * (1 - C.HARD_STOP_PCT)))
    r = entry - stop
    target1 = round_to_tick(entry + C.TARGET1_R * max(r, 0), up=True)
    rps = max(r, 0) + round_trip_cost(entry)
    plan = SizePlan(0, entry, stop, hard_stop, target1, rps, "")
    if r <= 0:
        plan.binding = "손절선이 진입가 이상"
        return plan
    if r / entry > C.MAX_STOP_PCT:
        plan.binding = f"손절폭 {r / entry:.1%} > {C.MAX_STOP_PCT:.0%} (변동성 과다)"
        return plan
    if risk_mult <= 0:
        plan.binding = "시장 국면상 신규 위험 0"
        return plan

    buy_px = entry * (1 + C.SLIPPAGE + C.FEE)
    limits = {
        "거래당 위험 0.5%": equity * C.RISK_PER_TRADE * risk_mult / rps,
        "총 오픈 리스크 6%": max(0.0, equity * C.MAX_OPEN_RISK - current_open_risk) / rps,
        "종목 비중 20%": equity * C.MAX_WEIGHT / buy_px,
        "현금 20% 유지": max(0.0, cash - equity * C.MIN_CASH_RATIO) / buy_px,
        "1회 주문 한도": C.MAX_ORDER_KRW / buy_px,
    }
    binding = min(limits, key=limits.get)
    plan.qty = max(0, int(limits[binding]))
    plan.binding = binding
    if risk_mult < 1:
        plan.notes.append(f"시장 국면으로 위험 {risk_mult:.0%}만 사용")
    return plan


# ───────────────────── ③ 주문 전 게이트 ─────────────────────
@dataclass
class GateResult:
    decision: str                       # GO / NO_GO / REVIEW_REQUIRED
    blocks: list[str] = field(default_factory=list)
    reviews: list[str] = field(default_factory=list)

    def __str__(self) -> str:
        return f"{self.decision} " + "; ".join(self.blocks + self.reviews)


def pre_trade_gate(*, ticker: str, plan: SizePlan, last_close: float, prev_close: float, pivot: float,
                   equity: float, cash: float, positions: dict, open_orders: list[dict],
                   state: BotState, breaker: BreakerStatus, regime, now: datetime,
                   current_open_risk: float, data_issue: str | None = None,
                   ai_verdict: tuple[str, str] | None = None) -> GateResult:
    """pre-trade-discipline-gate. 하나라도 걸리면 NO_GO, 사람 판단이 필요하면 REVIEW_REQUIRED.
    사이저가 이미 수량을 줄였더라도 여기서 독립적으로 다시 확인합니다(이중 안전장치)."""
    blocks, reviews = [], []
    cost = plan.qty * plan.entry * (1 + C.SLIPPAGE + C.FEE)

    # 계좌 상태
    if not breaker.allows_new_risk:
        blocks.append(f"서킷브레이커 {breaker}")
    if regime.zone in ("RED", "UNKNOWN"):
        blocks.append(f"시장 국면 {regime.zone}")
    if data_issue:
        blocks.append(f"데이터 불완전: {data_issue}")

    # 중복 · 복수 매매
    if ticker in positions:
        blocks.append("이미 보유 중 (추가 매수 금지)")
    if any(o.get("ticker") == ticker for o in open_orders):
        blocks.append("미체결 주문 있음")
    if state.is_locked(ticker, now):
        blocks.append("주문 잠금 중 (중복 주문 방지)")
    if ticker in state.reentry_block:
        blocks.append(f"손절 후 재진입 금지 ~{state.reentry_block[ticker][:10]}")

    # 계획의 질
    if plan.qty <= 0:
        blocks.append(f"수량 0: {plan.binding}")
    if plan.stop <= 0 or plan.stop >= plan.entry:
        blocks.append("손절선이 없거나 진입가 이상")
    elif (plan.target1 - plan.entry) / plan.r < C.MIN_REWARD_RISK - 1e-9:
        blocks.append(f"손익비 {(plan.target1 - plan.entry) / plan.r:.1f}R < {C.MIN_REWARD_RISK}R")

    # 추격 · 상한가
    if pivot and pivot > 0:
        chase = last_close / pivot - 1
        if chase > C.MAX_CHASE_ABOVE_PIVOT:
            blocks.append(f"피벗 위 {chase:.1%} 추격 (한도 {C.MAX_CHASE_ABOVE_PIVOT:.0%})")
    if prev_close > 0 and last_close / prev_close - 1 >= C.LIMIT_UP_BUFFER:
        blocks.append("상한가 근처 (+29% 이상)")

    # 자금관리 (주문 후 기준)
    if plan.qty > 0:
        if (positions.get(ticker).qty * last_close if ticker in positions else 0) + cost > equity * C.MAX_WEIGHT + 1:
            blocks.append(f"주문 후 비중 {cost / equity:.0%} > {C.MAX_WEIGHT:.0%}")
        if cash - cost < equity * C.MIN_CASH_RATIO - 1:
            blocks.append(f"주문 후 현금 {(cash - cost) / equity:.0%} < {C.MIN_CASH_RATIO:.0%}")
        if current_open_risk + plan.qty * plan.r > equity * C.MAX_OPEN_RISK + 1:
            blocks.append("주문 후 총 오픈 리스크 6% 초과")
        if cost > C.MAX_ORDER_KRW:
            blocks.append(f"1회 주문 한도 초과 ({cost:,.0f}원)")

    # 사람 검토가 필요한 경우
    if regime.zone == "ORANGE":
        reviews.append("시장 국면 ORANGE")
    if ai_verdict and ai_verdict[0] != "BUY":
        reviews.append(f"AI 보류: {ai_verdict[1]}")

    if blocks:
        return GateResult(NO_GO, blocks, reviews)
    if reviews:
        return GateResult(REVIEW, blocks, reviews)
    return GateResult(GO)


# ───────────── 청산 매니저 ─────────────
@dataclass
class ExitAction:
    qty: int
    price: float
    reason: str
    full: bool


@dataclass
class ExitDecision:
    actions: list[ExitAction] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)


def evaluate_exit(plan: TradePlan, qty: int, bar: dict, bar_date: str, regime_zone: str,
                  signal: str = "NONE") -> ExitDecision:
    """bar: {'Open','High','Low','Close','ATR'}. plan 은 이 함수 안에서 갱신됩니다(최고가·손절선·보유일)."""
    d = ExitDecision()
    o, h, l, c, atr = (float(bar[k]) for k in ("Open", "High", "Low", "Close", "ATR"))

    if bar_date != plan.last_bar:
        if plan.last_bar:                       # 진입한 날은 보유일로 세지 않음
            plan.bars_held += 1
        plan.last_bar = bar_date
    plan.highest_close = max(plan.highest_close, c)

    def sell_all(price: float, reason: str) -> ExitDecision:
        d.actions.append(ExitAction(qty, price, reason, True))
        return d

    if l <= plan.hard_stop:
        return sell_all(min(o, plan.hard_stop), f"칼손절 (저가 {l:,.0f} ≤ {plan.hard_stop:,.0f})")
    if c <= plan.stop:
        if plan.stop < plan.entry:
            label = "손절"
        elif plan.t1_done and plan.stop > plan.entry * 1.01:
            label = "트레일링 스탑"
        else:
            label = "본전 스탑"
        return sell_all(c, f"{label} (종가 {c:,.0f} ≤ {plan.stop:,.0f})")
    if regime_zone == "RED":
        return sell_all(c, "시장 국면 RED → 청산")

    remaining = qty
    if not plan.t1_done and h >= plan.target1:
        part = int(qty * C.TARGET1_SELL_FRACTION) or qty      # 1주뿐이면 전량
        fill = max(o, plan.target1)                           # 갭상승이면 시가에 체결
        d.actions.append(ExitAction(part, fill, f"1차 목표 {C.TARGET1_R:g}R 도달 ({fill:,.0f})", part >= qty))
        remaining -= part
        plan.t1_done = True
        plan.stop = max(plan.stop, round_to_tick(plan.entry + round_trip_cost(plan.entry), up=True))
        d.notes.append(f"손절선 본전으로 → {plan.stop:,.0f}")
        if remaining <= 0:
            return d

    if (not plan.t1_done and plan.bars_held >= C.TIMEOUT_DAYS
            and plan.highest_close < plan.entry + C.TIMEOUT_MIN_R * plan.r):
        d.actions.append(ExitAction(remaining, c, f"{C.TIMEOUT_DAYS}거래일 미반응 정리", True))
        return d
    if not plan.t1_done and signal == "SELL":
        d.actions.append(ExitAction(remaining, c, "추세 이탈 (데드크로스)", True))
        return d

    # 다음 봉을 위한 손절선 갱신 (손절선은 올라가기만 함)
    new_stop = plan.stop
    if plan.t1_done:
        new_stop = max(new_stop, round_to_tick(plan.highest_close - C.TRAIL_ATR_MULT * atr))
    if regime_zone == "ORANGE":
        new_stop = max(new_stop, round_to_tick(c - 1.5 * atr))
    if new_stop > plan.stop:
        d.notes.append(f"손절선 {plan.stop:,.0f} → {new_stop:,.0f}")
        plan.stop = new_stop
    return d


# ───────────── 신호 사후 기록 · 채점 ─────────────
FIELDS = ["id", "time", "ticker", "name", "close", "pivot", "entry", "stop", "target1", "qty",
          "decision", "executed", "regime", "breaker", "reasons"]
HORIZON = 20


def journal_log_signal(now: datetime, ticker: str, close: float, pivot: float, plan, decision: str,
               executed: bool, regime: str, breaker: str, reasons: list[str],
               path=None) -> str:
    path = path or C.SIGNALS_FILE
    path.parent.mkdir(parents=True, exist_ok=True)
    sid = f"{now:%Y%m%d%H%M}-{ticker.split('.')[0]}"
    new = not path.exists()
    with path.open("a", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS)
        if new:
            w.writeheader()
        w.writerow({"id": sid, "time": now.isoformat(timespec="minutes"), "ticker": ticker,
                    "name": C.WATCHLIST.get(ticker, ""), "close": round(close), "pivot": round(pivot or 0),
                    "entry": round(plan.entry), "stop": round(plan.stop), "target1": round(plan.target1),
                    "qty": plan.qty, "decision": decision, "executed": int(executed),
                    "regime": regime, "breaker": breaker, "reasons": " | ".join(reasons)})
    return sid


def grade(row: dict, df: pd.DataFrame) -> dict | None:
    """신호 이후 일봉으로 채점. 아직 5거래일이 안 지났으면 None."""
    t0 = pd.Timestamp(row["time"]).normalize()
    after = df[df.index.normalize() > t0].head(HORIZON)
    if len(after) < 5:
        return None
    entry, stop, target = float(row["entry"]), float(row["stop"]), float(row["target1"])
    first = "NONE"
    for _, b in after.iterrows():
        hit_stop, hit_tgt = b["Low"] <= stop, b["High"] >= target
        if hit_stop:                    # 같은 날 둘 다면 보수적으로 손절 먼저
            first = "STOP"
            break
        if hit_tgt:
            first = "TARGET"
            break
    executed = str(row["executed"]) == "1"
    if first == "TARGET":
        label = "TRUE_POSITIVE" if executed else "MISSED_OPPORTUNITY"
    elif first == "STOP":
        if not executed:
            label = "GOOD_REJECT"
        else:
            label = "FALSE_POSITIVE" if row["regime"].startswith("GREEN") else "REGIME_MISMATCH"
    else:
        label = "NEUTRAL"
    r5 = after["Close"].iloc[min(4, len(after) - 1)] / entry - 1
    return {**row, "first_hit": first, "label": label,
            "ret_5d": round(r5, 4), f"ret_{len(after)}d_last": round(after["Close"].iloc[-1] / entry - 1, 4),
            "mfe": round(after["High"].max() / entry - 1, 4), "mae": round(after["Low"].min() / entry - 1, 4)}


def postmortem(frames: dict[str, pd.DataFrame], path=None) -> list[dict]:
    path = path or C.SIGNALS_FILE
    if not path.exists():
        print("아직 기록된 신호가 없습니다.")
        return []
    rows = list(csv.DictReader(path.open(encoding="utf-8")))
    graded = [g for r in rows if r["ticker"] in frames and (g := grade(r, frames[r["ticker"]]))]
    if not graded:
        print(f"신호 {len(rows)}건 모두 아직 채점할 만큼 시간이 지나지 않았습니다 (5거래일 필요).")
        return []

    out = path.with_name("signal_postmortem.csv")
    keys = list(dict.fromkeys(k for g in graded for k in g))
    with out.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        w.writerows(graded)

    print(f"채점 {len(graded)}건 / 전체 {len(rows)}건 → {out.name}")
    for label, n in Counter(g["label"] for g in graded).most_common():
        print(f"  {label:<19} {n}")
    # 놓친 기회를 만든 거절 사유 순위 → 어떤 규칙이 너무 빡빡한지
    blame = defaultdict(int)
    for g in graded:
        if g["label"] == "MISSED_OPPORTUNITY":
            for reason in filter(None, g["reasons"].split(" | ")):
                blame[reason.split(" ")[0]] += 1
    if blame:
        print("  놓친 기회의 거절 사유:", ", ".join(f"{k} {v}회" for k, v in sorted(blame.items(), key=lambda x: -x[1])))
    return graded


# ───────────── 앱 연결부 (모의 계좌 · 자동 청산 · 매수 계획) ─────────────
HERE = Path(__file__).resolve().parent



# 앱 기록은 bot_v2 봇과 섞이지 않게 app_data/accounts/<계좌 이름>/ 에 따로 저장.
# Streamlit은 여러 사람이 동시에 접속하면 같은 프로세스를 쓰므로, 전역 설정을 바꾸지 않고 경로를 직접 넘깁니다.
APP_DATA = HERE / "app_data" / "accounts"


def clean_account_name(name: str | None) -> str:
    """폴더 이름으로 쓸 수 있게 한글·영문·숫자·-·_ 만 남김 (최대 20자)."""
    import re
    n = re.sub(r"[^0-9A-Za-z가-힣_-]", "", (name or "").strip())[:20]
    return n or "기본"


def account_dir(account: str) -> Path:
    return APP_DATA / clean_account_name(account)


def signals_file(account: str) -> Path:
    return account_dir(account) / "signals.csv"


EMPTY_HOLDING = {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"}
ZONE_ORDER = ["GREEN", "YELLOW", "ORANGE", "RED", "UNKNOWN"]
MACRO_TO_ZONE = {"ON": "GREEN", "CAUTION": "YELLOW", "OFF": "ORANGE"}


def is_kr_ticker(ticker: str | None) -> bool:
    return bool(ticker) and ticker.endswith((".KS", ".KQ"))


# ───────────────────── 계좌 저장 (새로고침해도 유지) ─────────────────────
def load_portfolio(default: dict, account: str = "기본") -> dict:
    f = account_dir(account) / "portfolio.json"
    port = default
    if f.exists():
        try:
            port = json.loads(f.read_text(encoding="utf-8"))
        except Exception:
            pass
    port["_account"] = clean_account_name(account)
    return port


def save_portfolio(port: dict) -> None:
    d = account_dir(port.get("_account", "기본"))
    d.mkdir(parents=True, exist_ok=True)
    tmp = d / "portfolio.tmp"
    tmp.write_text(json.dumps(port, ensure_ascii=False, indent=1, default=str), encoding="utf-8")
    tmp.replace(d / "portfolio.json")


def load_state(account: str = "기본") -> BotState:
    path = account_dir(account) / "bot_state.json"
    try:
        return BotState.load(path)
    except Exception:
        st = BotState()
        st._path = path
        return st


def reset_account(account: str, start_cash: float = 10_000_000) -> dict:
    port = {"cash": start_cash, "holdings": {}, "history": [], "_account": clean_account_name(account)}
    save_portfolio(port)
    st = BotState()
    st._path = account_dir(account) / "bot_state.json"
    st.save()
    return port


# ───────────────────── 시세 준비 ─────────────────────
def prepare_daily(raw: pd.DataFrame | None) -> pd.DataFrame | None:
    """yfinance history() 일봉 → bot_v2 지표(ATR·피벗 등) 추가. 시간대 정보 제거."""
    if raw is None or raw.empty:
        return None
    df = raw.copy()
    if isinstance(df.columns, pd.MultiIndex):
        df.columns = df.columns.get_level_values(0)
    if getattr(df.index, "tz", None) is not None:
        df.index = df.index.tz_localize(None)
    df = df.dropna(subset=["Open", "High", "Low", "Close"])
    return add_indicators(df[["Open", "High", "Low", "Close", "Volume"]])


def combined_regime(index_daily: pd.DataFrame | None, macro_state: str | None, now: datetime) -> Regime:
    """시장 필터 점수(KOSPI)와 기존 매크로 스위치 중 더 나쁜 쪽을 따른다."""
    idx = index_daily.copy() if index_daily is not None else None
    if idx is not None and getattr(idx.index, "tz", None) is not None:
        idx.index = idx.index.tz_localize(None)
    reg = market_regime(idx, pd.Timestamp(now))
    mz = MACRO_TO_ZONE.get(macro_state or "", None)
    if mz and reg.zone != "UNKNOWN" and ZONE_ORDER.index(mz) > ZONE_ORDER.index(reg.zone):
        mult = {z: m for _, z, m in C.REGIME_ZONES}[mz]
        return Regime(reg.score, mz, mult, reg.reasons + [f"매크로 스위치 {macro_state} → {mz}"])
    return reg


# ───────────────────── 계좌 계산 ─────────────────────
def mark_prices(port: dict, daily: dict[str, pd.DataFrame | None], current: dict[str, float]) -> dict[str, float]:
    """보유 종목 현재가: 화면 종목은 현재가, 나머지는 일봉 종가, 없으면 평단."""
    out = {}
    for name, h in port["holdings"].items():
        if h.get("qty", 0) <= 0:
            continue
        df = daily.get(h.get("ticker", ""))
        if name in current:
            out[name] = current[name]
        elif df is not None and not df.empty:
            out[name] = float(df["Close"].iloc[-1])
        else:
            out[name] = float(h["avg_price"])
    return out


def equity_of(port: dict, prices: dict[str, float]) -> float:
    return port["cash"] + sum(h["qty"] * prices.get(n, h["avg_price"])
                              for n, h in port["holdings"].items() if h.get("qty", 0) > 0)


def open_risk_of(port: dict) -> float:
    total = 0.0
    for h in port["holdings"].values():
        if h.get("qty", 0) <= 0:
            continue
        stop = h.get("sl") or h["avg_price"] * (1 - C.HARD_STOP_PCT)
        total += max(0.0, h["avg_price"] - stop) * h["qty"]
    return total


def data_issues_of(port: dict, daily: dict, now: datetime) -> list[str]:
    issues = []
    for name, h in port["holdings"].items():
        if h.get("qty", 0) > 0 and is_kr_ticker(h.get("ticker")):
            why = validate(daily.get(h["ticker"]), pd.Timestamp(now))
            if why:
                issues.append(f"보유 {name}: {why}")
    return issues


def breaker_status(state: BotState, port: dict, prices: dict, daily: dict, regime: Regime,
                   now: datetime) -> BreakerStatus:
    eq = equity_of(port, prices)
    update_snapshots(state, eq, now)
    issues = data_issues_of(port, daily, now)
    if regime.zone == "UNKNOWN":
        issues += regime.reasons
    st = evaluate_breaker(state, eq, now, issues)
    if not issues:
        state.last_equity = eq
    return st


# ───────────────────── 매수 계획 + 게이트 ─────────────────────
def plan_buy(*, port: dict, state: BotState, name: str, ticker: str, price: float, stop: float,
             daily: pd.DataFrame | None, prices: dict, breaker: BreakerStatus, regime: Regime,
             now: datetime, ai_veto: bool = False, scout_fraction: float = 1.0,
             budget: float | None = None, extra_reviews: list[str] | None = None):
    """사이저로 수량을 정하고 게이트로 판정. (SizePlan, GateResult) 반환."""
    eq = equity_of(port, prices)
    cur_risk = open_risk_of(port)
    plan = size_with_stop(eq, port["cash"], price, round_to_tick(stop), regime.risk_mult, cur_risk)
    if scout_fraction < 1 and plan.qty > 0:
        plan.qty = max(1, int(plan.qty * scout_fraction))
        plan.notes.append(f"정찰병 {scout_fraction:.0%}")
    if budget is not None and plan.qty > 0:
        cap = int(budget // (price * (1 + C.SLIPPAGE + C.FEE)))
        if cap < plan.qty:
            plan.qty, plan.binding = cap, "입력한 투자 금액"

    last_close = prev_close = price
    pivot, data_issue = 0.0, None
    if daily is not None and len(daily) >= 2:
        prev_close = float(daily["Close"].iloc[-2]) if daily.index[-1].date() == now.date() else float(daily["Close"].iloc[-1])
        pivot = float(daily["PIVOT"].iloc[-1]) if pd.notna(daily["PIVOT"].iloc[-1]) else 0.0
    data_issue = validate(daily, pd.Timestamp(now))

    holding_names = {n for n, h in port["holdings"].items() if h.get("qty", 0) > 0}
    positions = {ticker: _Pos(port["holdings"][name])} if name in holding_names else {}
    gate = pre_trade_gate(ticker=ticker, plan=plan, last_close=last_close, prev_close=prev_close, pivot=pivot,
                          equity=eq, cash=port["cash"], positions=positions, open_orders=[], state=state,
                          breaker=breaker, regime=regime, now=now, current_open_risk=cur_risk,
                          data_issue=data_issue,
                          ai_verdict=("SKIP", "AI 심사 VETO") if ai_veto else None)
    gate.reviews += list(extra_reviews or [])          # 앱 신호등 빨간불 등 → 사람 확인 필요
    if gate.decision == GO and gate.reviews:
        gate.decision = REVIEW
    return plan, gate


class _Pos:
    def __init__(self, h):
        self.qty, self.avg_price = int(h["qty"]), float(h["avg_price"])


# ───────────────────── 🔔 디스코드 알림 (v2.13) ─────────────────────
# .env 에 DISCORD_WEBHOOK_URL=https://discord.com/api/webhooks/... 를 넣으면 켜져요.
# 주소가 없거나 전송이 실패해도 앱은 그대로 동작해요 (3초 안에 포기, 화면을 기다리게 하지 않음).
import threading as _threading
from datetime import timezone as _tz

KST = _tz(timedelta(hours=9))
LOCAL_UTC_OFFSET = 8            # 사용자 현지 시간 (UTC+8). 한국장 09:00 KST = 현지 08:00


def discord_url() -> str:
    url = (os.getenv("DISCORD_WEBHOOK_URL") or "").strip()
    if not url:
        try:
            url = str(st.secrets.get("DISCORD_WEBHOOK_URL", "")).strip()
        except Exception:
            url = ""
    return url


def discord_enabled() -> bool:
    try:
        return bool(st.session_state.get("discord_on", True)) and bool(discord_url())
    except Exception:
        return bool(discord_url())


def _discord_post(payload: dict, url: str = "") -> tuple[bool, str]:
    url = url or discord_url()
    if not url:
        return False, ".env 에 DISCORD_WEBHOOK_URL 이 없어요"
    try:
        r = requests.post(url, json=payload, timeout=3)
        if r.status_code in (200, 204):
            return True, "보냈어요"
        return False, f"디스코드가 거절했어요 (코드 {r.status_code}) · 주소를 다시 확인해 주세요"
    except Exception as e:
        return False, f"전송 실패: {type(e).__name__}"


def notify_discord(title: str, lines: list[str] | str = "", color: int = 0x5865F2,
                   fields: list[tuple[str, str]] | None = None, wait: bool = False):
    """디스코드로 알림 1개. wait=False면 뒤에서 몰래 보내서 화면이 멈추지 않아요."""
    if not wait and not discord_enabled():
        return None
    desc = "\n".join(lines) if isinstance(lines, list) else str(lines)
    emb = {"title": title[:250], "description": desc[:3900], "color": color,
           "timestamp": datetime.now(KST).isoformat(),
           "footer": {"text": "AI 투자 워크스테이션 · 모의 계좌 " + str(st.session_state.get("account_name", "기본"))}}
    if fields:
        emb["fields"] = [{"name": str(k)[:250], "value": str(v)[:1000] or "-", "inline": True} for k, v in fields[:24]]
    payload = {"username": "AI 투자 워크스테이션", "embeds": [emb]}
    url = discord_url()
    if wait:
        return _discord_post(payload, url)
    _threading.Thread(target=_discord_post, args=(payload, url), daemon=True).start()
    return None


def exit_reason_label(reason: str) -> str:
    r = reason or ""
    if "칼손절" in r:
        return "✂️ 칼손절"
    if "트레일링" in r:
        return "📉 트레일링 스탑"
    if "본전" in r:
        return "⚖️ 본전 스탑"
    if r.startswith("손절") or "손절" in r:
        return "🛑 손절"
    if "1차 목표" in r or "2R" in r:
        return "🎯 2R 도달 · 절반 익절"
    if "미반응" in r or "3일 룰" in r:
        return "⏳ 3일 룰 (미반응 정리)"
    if "RED" in r:
        return "🔴 시장 RED 청산"
    if "데드크로스" in r or "추세 이탈" in r:
        return "📉 추세 이탈"
    if "익절" in r:
        return "🎯 익절"
    if "수동" in r:
        return "🖐 수동 매도"
    return "🔵 매도"


def notify_buy(name, ticker, qty, price, stop, target, fmt, hard_stop=None, how="게이트 GO"):
    f = [("수량", f"{qty:,}주"), ("체결가", fmt(price)), ("투입 금액", fmt(qty * price)),
         ("손절", f"{fmt(stop)} ({(stop / price - 1) * 100:+.1f}%)" if price else fmt(stop)),
         ("목표", f"{fmt(target)} ({(target / price - 1) * 100:+.1f}%)" if price and target else "-")]
    if hard_stop:
        f.append(("칼손절", f"{fmt(hard_stop)} ({(hard_stop / price - 1) * 100:+.1f}%)"))
    notify_discord(f"🔴 매수 체결 · {name}", f"`{ticker}` · {how}", 0xE5484D, f)


def notify_sell(name, ticker, qty, price, pnl, pnl_pct, reason, fmt, closed=False, total_pct=None):
    lab = exit_reason_label(reason)
    good = pnl >= 0
    f = [("사유", lab), ("수량", f"{qty:,}주"), ("체결가", fmt(price)),
         ("손익", f"{pnl:+,.0f} ({pnl_pct:+.2f}%)")]
    if closed:
        f.append(("포지션", "전부 정리 완료" + (f" · 총 {total_pct:+.2f}%" if total_pct is not None else "")))
    else:
        f.append(("포지션", "일부 매도 · 남은 수량 보유 중"))
    notify_discord(f"{'🟢' if good else '🔵'} 매도 · {name}", f"`{ticker}` · {reason}",
                   0x2EBD6B if good else 0x3E7BFA, f)


def notify_breaker_once(port: dict, status, now: datetime):
    """서킷브레이커가 BLOCKED 로 바뀌면 같은 사유로는 하루 한 번만 알림."""
    try:
        if getattr(status, "status", "") != "BLOCKED":
            return
        key = now.strftime("%Y-%m-%d") + "|" + " / ".join(status.reasons)
        nt = port.setdefault("_notify", {})
        if nt.get("breaker") == key:
            return
        nt["breaker"] = key
        notify_discord("⛔ 서킷브레이커 발동 · 신규 매수 중단",
                       ["아래 이유로 오늘은 새로 사지 않아요. 보유 종목 청산 규칙은 계속 돌아가요."]
                       + [f"• {r}" for r in status.reasons], 0xF5A524)
    except Exception:
        pass


def build_close_summary(port: dict, state, prices: dict, now: datetime, fmt) -> tuple[str, list, list]:
    eq = equity_of(port, prices)
    snap = (state.snapshots or {}).get("day") if state else None
    base = snap[1] if snap and snap[1] else None
    today = now.date().isoformat()
    closed_today = [t for t in (state.closed_trades if state else []) if str(t.get("time", ""))[:10] == today]
    realized = sum(t.get("pnl", 0) for t in closed_today)
    lines = []
    if base:
        lines.append(f"오늘 손익 **{eq - base:+,.0f}원 ({(eq / base - 1) * 100:+.2f}%)** · 총자산 {eq:,.0f}원")
    else:
        lines.append(f"총자산 {eq:,.0f}원")
    lines.append(f"현금 {port['cash']:,.0f}원 · 오늘 정리한 거래 {len(closed_today)}건 (실현 {realized:+,.0f}원)")
    hold = []
    for n, h in port["holdings"].items():
        if h.get("qty", 0) > 0:
            px = prices.get(n, h["avg_price"])
            pct = (px / h["avg_price"] - 1) * 100 if h["avg_price"] else 0
            hold.append((n, f"{h['qty']:,}주 · {pct:+.1f}%\n손절 {h.get('sl', 0):,.0f}"))
    if not hold:
        lines.append("보유 종목 없음 (전부 현금)")
    return "📊 장 마감 요약 · " + now.strftime("%m/%d"), lines, hold


def maybe_send_close_summary(port: dict, state, prices: dict, fmt, force: bool = False):
    """한국장 마감(평일 15:40 이후) 뒤 앱이 처음 돌 때 하루 한 번 자동 전송. force=True면 지금 바로."""
    now = datetime.now(KST)
    nt = port.setdefault("_notify", {})
    today = now.date().isoformat()
    if not force:
        if now.weekday() >= 5 or (now.hour, now.minute) < (15, 40) or nt.get("summary") == today:
            return None
        if not discord_enabled():
            return None
        # v2.18: 오늘 자동매매 엔진이 돌았으면 엔진이 🌙 마감 리포트를 보내니까 앱은 짧은 요약을 안 보냄
        try:
            _es = account_dir(port.get("_account", "기본")) / "engine_status.json"
            if _es.exists() and datetime.fromtimestamp(_es.stat().st_mtime).date() == datetime.now().date():
                return None
        except Exception:
            pass
    title, lines, hold = build_close_summary(port, state, prices, now.replace(tzinfo=None), fmt)
    res = notify_discord(title, lines, 0x8B96A3, hold, wait=force)
    if not force or (res and res[0]):
        nt["summary"] = today
    return res


# ───────────────────── 체결 (모의) ─────────────────────
def _hist(port, name, kind, qty, price, memo, fmt):
    port["history"].append({"시간": datetime.now().strftime("%m/%d %H:%M"), "종목": name, "구분": kind,
                            "수량": qty, "체결가": fmt(price), "손익": memo})


def execute_buy(*, port: dict, state: BotState, name: str, ticker: str, plan, mode: str, now: datetime,
                fmt=lambda p: f"{p:,.0f}원", daily: pd.DataFrame | None = None) -> str:
    px = round_to_tick(plan.entry * (1 + C.SLIPPAGE), up=True)
    total = plan.qty * px * (1 + C.FEE)
    if plan.qty <= 0 or total > port["cash"]:
        return "예수금 부족 또는 수량 0"
    state.lock(ticker, now + timedelta(minutes=C.ORDER_LOCK_MINUTES))
    port["cash"] -= total
    r = px - plan.stop
    tp = TradePlan(entry=px, stop=plan.stop, hard_stop=plan.hard_stop,
                   target1=round_to_tick(px + C.TARGET1_R * r, up=True), r=r,
                   entry_date=now.date().isoformat(), initial_qty=plan.qty, highest_close=px,
                   last_bar=str(daily.index[-1].date()) if daily is not None and len(daily) else now.date().isoformat())
    port["holdings"][name] = {"qty": plan.qty, "avg_price": px, "tp": tp.target1, "sl": tp.stop,
                              "mode": mode, "ticker": ticker, "plan": asdict(tp), "realized": 0.0}
    _hist(port, name, "🔴 매수 (게이트 GO)", plan.qty, px, f"1차목표 {fmt(tp.target1)} / 손절 {fmt(tp.stop)} / 칼손절 {fmt(tp.hard_stop)}", fmt)
    save_portfolio(port)
    state.save()
    try:
        notify_buy(name, ticker, plan.qty, px, tp.stop, tp.target1, fmt, tp.hard_stop, how=f"게이트 GO · {mode}")
    except Exception:
        pass
    return ""


def execute_sell(*, port: dict, state: BotState, name: str, qty: int, price: float, reason: str,
                 now: datetime, fmt=lambda p: f"{p:,.0f}원", kind: str = "🔵 매도") -> float:
    """매도 + 비용 반영 + 완전 청산이면 손실 기록(서킷브레이커 연속 손실 계산용). 손익(원) 반환."""
    h = port["holdings"].get(name)
    if not h or h.get("qty", 0) < qty or qty <= 0:
        return 0.0
    kr = is_kr_ticker(h.get("ticker"))
    px = round_to_tick(price * (1 - C.SLIPPAGE)) if kr else price
    cost = qty * px * (C.FEE + C.SELL_TAX) if kr else 0.0
    pnl = qty * (px - h["avg_price"] * (1 + (C.FEE if kr else 0))) - cost
    port["cash"] += qty * px - cost
    h["qty"] -= qty
    h["realized"] = h.get("realized", 0.0) + pnl
    _hist(port, name, kind, qty, px, f"{pnl:+,.0f} ({reason})", fmt)
    try:
        _basis_all = (h.get("plan") or {}).get("initial_qty", qty) * h["avg_price"]
        notify_sell(name, h.get("ticker", name), qty, px, pnl, pnl / (qty * h["avg_price"]) * 100 if h["avg_price"] else 0.0,
                    reason, fmt, closed=h["qty"] == 0,
                    total_pct=(h["realized"] / _basis_all * 100) if (h["qty"] == 0 and _basis_all) else None)
    except Exception:
        pass
    if h["qty"] == 0:
        total = h["realized"]
        ticker = h.get("ticker", name)
        basis = (h.get("plan") or {}).get("initial_qty", qty) * h["avg_price"]
        record_closed_trade(state, ticker, now, total, basis, reason)
        if total < 0 and "손절" in reason:
            state.reentry_block[ticker] = (now + timedelta(days=C.REENTRY_COOLDOWN_DAYS)).isoformat()
        state.set_plan(ticker, None)
        port["holdings"][name] = dict(EMPTY_HOLDING)
    state.lock(h.get("ticker", name), now + timedelta(minutes=C.ORDER_LOCK_MINUTES))
    save_portfolio(port)
    state.save()
    return pnl


# ───────────────────── 자동 청산 (모든 보유 한국 종목) ─────────────────────
def run_exits(*, port: dict, state: BotState, daily: dict[str, pd.DataFrame | None], current: dict[str, float],
              regime: Regime, now: datetime, fmt=lambda p: f"{p:,.0f}원") -> list[tuple[str, str]]:
    """청산 매니저를 돌려 (level, message) 목록 반환. level: success / error / info."""
    msgs = []
    for name, h in list(port["holdings"].items()):
        if h.get("qty", 0) <= 0 or not is_kr_ticker(h.get("ticker")):
            continue
        df = daily.get(h["ticker"])
        if validate(df, pd.Timestamp(now)):
            continue
        bar = df.iloc[-1].to_dict()
        if name in current:                     # 화면에서 본 현재가가 더 최신이면 반영
            c = current[name]
            bar.update(Close=c, High=max(bar["High"], c), Low=min(bar["Low"], c))
        bar_date = str(df.index[-1].date())
        p = h.get("plan")
        if p:
            plan = TradePlan(**p)
        else:                                   # v2.3에서 산 종목: 기존 손절·목표로 계획 생성
            avg = float(h["avg_price"])
            stop = float(h.get("sl") or avg * (1 - C.MIN_STOP_PCT))
            plan = TradePlan(entry=avg, stop=stop, hard_stop=min(stop, round_to_tick(avg * (1 - C.HARD_STOP_PCT))),
                             target1=float(h.get("tp") or avg + C.TARGET1_R * (avg - stop)), r=max(avg - stop, 1),
                             entry_date=bar_date, initial_qty=int(h["qty"]), highest_close=avg, last_bar=bar_date)
        dec = evaluate_exit(plan, int(h["qty"]), bar, bar_date, regime.zone, rule_signal(df))
        h["plan"], h["tp"], h["sl"] = asdict(plan), plan.target1, plan.stop
        for note in dec.notes:
            msgs.append(("info", f"🛡️ {name}: {note}"))
        for a in dec.actions:
            pnl = execute_sell(port=port, state=state, name=name, qty=a.qty, price=a.price, reason=a.reason,
                               now=now, fmt=fmt, kind="🟢 자동 청산" if pnl_positive(a.price, plan) else "🔴 자동 청산")
            lvl = "success" if pnl >= 0 else "error"
            msgs.append((lvl, f"**[자동 청산]** {name} {a.qty}주 — {a.reason} (손익 {pnl:+,.0f}원)"))
    save_portfolio(port)
    state.save()
    return msgs


def pnl_positive(price: float, plan: TradePlan) -> bool:
    return price >= plan.entry


def log_signal(now, ticker, price, pivot, plan, gate, regime, breaker, executed, account: str = "기본"):
    journal_log_signal(now, ticker, price, pivot, plan, gate.decision, executed,
                       f"{regime.zone}({regime.score})", breaker.status, gate.blocks + gate.reviews,
                       path=signals_file(account))


# 앱 본문에서는 safety.이름 으로 부릅니다 (예전 import app_safety as safety 와 똑같이 쓰려고)
# <<< ENGINE-SHARED END
import types as _types
safety = _types.SimpleNamespace(**{_n: globals()[_n] for _n in ['C', 'is_kr_ticker', 'clean_account_name', 'account_dir', 'signals_file', 'load_portfolio', 'save_portfolio', 'load_state', 'reset_account', 'prepare_daily', 'combined_regime', 'mark_prices', 'equity_of', 'open_risk_of', 'breaker_status', 'plan_buy', 'execute_buy', 'execute_sell', 'run_exits', 'log_signal', 'BotState', 'TradePlan', 'load_user_rules', 'save_user_rules', 'clean_user_rules', 'set_user_rules']})
safety.journal = _types.SimpleNamespace(postmortem=postmortem)
safety.is_kr = is_kr_ticker


_acct = safety.clean_account_name(st.sidebar.text_input(
    "👤 내 모의 계좌 이름", value=st.session_state.get("account_name", "기본"),
    help="친구들과 같은 주소(Streamlit Cloud)를 쓰면 이름별로 계좌가 따로 저장됩니다."))
if st.session_state.get("account_name") != _acct:
    st.session_state.account_name = _acct
    st.session_state.pop("portfolio", None)
# v2.25: 이 계좌의 ⚙️ 내 매매기준을 이 사람 화면에만 적용 (친구 화면엔 영향 없음)
safety.set_user_rules(safety.load_user_rules(_acct), this_thread_only=True)

with st.sidebar.expander("🔔 디스코드 알림", expanded=False):
    st.toggle("알림 켜기", value=st.session_state.get("discord_on", True), key="discord_on",
              help="매수·매도·청산, 서킷브레이커, 장 마감 요약을 디스코드로 보내요.")
    if discord_url():
        st.caption("✅ .env 에서 웹후크 주소를 찾았어요")
    else:
        st.caption("⚠️ 주소가 없어요. AI_Project 폴더의 .env 파일에 `DISCORD_WEBHOOK_URL=주소` 한 줄을 넣고 앱을 다시 켜 주세요.")
    _dc1, _dc2 = st.columns(2)
    if _dc1.button("🔔 디스코드 테스트", use_container_width=True):
        _r = notify_discord("🔔 테스트 알림", ["연결 성공! 이제 매수·매도·청산·서킷브레이커·장 마감 요약이 여기로 와요."], 0x2EBD6B, wait=True)
        st.session_state.discord_msg = "✅ 보냈어요! 디스코드를 확인해 보세요" if _r[0] else f"⚠️ {_r[1]}"
    if _dc2.button("📤 오늘 요약", use_container_width=True, help="장 마감 요약을 지금 바로 보내요 (평소엔 평일 15:40 이후 앱을 켜면 하루 한 번 자동)"):
        st.session_state.discord_send_summary = True
        st.session_state.discord_msg = "📤 요약은 실시간 분석 화면에서 보내져요 (잠시 후 결과 표시)"
    if st.session_state.get("discord_msg"):
        st.caption(st.session_state.discord_msg)

def _port_mtime(acct):
    try:
        return (safety.account_dir(acct) / "portfolio.json").stat().st_mtime
    except Exception:
        return None


# v2.17: 자동매매 엔진(engine.py)이 계좌 파일을 바꾸면 화면도 새 내용으로 다시 읽음
if 'portfolio' in st.session_state and st.session_state.get("port_mtime") != _port_mtime(_acct) \
        and _port_mtime(_acct) is not None:
    st.session_state.pop("portfolio", None)

if 'portfolio' not in st.session_state:
    # v2.4: 서킷브레이커가 일·주·월 손실을 계산하려면 계좌가 새로고침 후에도 남아 있어야 해서 파일에 저장
    st.session_state.portfolio = safety.load_portfolio({
        "cash": 10000000,
        "holdings": {},
        "history": []
    }, _acct)
st.session_state.port_mtime = _port_mtime(_acct)


def engine_status_box():
    """사이드바: 자동매매 엔진(engine.py) 상태 = engine_status.json 의 마지막 확인 시각."""
    f = safety.account_dir(_acct) / "engine_status.json"
    if not f.exists():
        st.sidebar.caption("🤖 자동매매 엔진: 아직 안 켜졌어요 (engine.py)")
        return
    try:
        d = json.loads(f.read_text(encoding="utf-8"))
        last = datetime.fromisoformat(d["last_check"])
        ago = (datetime.now(KST) - last).total_seconds() / 60
        lim = max(10, d.get("interval_sec", 120) / 60 * 3)
        stt = d.get("state")
        if stt in ("running", "waiting") and ago <= lim:
            icon = "🟢 돌고 있어요"
        elif stt in ("sleeping", "closed"):
            icon = "😴 쉬는 중"
        elif stt == "error":
            icon = "⚠️ 오류"
        else:
            icon = "⚪ 멈춘 것 같아요"
        loc = last + timedelta(hours=LOCAL_UTC_OFFSET - 9)
        st.sidebar.caption(f"🤖 엔진 {icon} · 마지막 확인 {loc:%m/%d %H:%M} (현지, {ago:.0f}분 전)\n\n{d.get('message', '')}")
    except Exception:
        st.sidebar.caption("🤖 엔진 상태 파일을 읽지 못했어요")


engine_status_box()

def get_secret_key(key_name):
    val = os.getenv(key_name)
    if not val:
        try:
            val = st.secrets.get(key_name, "")
        except Exception:
            val = ""
    return str(val).strip()

# ==========================================
# 0-1. 순수 Pandas 보조지표 & VCP(변동성 수축) 채점 엔진
# ==========================================
def calculate_vcp_score(df_in):
    try:
        if df_in is None or len(df_in) < 35:
            return {"total": 0, "high_prox": 0, "trend": 0, "contraction": 0, "vol_dry": 0, "detail": "데이터 부족"}
        
        d = df_in.tail(60).copy()
        close = d['Close'].astype(float)
        high = d['High'].astype(float)
        low = d['Low'].astype(float)
        vol = d['Volume'].astype(float) if 'Volume' in d.columns else pd.Series(1.0, index=d.index)

        cp = float(close.iloc[-1])
        high_60 = float(high.max())

        prox_ratio = (cp / high_60) if high_60 > 0 else 0
        if prox_ratio >= 0.96:
            s_high = 25.0
        elif prox_ratio >= 0.85:
            s_high = round(((prox_ratio - 0.85) / 0.11) * 25.0, 1)
        else:
            s_high = 0.0

        base_p = float(close.iloc[0])
        ret_60 = ((cp - base_p) / base_p) * 100 if base_p > 0 else 0
        ema20 = float(close.ewm(span=20, adjust=False).mean().iloc[-1])
        s_trend = 0.0
        if ret_60 >= 15:
            s_trend += 18.0
        elif ret_60 > 0:
            s_trend += round((ret_60 / 15.0) * 18.0, 1)
        if cp > ema20:
            s_trend += 7.0
        s_trend = min(25.0, s_trend)

        daily_range = ((high - low) / close.replace(0, 1e-9)) * 100
        prev_range = float(daily_range.iloc[-30:-10].mean()) if len(daily_range) >= 30 else float(daily_range.mean())
        curr_range = float(daily_range.iloc[-10:].mean())
        if prev_range > 0 and curr_range < prev_range:
            shrink_ratio = curr_range / prev_range
            s_cont = round(min(25.0, max(5.0, (1.0 - shrink_ratio) * 50.0)), 1)
        else:
            s_cont = 5.0

        prev_vol = float(vol.iloc[-30:-10].mean()) if len(vol) >= 30 else float(vol.mean())
        curr_vol = float(vol.iloc[-10:].mean())
        if prev_vol > 0 and curr_vol < prev_vol:
            vol_ratio = curr_vol / prev_vol
            s_vol = round(min(25.0, max(5.0, (1.0 - vol_ratio) * 45.0)), 1)
        else:
            s_vol = 5.0

        total = round(s_high + s_trend + s_cont + s_vol, 1)
        detail = (
            f"고점근접 {s_high}/25 (고점대비 {prox_ratio*100:.1f}%) · "
            f"상승추세 {s_trend}/25 (60일 {ret_60:+.1f}%) · "
            f"변동수축 {s_cont}/25 ({prev_range:.1f}%→{curr_range:.1f}%) · "
            f"거래량감소 {s_vol}/25 (×{curr_vol/prev_vol if prev_vol>0 else 1:.2f})"
        )
        return {
            "total": total, "high_prox": s_high, "trend": s_trend,
            "contraction": s_cont, "vol_dry": s_vol, "detail": detail
        }
    except Exception:
        return {"total": 0, "high_prox": 0, "trend": 0, "contraction": 0, "vol_dry": 0, "detail": "계산 오류"}

def add_technical_indicators(df_in):
    d = df_in.copy()
    close = d['Close'].astype(float)
    high = d['High'].astype(float)
    low = d['Low'].astype(float)
    vol = d['Volume'].astype(float) if 'Volume' in d.columns else pd.Series(0.0, index=d.index)

    d['EMA_20'] = close.ewm(span=20, adjust=False).mean()

    ema12 = close.ewm(span=12, adjust=False).mean()
    ema26 = close.ewm(span=26, adjust=False).mean()
    d['MACD_12_26_9'] = ema12 - ema26
    d['MACDs_12_26_9'] = d['MACD_12_26_9'].ewm(span=9, adjust=False).mean()

    delta = close.diff()
    gain = delta.clip(lower=0).rolling(window=14).mean()
    loss = (-delta.clip(upper=0)).rolling(window=14).mean()
    d['RSI_14'] = 100 - (100 / (1 + (gain / loss.replace(0, 1e-9))))

    low14 = low.rolling(window=14).min()
    high14 = high.rolling(window=14).max()
    d['STOCHk_14_3_3'] = ((close - low14) / (high14 - low14).replace(0, 1e-9)) * 100
    d['STOCHd_14_3_3'] = d['STOCHk_14_3_3'].rolling(window=3).mean()

    direction = close.diff().apply(lambda x: 1.0 if x > 0 else (-1.0 if x < 0 else 0.0))
    d['OBV'] = (direction * vol).cumsum()

    prev_close = close.shift(1)
    tr = pd.concat([high - low, (high - prev_close).abs(), (low - prev_close).abs()], axis=1).max(axis=1)
    d['ATRr_14'] = tr.rolling(window=14).mean()

    tenkan = (high.rolling(window=9).max() + low.rolling(window=9).min()) / 2
    kijun = (high.rolling(window=26).max() + low.rolling(window=26).min()) / 2
    d['ISA_9'] = ((tenkan + kijun) / 2).shift(26)
    d['ISB_26'] = ((high.rolling(window=52).max() + low.rolling(window=52).min()) / 2).shift(26)

    d['VWAP'] = (close * vol).cumsum() / vol.cumsum().replace(0, 1e-9) if 'Volume' in d.columns else 0
    d['BB_Middle'] = close.rolling(window=20).mean()
    d['BB_Std'] = close.rolling(window=20).std()
    d['BB_Upper'] = d['BB_Middle'] + (2 * d['BB_Std'])
    d['BB_Lower'] = d['BB_Middle'] - (2 * d['BB_Std'])

    return d

# ==========================================
# 0-2. 무설치 직통 수급(BeautifulSoup) & DART REST API 엔진
# ==========================================
def calc_consecutive_days(series_vals):
    if len(series_vals) == 0:
        return "데이터 없음"
    last_val = series_vals[-1]
    if last_val == 0:
        return "보합(0)"
    is_buy = last_val > 0
    streak = 0
    for v in reversed(series_vals):
        if (is_buy and v > 0) or (not is_buy and v < 0):
            streak += 1
        else:
            break
    return f"{streak}일 연속 {'순매수' if is_buy else '순매도'}"

@st.cache_data(ttl=1800)
def fetch_krx_investor_flow(yf_symbol):
    if not yf_symbol.endswith(('.KS', '.KQ')):
        return {"is_kr": False, "summary": "미국 주식 (KRX 수급 해당 없음)", "foreign_streak": "-", "inst_streak": "-", "co_buy_days": 0, "intensity": 0.0}
    
    clean_code = yf_symbol.split('.')[0]
    try:
        url = f"https://finance.naver.com/item/frgn.naver?code={clean_code}"
        headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}
        resp = requests.get(url, headers=headers, timeout=6)
        soup = BeautifulSoup(resp.content.decode('euc-kr', 'replace'), 'html.parser')

        rows_data = []
        for tr in soup.find_all('tr'):
            tds = [td.get_text(strip=True) for td in tr.find_all('td')]
            if len(tds) >= 7 and re.match(r'\d{4}\.\d{2}\.\d{2}', tds[0]):
                try:
                    vol_v = int(tds[4].replace(',', ''))
                    inst_v = int(tds[5].replace(',', '').replace('+', ''))
                    for_v = int(tds[6].replace(',', '').replace('+', ''))
                    rows_data.append((tds[0], vol_v, inst_v, for_v))
                except Exception:
                    continue
            if len(rows_data) >= 10:
                break

        if len(rows_data) < 3:
            return {"is_kr": True, "summary": "수급 데이터 일시 지연", "foreign_streak": "-", "inst_streak": "-", "co_buy_days": 0, "intensity": 0.0}

        rows_data = rows_data[::-1]
        v_vals = [r[1] for r in rows_data]
        i_vals = [r[2] for r in rows_data]
        f_vals = [r[3] for r in rows_data]

        f_streak = calc_consecutive_days(f_vals)
        i_streak = calc_consecutive_days(i_vals)
        co_buy_days = sum(1 for f, i in zip(f_vals[-5:], i_vals[-5:]) if f > 0 and i > 0)

        net_vol_5d = sum(f_vals[-5:]) + sum(i_vals[-5:])
        tot_vol_5d = sum(v_vals[-5:])
        intensity = round((net_vol_5d / tot_vol_5d) * 100, 2) if tot_vol_5d > 0 else 0.0

        summary = (
            f"외국인 {f_streak}, 기관 {i_streak} · "
            f"최근 5일 동반 순매수 {co_buy_days}일 · "
            f"거래량 대비 순매수 강도 {intensity:+.2f}%"
        )
        return {
            "is_kr": True, "summary": summary,
            "foreign_streak": f_streak, "inst_streak": i_streak,
            "co_buy_days": co_buy_days, "intensity": intensity
        }
    except Exception as e:
        return {"is_kr": True, "summary": f"수급 조회 지연 ({type(e).__name__})", "foreign_streak": "-", "inst_streak": "-", "co_buy_days": 0, "intensity": 0.0}

@st.cache_data(ttl=86400)
def get_dart_corp_map(dart_key):
    try:
        url = f"https://opendart.fss.or.kr/api/corpCode.xml?crtfc_key={dart_key}"
        resp = requests.get(url, timeout=15)
        with zipfile.ZipFile(io.BytesIO(resp.content)) as zf:
            xml_bytes = zf.read('CORPCODE.xml')
        root = ET.fromstring(xml_bytes)
        mapping = {}
        for item in root.findall('list'):
            sc = (item.findtext('stock_code') or '').strip()
            cc = (item.findtext('corp_code') or '').strip()
            if sc and cc:
                mapping[sc] = cc
        return mapping
    except Exception:
        return {}

@st.cache_data(ttl=1800)
def fetch_dart_disclosures(yf_symbol):
    if not yf_symbol.endswith(('.KS', '.KQ')):
        return {"is_kr": False, "summary": "미국 주식 (DART 해당 없음)", "count": 0, "bad_count": 0, "items": []}

    dart_key = get_secret_key("DART_API_KEY")
    if not dart_key:
        return {"is_kr": True, "summary": "DART_API_KEY 미인식 (Secrets 확인 후 Reboot app 필요)", "count": 0, "bad_count": 0, "items": []}

    clean_code = yf_symbol.split('.')[0]
    try:
        corp_map = get_dart_corp_map(dart_key)
        corp_code = corp_map.get(clean_code)
        if not corp_code:
            return {"is_kr": True, "summary": "DART 고유번호 매핑 대기 중", "count": 0, "bad_count": 0, "items": []}

        bgn_de = (datetime.now() - timedelta(days=7)).strftime("%Y%m%d")
        end_de = datetime.now().strftime("%Y%m%d")
        api_url = (
            f"https://opendart.fss.or.kr/api/list.json?"
            f"crtfc_key={dart_key}&corp_code={corp_code}&bgn_de={bgn_de}&end_de={end_de}&page_count=10"
        )
        data = requests.get(api_url, timeout=6).json()
        status = data.get("status")

        if status == "013":
            return {"is_kr": True, "summary": "최근 7일 공시 0건 (특이사항 없음)", "count": 0, "bad_count": 0, "items": []}
        if status != "000":
            return {"is_kr": True, "summary": f"DART 응답 코드({status}): {data.get('message', '')}", "count": 0, "bad_count": 0, "items": []}

        items_list = data.get("list", [])
        good_kw = ["단일판매", "공급계약", "자기주식취득", "무상증자", "영업(잠정)실적", "배당"]
        bad_kw = ["유상증자", "전환사채", "신주인수권부사채", "불성실공시", "횡령", "배임", "감자", "영업정지"]

        good_cnt, bad_cnt, neu_cnt = 0, 0, 0
        titles = []
        for row in items_list[:5]:
            r_nm = str(row.get('report_nm', ''))
            r_dt = str(row.get('rcept_dt', ''))
            titles.append(f"[{r_dt}] {r_nm}")
            if any(k in r_nm for k in bad_kw):
                bad_cnt += 1
            elif any(k in r_nm for k in good_kw):
                good_cnt += 1
            else:
                neu_cnt += 1

        tot = len(items_list)
        summary = f"최근 7일 공시 {tot}건 (호재성 {good_cnt} · 악재성 {bad_cnt} · 일반/지분 {neu_cnt})"
        return {
            "is_kr": True, "summary": summary,
            "count": tot, "bad_count": bad_cnt, "items": titles
        }
    except Exception as e:
        return {"is_kr": True, "summary": f"DART 조회 지연 ({type(e).__name__})", "count": 0, "bad_count": 0, "items": []}

# ==========================================
# 1. 히스토리(스냅샷) 저장 및 불러오기
# ==========================================
HISTORY_FILE = "scenario_history.json"

def load_history():
    if os.path.exists(HISTORY_FILE):
        try:
            with open(HISTORY_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return {}
    return {}

def save_history(record_key, data):
    history = load_history()
    history[record_key] = data
    with open(HISTORY_FILE, "w", encoding="utf-8") as f:
        json.dump(history, f, ensure_ascii=False, indent=4)

# ==========================================
# 2. 실시간 구글 뉴스 RSS 수집 엔진
# ==========================================
def fetch_realtime_news(query):
    try:
        encoded_query = urllib.parse.quote(f"{query} 주가")
        rss_url = f"https://news.google.com/rss/search?q={encoded_query}&hl=ko&gl=KR&ceid=KR:ko"
        resp = requests.get(rss_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=5)
        root = ET.fromstring(resp.content)
        items = root.findall('./channel/item')
        
        headlines = []
        for item in items[:5]:
            title = item.find('title').text or ""
            clean_title = re.sub(r' - .*$', '', title)
            headlines.append(f"• {clean_title}")
        return headlines if headlines else ["당일 수집된 최신 뉴스가 없습니다."]
    except Exception:
        return ["실시간 뉴스 수집 지연"]

def fetch_detailed_news(query, max_items=15):
    try:
        encoded_query = urllib.parse.quote(query)
        rss_url = f"https://news.google.com/rss/search?q={encoded_query}&hl=ko&gl=KR&ceid=KR:ko"
        resp = requests.get(rss_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=5)
        root = ET.fromstring(resp.content)
        items = root.findall('./channel/item')
        
        news_items = []
        for item in items[:max_items]:
            raw_title = item.find('title').text or ""
            link = item.find('link').text or ""
            pub_date = item.find('pubDate').text or ""
            parts = raw_title.rsplit(' - ', 1)
            title = parts[0]
            source = parts[1] if len(parts) > 1 else "언론사"
            news_items.append({
                "title": title,
                "source": source,
                "link": link,
                "pub_date": pub_date[:16]
            })
        return news_items
    except Exception:
        return []

# ==========================================
# 2-1. 매크로 시장 온도계 (ON/OFF 스위치) 엔진
# ==========================================
MACRO_FDR_CODES = {"^KS11": ["KS11"], "^IXIC": ["IXIC"], "KRW=X": ["USD/KRW"], "^TNX": ["US10YT", "US10YT=X"]}

def _macro_hist(sym):
    """v2.5: 시장 지표 일봉. ① yfinance → ② yfinance download → ③ FinanceDataReader.
    주말·휴일에도 마지막 거래일까지 돌려주므로 값이 '-'로 비지 않게 합니다."""
    try:
        h = yf.Ticker(sym).history(period="3mo", interval="1d")
        if h is not None and len(h.dropna(subset=['Close'])) >= 2:
            return h.dropna(subset=['Close'])
    except Exception:
        pass
    try:
        h = yf.download(sym, period="3mo", interval="1d", progress=False, auto_adjust=False)
        if h is not None and not h.empty:
            if isinstance(h.columns, pd.MultiIndex):
                h.columns = h.columns.get_level_values(0)
            h = h.dropna(subset=['Close'])
            if len(h) >= 2:
                return h
    except Exception:
        pass
    start = (datetime.now() - timedelta(days=120)).strftime("%Y-%m-%d")
    for code in MACRO_FDR_CODES.get(sym, []):
        try:
            h = fdr.DataReader(code, start)
            if h is not None and not h.empty and 'Close' in h.columns:
                h = h.dropna(subset=['Close'])
                if len(h) >= 2:
                    return h
        except Exception:
            continue
    for url in MACRO_NAVER_URLS.get(sym, []):
        try:
            h = _naver_close_series(url)
            if len(h) >= 2:
                return h
        except Exception:
            continue
    return pd.DataFrame(columns=['Close'])

# v2.5: 야후가 막힐 때 쓰는 네이버 증권 시세 (해외지수·환율·미국채)
MACRO_NAVER_URLS = {
    "^IXIC": ["https://api.stock.naver.com/index/.IXIC/price?pageSize=60&page=1"],
    "KRW=X": ["https://m.stock.naver.com/front-api/marketIndex/prices?category=exchange&reutersCode=FX_USDKRW&page=1&pageSize=60"],
    "^TNX": ["https://m.stock.naver.com/front-api/marketIndex/prices?category=bond&reutersCode=US10YT%3DRR&page=1&pageSize=60"],
}

def _naver_close_series(url):
    r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
    data = r.json()
    rows = data.get("result", data) if isinstance(data, dict) else data
    if isinstance(rows, dict):
        rows = rows.get("prices") or rows.get("items") or []
    out = {}
    for it in rows or []:
        d = it.get("localTradedAt") or it.get("localTradeDate") or it.get("tradeDate")
        c = it.get("closePrice") or it.get("closePriceRaw")
        if d and c not in (None, ""):
            out[pd.Timestamp(str(d)[:10])] = float(str(c).replace(",", ""))
    return pd.DataFrame({"Close": pd.Series(out)}).sort_index()

@st.cache_data(ttl=600)
def load_macro_dashboard():
    macro_tickers = {
        "코스피": "^KS11",
        "나스닥": "^IXIC",
        "원/달러": "KRW=X",
        "미 국채 10년": "^TNX"
    }
    macro_info = {}
    score = 0
    reasons = []

    for label, sym in macro_tickers.items():
        try:
            hist = _macro_hist(sym)
            if len(hist) >= 2:
                cur = float(hist['Close'].iloc[-1])
                prev = float(hist['Close'].iloc[-2])
                chg_pct = ((cur - prev) / prev) * 100 if prev != 0 else 0.0
                ema20 = float(hist['Close'].ewm(span=20, adjust=False).mean().iloc[-1])
                above_ema = cur > ema20
                macro_info[label] = {
                    "price": round(cur, 2),
                    "chg_pct": round(chg_pct, 2),
                    "above_ema20": above_ema
                }
            else:
                macro_info[label] = {"price": None, "chg_pct": 0.0, "above_ema20": True}
        except Exception:
            macro_info[label] = {"price": None, "chg_pct": 0.0, "above_ema20": True}

    ks = macro_info["코스피"]
    if ks["price"] is not None:
        if ks["above_ema20"]:
            score += 1
        else:
            score -= 1
            reasons.append("코스피 20일선 하회")
        if ks["chg_pct"] <= -1.5:
            score -= 1
            reasons.append(f"코스피 급락({ks['chg_pct']:+.2f}%)")

    nq = macro_info["나스닥"]
    if nq["price"] is not None:
        if nq["above_ema20"]:
            score += 1
        else:
            score -= 1
            reasons.append("나스닥 20일선 하회")
        if nq["chg_pct"] <= -1.5:
            score -= 1
            reasons.append(f"나스닥 급락({nq['chg_pct']:+.2f}%)")

    fx = macro_info["원/달러"]
    if fx["price"] is not None:
        if fx["chg_pct"] >= 0.8 or fx["price"] >= 1450:
            score -= 1
            reasons.append(f"고환율/환율 급등({fx['price']:,.1f}원)")
        elif fx["chg_pct"] <= -0.5:
            score += 1

    tnx = macro_info["미 국채 10년"]
    if tnx["price"] is not None:
        if tnx["chg_pct"] >= 2.5 or tnx["price"] >= 4.7:
            score -= 1
            reasons.append(f"미 국채금리 부담({tnx['price']:.2f}%)")

    if score >= 1:
        switch_state = "ON"
        switch_badge = "🟢 시장 ON (정상 매매)"
        switch_desc = "주요 지수 추세와 환율·금리가 안정적입니다. VCP·초록불 종목 정상 진입이 유리합니다."
    elif score >= -1:
        switch_state = "CAUTION"
        switch_badge = "🟡 시장 주의 (소액 분할)"
        switch_desc = "혼조세 또는 일부 거시 부담(" + (", ".join(reasons) if reasons else "방향성 탐색") + ")이 있습니다. 비중을 줄여 접근하세요."
    else:
        switch_state = "OFF"
        switch_badge = "🔴 시장 OFF (매수 경계)"
        switch_desc = "거시 환경 악화(" + ", ".join(reasons) + ")로 하락 압력이 큽니다. 신규 매수를 자제하고 현금을 지키세요."

    return {
        "metrics": macro_info,
        "score": score,
        "state": switch_state,
        "badge": switch_badge,
        "desc": switch_desc,
        "reasons": reasons
    }

# ==========================================
# 3. 종목 사전 데이터 & 거래대금/시총 상위 리스트 불러오기
# ==========================================
# 미국 주식: 자주 쓰는 종목 한글 이름 (티커: (한글, 영문))
US_KR_NAMES = {
    "NVDA": ("엔비디아", "NVIDIA"), "AAPL": ("애플", "Apple"), "MSFT": ("마이크로소프트", "Microsoft"),
    "TSLA": ("테슬라", "Tesla"), "AMD": ("AMD", "Advanced Micro Devices"), "AVGO": ("브로드컴", "Broadcom"),
    "VRT": ("버티브 홀딩스", "Vertiv"), "ETN": ("이튼", "Eaton"), "SMCI": ("슈퍼마이크로", "Super Micro Computer"),
    "PLTR": ("팔란티어", "Palantir"), "META": ("메타", "Meta Platforms"), "GOOGL": ("알파벳", "Alphabet"),
    "AMZN": ("아마존", "Amazon"), "ANET": ("아리스타 네트웍스", "Arista Networks"),
    "CRWD": ("크라우드스트라이크", "CrowdStrike"), "PANW": ("팔로알토", "Palo Alto Networks"),
    "GOOG": ("알파벳 C", "Alphabet C"), "NFLX": ("넷플릭스", "Netflix"), "TSM": ("TSMC", "Taiwan Semiconductor"),
    "INTC": ("인텔", "Intel"), "QCOM": ("퀄컴", "Qualcomm"), "MU": ("마이크론", "Micron"),
    "ASML": ("ASML", "ASML Holding"), "ARM": ("ARM 홀딩스", "Arm Holdings"), "ORCL": ("오라클", "Oracle"),
    "CRM": ("세일즈포스", "Salesforce"), "ADBE": ("어도비", "Adobe"), "IBM": ("IBM", "IBM"),
    "CSCO": ("시스코", "Cisco"), "TXN": ("텍사스 인스트루먼트", "Texas Instruments"), "LRCX": ("램리서치", "Lam Research"),
    "AMAT": ("어플라이드 머티어리얼즈", "Applied Materials"), "KLAC": ("KLA", "KLA Corp"), "MRVL": ("마벨 테크놀로지", "Marvell"),
    "SNOW": ("스노우플레이크", "Snowflake"), "NOW": ("서비스나우", "ServiceNow"), "SHOP": ("쇼피파이", "Shopify"),
    "UBER": ("우버", "Uber"), "ABNB": ("에어비앤비", "Airbnb"), "COIN": ("코인베이스", "Coinbase"),
    "MSTR": ("마이크로스트래티지", "MicroStrategy (Strategy)"), "HOOD": ("로빈후드", "Robinhood"),
    "SOFI": ("소파이", "SoFi"), "RIVN": ("리비안", "Rivian"), "LCID": ("루시드", "Lucid"),
    "NIO": ("니오", "NIO"), "BABA": ("알리바바", "Alibaba"), "PDD": ("PDD (테무)", "PDD Holdings"),
    "IONQ": ("아이온큐", "IonQ"), "RGTI": ("리게티 컴퓨팅", "Rigetti Computing"), "QBTS": ("디웨이브 퀀텀", "D-Wave Quantum"),
    "SOUN": ("사운드하운드", "SoundHound AI"), "RKLB": ("로켓랩", "Rocket Lab"), "ASTS": ("AST 스페이스모바일", "AST SpaceMobile"),
    "OKLO": ("오클로", "Oklo"), "SMR": ("뉴스케일 파워", "NuScale Power"), "CEG": ("컨스텔레이션 에너지", "Constellation Energy"),
    "VST": ("비스트라", "Vistra"), "GEV": ("GE 버노바", "GE Vernova"), "DELL": ("델", "Dell"),
    "HPE": ("HPE", "Hewlett Packard Enterprise"), "APP": ("앱러빈", "AppLovin"), "CRWV": ("코어위브", "CoreWeave"),
    "TEM": ("템퍼스 AI", "Tempus AI"), "HIMS": ("힘스앤허스", "Hims & Hers"), "CRCL": ("서클", "Circle"),
    "BRK-B": ("버크셔 해서웨이", "Berkshire Hathaway"), "JPM": ("JP모건", "JPMorgan Chase"), "BAC": ("뱅크오브아메리카", "Bank of America"),
    "V": ("비자", "Visa"), "MA": ("마스터카드", "Mastercard"), "PYPL": ("페이팔", "PayPal"),
    "WMT": ("월마트", "Walmart"), "COST": ("코스트코", "Costco"), "KO": ("코카콜라", "Coca-Cola"),
    "PEP": ("펩시코", "PepsiCo"), "MCD": ("맥도날드", "McDonald's"), "SBUX": ("스타벅스", "Starbucks"),
    "NKE": ("나이키", "Nike"), "DIS": ("디즈니", "Disney"), "LLY": ("일라이 릴리", "Eli Lilly"),
    "NVO": ("노보 노디스크", "Novo Nordisk"), "UNH": ("유나이티드헬스", "UnitedHealth"), "JNJ": ("존슨앤존슨", "Johnson & Johnson"),
    "PFE": ("화이자", "Pfizer"), "MRNA": ("모더나", "Moderna"), "XOM": ("엑슨모빌", "Exxon Mobil"),
    "CVX": ("셰브론", "Chevron"), "BA": ("보잉", "Boeing"), "LMT": ("록히드마틴", "Lockheed Martin"),
    "GE": ("GE 에어로스페이스", "GE Aerospace"), "CAT": ("캐터필러", "Caterpillar"), "O": ("리얼티인컴", "Realty Income"),
    "SPY": ("S&P500 ETF (SPY)", "SPDR S&P 500 ETF"), "QQQ": ("나스닥100 ETF (QQQ)", "Invesco QQQ"),
    "VOO": ("S&P500 ETF (VOO)", "Vanguard S&P 500 ETF"), "SCHD": ("배당 ETF (SCHD)", "Schwab US Dividend Equity ETF"),
    "TQQQ": ("나스닥 3배 ETF (TQQQ)", "ProShares UltraPro QQQ"), "SOXL": ("반도체 3배 ETF (SOXL)", "Direxion Semiconductor Bull 3X"),
    "SOXX": ("반도체 ETF (SOXX)", "iShares Semiconductor ETF"), "JEPI": ("커버드콜 ETF (JEPI)", "JPMorgan Equity Premium Income"),
}
US_AI_TECH_TICKERS = ["NVDA", "AAPL", "MSFT", "TSLA", "AMD", "AVGO", "VRT", "ETN", "SMCI",
                      "PLTR", "META", "GOOGL", "AMZN", "ANET", "CRWD", "PANW"]


def us_label(sym, eng=None):
    """미국 종목 표시 이름: '엔비디아 (NVDA) · NVIDIA'  /  한글 이름이 없으면 'Snap Inc (SNAP)'"""
    kor, eng0 = US_KR_NAMES.get(sym, (None, None))
    eng = eng0 or eng or sym
    if kor:
        if kor.endswith(f"({sym})"):
            return f"{kor} · {eng}"
        return f"{kor} ({sym}) · {eng}"
    return f"{eng} ({sym})"


US_AI_TECH_STOCKS = {us_label(s): s for s in US_AI_TECH_TICKERS}


def _naver_us_exchange(exchange, max_rows=4000):
    """네이버 증권 해외주식 목록 (한글 이름 포함). 시가총액 큰 순."""
    hdr = {"user-agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36"}
    url = "https://api.stock.naver.com/stock/exchange/{ex}/marketValue?page={p}&pageSize=100"
    try:
        first = requests.get(url.format(ex=exchange, p=1), headers=hdr, timeout=6).json()
    except Exception:
        url = url.replace("https://", "http://")
        first = requests.get(url.format(ex=exchange, p=1), headers=hdr, timeout=6).json()
    total = min(int(first.get("totalCount", 0) or 0), max_rows)
    pages = list(range(2, (total + 99) // 100 + 1))
    out = list(first.get("stocks", []))

    def _get(p):
        try:
            return requests.get(url.format(ex=exchange, p=p), headers=hdr, timeout=6).json().get("stocks", [])
        except Exception:
            return []
    if pages:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=8) as ex:
            for part in ex.map(_get, pages):
                out.extend(part)
    rows = []
    for s in out:
        sym = (s.get("symbolCode") or "").strip()
        if sym:
            rows.append({"Symbol": sym.replace(".", "-"), "Kor": (s.get("stockName") or "").strip(),
                         "Name": (s.get("stockNameEng") or "").strip(), "Reuters": (s.get("reutersCode") or "").strip()})
    return rows


# ── v2.15 미국 종목 시세 예비 경로: yfinance가 막혀도 ② FDR(야후 차트 직접) ③ 네이버 해외주식 ④ stooq 순서로 시도 ──
US_REUTERS = {}      # 티커 → 네이버 reutersCode (예: TSLA → TSLA.O). 미국 종목 목록을 받을 때 채워짐
_NAVER_HDR = {"user-agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36",
              "referer": "https://m.stock.naver.com/"}


def _num(x):
    try:
        return float(str(x).replace(",", ""))
    except Exception:
        return float("nan")


def _ohlcv_clean(df):
    df = df[[c for c in ["Open", "High", "Low", "Close", "Volume"] if c in df.columns]].copy()
    df.index = pd.to_datetime(df.index)
    try:
        df.index = df.index.tz_localize(None)
    except Exception:
        pass
    return df.dropna(subset=["Close"]).sort_index()


def _naver_us_daily(symbol, start):
    sym = symbol.upper()
    cands = [US_REUTERS.get(sym), f"{sym}.O", sym, f"{sym}.N", f"{sym}.K"]
    cands += [c.replace("-", ".") for c in cands if c and "-" in c]
    s, e = start.strftime("%Y%m%d"), datetime.now().strftime("%Y%m%d")
    last = "응답 없음"
    for rc in dict.fromkeys(c for c in cands if c):
        for url in (f"https://api.stock.naver.com/chart/foreign/item/{rc}/day?startDateTime={s}0000&endDateTime={e}2359",
                    f"https://api.stock.naver.com/chart/foreign/item/{rc}?periodType=dayCandle"):
            try:
                r = requests.get(url, headers=_NAVER_HDR, timeout=5)
                if r.status_code != 200:
                    last = f"HTTP {r.status_code}"
                    continue
                j = r.json()
                items = j if isinstance(j, list) else (j.get("priceInfos") or j.get("result") or j.get("datas") or [])
                rows = []
                for it in items:
                    d = str(it.get("localDate") or it.get("localTradedAt") or it.get("date") or "")[:10].replace("-", "")
                    if len(d) < 8:
                        continue
                    rows.append({"Date": pd.Timestamp(d[:8]), "Open": _num(it.get("openPrice")), "High": _num(it.get("highPrice")),
                                 "Low": _num(it.get("lowPrice")), "Close": _num(it.get("closePrice")),
                                 "Volume": _num(it.get("accumulatedTradingVolume", 0))})
                if len(rows) >= 2:
                    df = _ohlcv_clean(pd.DataFrame(rows).set_index("Date"))
                    df = df[df.index >= pd.Timestamp(start.date())]
                    if len(df) >= 2:
                        return df
                last = "빈 데이터"
            except Exception as ex:
                last = type(ex).__name__
    raise RuntimeError(last)


def _stooq_us_daily(symbol, start):
    url = f"https://stooq.com/q/d/l/?s={symbol.lower().replace('-', '.')}.us&d1={start.strftime('%Y%m%d')}&d2={datetime.now().strftime('%Y%m%d')}&i=d"
    r = requests.get(url, headers=_NAVER_HDR, timeout=6)
    txt = r.text.strip()
    if r.status_code != 200 or not txt.lower().startswith("date"):
        raise RuntimeError(f"HTTP {r.status_code} · {txt[:40]}")
    df = pd.read_csv(io.StringIO(txt), parse_dates=["Date"]).set_index("Date")
    df = _ohlcv_clean(df)
    if len(df) < 2:
        raise RuntimeError("빈 데이터")
    return df


def us_daily(symbol, days=400, skip=()):
    """미국 종목 일봉 (df, 출처). 모두 실패하면 RuntimeError('출처별 짧은 원인')."""
    start = datetime.now() - timedelta(days=days)
    errors = []
    for name, fn in (("FinanceDataReader", lambda: _ohlcv_clean(fdr.DataReader(symbol, start.strftime("%Y-%m-%d")))),
                     ("네이버 해외주식", lambda: _naver_us_daily(symbol, start)),
                     ("stooq", lambda: _stooq_us_daily(symbol, start))):
        if name in skip:
            continue
        try:
            df = fn()
            if df is not None and len(df) >= 2:
                return df, name
            errors.append(f"{name}: 빈 데이터")
        except Exception as ex:
            msg = str(ex)[:60]
            errors.append(f"{name}: {type(ex).__name__}{(' ' + msg) if msg and msg != type(ex).__name__ else ''}")
    raise RuntimeError(" / ".join(errors))


def yf_fix_hint(err_text):
    """오류 글자를 보고 yfinance 업데이트가 도움이 될지 판단."""
    t = err_text or ""
    if any(k in t for k in ("RateLimit", "Too Many Requests", "JSONDecodeError", "Expecting value", "crumb", "Unauthorized", "401", "YFTzMissing", "YFPricesMissing", "possibly delisted")):
        return "yfinance가 야후 쪽 변경으로 막힌 것 같아요 → 터미널에서 `pip install -U yfinance` 를 한 번 실행하고 앱을 다시 켜 보세요."
    return ""


@st.cache_data(ttl=86400, show_spinner="🇺🇸 미국 상장 종목 목록을 불러오는 중이에요 (하루 한 번)...")
def _us_listing_rows():
    """성공했을 때만 하루 동안 기억 (실패하면 예외 → 다음 실행 때 다시 시도)"""
    rows, src = [], ""
    try:
        for ex in ["NASDAQ", "NYSE", "AMEX"]:
            try:
                rows += _naver_us_exchange(ex)
            except Exception:
                pass
        if rows:
            src = "네이버 (나스닥·뉴욕·아멕스 전체)"
    except Exception:
        rows = []
    if not rows:
        for mk in ["S&P500", "NASDAQ", "NYSE"]:
            try:
                df = fdr.StockListing(mk)
                if df is not None and not df.empty:
                    for _, r in df.iterrows():
                        rows.append({"Symbol": str(r.get("Symbol", "")).replace(".", "-"), "Kor": "", "Name": str(r.get("Name", ""))})
                    src = f"FinanceDataReader ({mk})"
                    if mk == "S&P500":
                        break
            except Exception:
                continue
    if not rows:
        raise RuntimeError("미국 종목 목록을 받지 못했어요")
    return rows, src


def get_us_stocks():
    """미국 상장 종목 전체 {표시 이름: 티커}. 1) 네이버 (나스닥·뉴욕·아멕스, 한글 이름) 2) FDR S&P500 3) 기본 목록"""
    try:
        rows, src = _us_listing_rows()
    except Exception:
        rows, src = [], "기본 목록 (전체 목록 불러오기 실패)"
    out = dict(US_AI_TECH_STOCKS)
    for s in US_KR_NAMES:                       # 자주 쓰는 종목은 목록이 실패해도 항상 들어가게
        out.setdefault(us_label(s), s)
    seen = set(out.values())
    for r in rows:
        if r.get("Reuters"):
            US_REUTERS[r["Symbol"].upper()] = r["Reuters"]
    for r in rows:
        sym = r["Symbol"]
        if not sym or sym in seen:
            continue
        seen.add(sym)
        if sym in US_KR_NAMES:
            lab = us_label(sym)
        elif r["Kor"] and r["Name"] and r["Kor"] != r["Name"]:
            lab = f"{r['Kor']} ({sym}) · {r['Name']}"
        else:
            lab = f"{r['Name'] or r['Kor'] or sym} ({sym})"
        out.setdefault(lab, sym)
    return out, src


@st.cache_data(ttl=86400)
def get_krx_dataframe():
    try:
        krx = fdr.StockListing('KRX')
        krx['yf_code'] = krx.apply(lambda r: r['Code'] + ('.KS' if r['Market'] == 'KOSPI' else '.KQ'), axis=1)
        return krx
    except Exception:
        return pd.DataFrame()

@st.cache_data(ttl=86400)
def get_all_stocks():
    krx = get_krx_dataframe()
    if not krx.empty:
        stock_dict = dict(zip(krx['Name'], krx['yf_code']))
    else:
        stock_dict = {
            "삼성전자": "005930.KS", "SK하이닉스": "000660.KS",
            "현대차": "005380.KS", "NAVER": "035420.KS"
        }
    return stock_dict

def get_scan_universe(scope, favorites_list, all_stocks_dict):
    krx = get_krx_dataframe()
    if scope == "🔥 오늘 거래대금 상위 50개 (주도주)":
        if not krx.empty:
            sort_col = 'Amount' if 'Amount' in krx.columns else ('Volume' if 'Volume' in krx.columns else None)
            if sort_col:
                top_df = krx.sort_values(by=sort_col, ascending=False).head(50)
                return dict(zip(top_df['Name'], top_df['yf_code']))
        return {k: v for k, v in list(all_stocks_dict.items())[:30] if v != "CUSTOM"}
    elif scope == "🏆 코스피 시가총액 상위 50개 (대형주)":
        if not krx.empty and 'Marcap' in krx.columns:
            kospi_df = krx[krx['Market'] == 'KOSPI'].sort_values(by='Marcap', ascending=False).head(50)
            return dict(zip(kospi_df['Name'], kospi_df['yf_code']))
        return {k: v for k, v in list(all_stocks_dict.items())[:30] if v != "CUSTOM"}
    elif scope == "🇺🇸 미국 주요 AI·기술주":
        return US_AI_TECH_STOCKS.copy()
    else:
        favs = st.session_state.get("fav_list") or []
        if favs:
            return {f["name"]: f["code"] for f in favs}
        return {name: all_stocks_dict[name] for name in favorites_list if name in all_stocks_dict and all_stocks_dict[name] != "CUSTOM"}

CUSTOM_LABEL = "✏️ 목록에 없으면 여기: 코드·티커 직접 입력"
US_STOCKS, US_LIST_SRC = get_us_stocks()
popular_stocks = {**get_all_stocks(), **US_STOCKS, CUSTOM_LABEL: "CUSTOM"}


def resolve_ticker(text):
    """직접 입력한 글자를 티커로 바꿈: 'tsla'→TSLA, '005930'→005930.KS, '삼성전자'·'nvidia'·'엔비디아'→목록에서 찾기"""
    t = (text or "").strip()
    if not t:
        return None, None
    up = t.upper().replace(" ", "")
    if re.fullmatch(r"\d{6}", up):                     # 한국 6자리 코드
        krx = get_krx_dataframe()
        if not krx.empty:
            hit = krx[krx["Code"] == up]
            if len(hit):
                return hit.iloc[0]["yf_code"], hit.iloc[0]["Name"]
        return up + ".KS", up
    if re.fullmatch(r"\d{6}\.(KS|KQ)", up):
        return up, up
    if t in popular_stocks and popular_stocks[t] != "CUSTOM":
        return popular_stocks[t], t
    for lab, code in popular_stocks.items():       # 티커 그대로 (예: tsla → 테슬라)
        if code == up or code == up.replace(".", "-"):
            return code, lab
    low = t.lower()
    for lab, code in popular_stocks.items():       # 이름 일부로 찾기 (한글·영문)
        if code != "CUSTOM" and (lab.lower().startswith(low) or f"· {low}" in lab.lower()):
            return code, lab
    if re.fullmatch(r"[A-Z][A-Z0-9.\-]{0,9}", up):    # 목록에 없는 미국 티커는 그대로 시도
        return up.replace(".", "-"), up
    return None, None

# ==========================================
# 4. 사이드바 (메뉴, 즐겨찾기, 종목 검색)
# ==========================================
MENU_LIST = [
    "☀️ 오늘의 작전",
    "📊 실시간 분석 모드", 
    "🎯 오늘의 스윙·VCP 포착 스캐너",
    "📰 종목 뉴스 검색실",
    "🗓️ 과거 시나리오 복기 및 비교", 
    "🧪 전략 검증실",
    "🔄 보유 vs 갈아타기",
    "🛡️ 리스크 관리실",
    "⚙️ 내 매매기준",
    "📚 주식 초보 보조지표 공부방"
]

if 'app_mode' not in st.session_state:
    st.session_state.app_mode = "☀️ 오늘의 작전"
# ── v2.14 즐겨찾기: 계좌 이름별 파일 저장 (app_data/accounts/<이름>/favorites.json) ──
def _fav_file(acct):
    return safety.account_dir(acct) / "favorites.json"


def load_favorites(acct):
    f = _fav_file(acct)
    if f.exists():
        try:
            data = json.loads(f.read_text(encoding="utf-8"))
            return [x for x in data if isinstance(x, dict) and x.get("code")]
        except Exception:
            pass
    return [{"name": "삼성전자", "code": "005930.KS"}, {"name": us_label("NVDA"), "code": "NVDA"},
            {"name": us_label("TSLA"), "code": "TSLA"}]


def save_favorites(acct, favs):
    try:
        d = safety.account_dir(acct)
        d.mkdir(parents=True, exist_ok=True)
        tmp = d / "favorites.tmp"
        tmp.write_text(json.dumps(favs, ensure_ascii=False, indent=1), encoding="utf-8")
        tmp.replace(d / "favorites.json")
        return True
    except Exception:
        return False


if st.session_state.get("fav_acct") != _acct:
    st.session_state.fav_list = load_favorites(_acct)
    st.session_state.fav_acct = _acct
# 예전 코드와 호환: 이름 목록
st.session_state.favorites = [f["name"] for f in st.session_state.fav_list]


def fav_codes():
    return [f["code"] for f in st.session_state.fav_list]


def toggle_favorite(name, code):
    favs = st.session_state.fav_list
    if code in fav_codes():
        favs = [f for f in favs if f["code"] != code]
    else:
        favs = favs + [{"name": name, "code": code}]
    st.session_state.fav_list = favs
    st.session_state.favorites = [f["name"] for f in favs]
    save_favorites(_acct, favs)


def fav_short(name):
    return name.split(" (")[0].split(" · ")[0]


@st.cache_data(ttl=300, show_spinner=False)
def fav_quote(code):
    """즐겨찾기 한 줄 시세: 현재가·등락%·추세 신호. 실패하면 None."""
    kr = code.endswith((".KS", ".KQ"))
    df = None
    tries = ["fdr", "yf"] if kr else ["yf", "fdr"]
    for how in tries:
        try:
            if how == "fdr":
                df = fdr.DataReader(code.split(".")[0] if kr else code, (datetime.now() - timedelta(days=150)).strftime("%Y-%m-%d"))
            else:
                df = yf.Ticker(code).history(period="6mo", interval="1d")
            if df is not None and len(df) >= 2 and "Close" in df:
                break
        except Exception:
            df = None
    if (df is None or len(df) < 2) and not kr:
        try:
            df, _ = us_daily(code, 150, skip=("FinanceDataReader",))
        except Exception:
            df = None
    if df is None or len(df) < 2:
        return None
    c = df["Close"].dropna().astype(float)
    if len(c) < 2:
        return None
    px, prev = float(c.iloc[-1]), float(c.iloc[-2])
    ma20 = float(c.tail(20).mean())
    ma50 = float(c.tail(50).mean()) if len(c) >= 50 else ma20
    if px > ma20 and ma20 >= ma50:
        sig, why = "🟢", "상승 추세 (20일선 위)"
    elif px < ma50 and ma20 < ma50:
        sig, why = "🔴", "하락 추세 (50일선 아래)"
    else:
        sig, why = "🟡", "애매 · 지켜보기"
    return {"px": px, "chg": (px / prev - 1) * 100 if prev else 0.0, "sig": sig, "why": why, "kr": kr}


def go_to_stock(name, code):
    if name in popular_stocks and popular_stocks[name] != "CUSTOM":
        st.session_state.current_search = name
    else:
        st.session_state.current_search = CUSTOM_LABEL
        st.session_state.custom_ticker_input = code
    st.session_state.chart_scenario = "기본"
    st.session_state.pop("current_analysis", None)
    st.session_state.app_mode = "📊 실시간 분석 모드"
if 'current_search' not in st.session_state:
    st.session_state.current_search = "삼성전자"
if 'chart_scenario' not in st.session_state:
    st.session_state.chart_scenario = "기본"

st.sidebar.header("📂 메뉴 선택")
menu_idx = MENU_LIST.index(st.session_state.app_mode) if st.session_state.app_mode in MENU_LIST else 0
selected_mode = st.sidebar.radio("원하시는 작업을 선택하세요", MENU_LIST, index=menu_idx)
if selected_mode != st.session_state.app_mode:
    st.session_state.app_mode = selected_mode
    st.rerun()
app_mode = st.session_state.app_mode
st.sidebar.markdown("---")

st.sidebar.caption("🔌 주문 연결: 모의 계좌 (토스증권 Open API는 이 파일의 class TossBroker 구현 후 연결)")

st.sidebar.header("🔍 종목 및 차트 설정")
current_index = list(popular_stocks.keys()).index(st.session_state.current_search) if st.session_state.current_search in popular_stocks else 0
selected_name = st.sidebar.selectbox("종목명 검색", list(popular_stocks.keys()), index=current_index,
                                     help="한글 이름·영문 이름·티커 모두로 찾을 수 있어요 (예: 엔비디아, nvidia, NVDA). 그래도 없으면 맨 아래 '✏️ 직접 입력'을 고르세요.")
st.sidebar.caption(f"🇺🇸 미국 종목 {len(US_STOCKS):,}개 · 출처: {US_LIST_SRC}")

if selected_name != st.session_state.current_search:
    st.session_state.current_search = selected_name
    st.session_state.chart_scenario = "기본"
    if "current_analysis" in st.session_state:
        del st.session_state.current_analysis
    st.rerun()

if popular_stocks[selected_name] == "CUSTOM":
    _raw = st.sidebar.text_input("종목 이름이나 코드를 그냥 쓰세요", key="custom_ticker_input",
                                 placeholder="예: 테슬라 · tsla · 005930 · nvidia",
                                 help="미국 주식은 티커(영문 약자, 예: TSLA), 한국 주식은 6자리 숫자(예: 005930)를 쓰면 가장 정확해요. 소문자로 써도 돼요.")
    _code, _name = resolve_ticker(_raw)
    if _raw and not _code:
        st.sidebar.warning("못 찾았어요. 미국은 티커(예: TSLA), 한국은 6자리 숫자(예: 005930)로 써 보세요.")
    elif _code:
        st.sidebar.caption(f"✅ **{_name}** → 코드 `{_code}` 로 볼게요")
    user_input_ticker = _code or ""
    display_name = _name or "알 수 없음"
else:
    user_input_ticker = popular_stocks[selected_name]
    display_name = selected_name

currency_symbol = "원" if user_input_ticker.endswith(('.KS', '.KQ')) else "$"

# ── ⭐ 지금 보는 종목 추가/해제 + 즐겨찾기 목록 ──
if user_input_ticker:
    _is_fav = user_input_ticker in fav_codes()
    st.sidebar.button(("★ 즐겨찾기에서 빼기" if _is_fav else "☆ 지금 종목을 즐겨찾기에 추가") + f" · {fav_short(display_name)}",
                      use_container_width=True, key="fav_toggle_btn",
                      on_click=toggle_favorite, args=(display_name, user_input_ticker))

st.sidebar.markdown(f"##### ⭐ 내 즐겨찾기 ({len(st.session_state.fav_list)})")
if not st.session_state.fav_list:
    st.sidebar.caption("아직 없어요. 종목을 고른 뒤 위의 ☆ 버튼을 누르면 여기 모여요.")
for _i, _f in enumerate(st.session_state.fav_list):
    _q = fav_quote(_f["code"])
    if _q:
        _pxs = f"{_q['px']:,.0f}원" if _q["kr"] else f"${_q['px']:,.2f}"
        _lab = f"{_q['sig']} {fav_short(_f['name'])}  {_pxs}  {'▲' if _q['chg'] >= 0 else '▼'}{abs(_q['chg']):.1f}%"
        _help = f"{_f['code']} · {_q['why']} · 누르면 바로 분석해요"
    else:
        _lab, _help = f"⚪ {fav_short(_f['name'])}  (시세 없음)", f"{_f['code']} · 시세를 못 받았어요 · 누르면 분석 화면으로 가요"
    _c1, _c2 = st.sidebar.columns([6, 1])
    _cur = _f["code"] == user_input_ticker
    _c1.button(_lab, key=f"fav_go_{_i}_{_f['code']}", help=_help, use_container_width=True,
               type="primary" if _cur else "secondary", on_click=go_to_stock, args=(_f["name"], _f["code"]))
    _c2.button("✕", key=f"fav_del_{_i}_{_f['code']}", help="즐겨찾기에서 빼기",
               on_click=toggle_favorite, args=(_f["name"], _f["code"]))
if st.session_state.fav_list:
    st.sidebar.caption("🟢 상승 추세 · 🟡 애매 · 🔴 하락 추세 (20·50일선 기준, 5분마다 갱신)")
st.sidebar.markdown("---")

chart_interval = st.sidebar.selectbox("봉 주기 선택 (실시간 반영)", ["1일봉", "1시간봉", "5분봉", "1분봉"])
interval_map = {
    "1일봉": ("6mo", "1d"), 
    "1시간봉": ("1mo", "1h"), 
    "5분봉": ("5d", "5m"), 
    "1분봉": ("1d", "1m")
}
period_str, interval_str = interval_map[chart_interval]

if st.sidebar.button("🔄 실시간 시세 즉시 업데이트", type="primary"):
    st.cache_data.clear()
    st.rerun()

# ==========================================
# 5. 안정화된 데이터 로드 엔진 & 펀더멘털 & 백테스트
# ==========================================
FDR_PERIOD_DAYS = {"1d": 200, "5d": 200, "1mo": 200, "6mo": 200, "1y": 400, "2y": 800}

def _fdr_code(symbol):
    if symbol in ("^KS11", "^KQ11"):
        return symbol[1:]
    if symbol.endswith((".KS", ".KQ")):
        return symbol.split(".")[0]
    return None

@st.cache_data(ttl=60, show_spinner=False)
def fetch_price_history(symbol, period, interval):
    """v2.4.1: 시세를 (df, 출처)로 반환. ① yfinance → ② 한국 종목·지수는 FinanceDataReader(네이버·KRX) 일봉.
    둘 다 실패하면 예외를 던짐 → 실패 결과는 캐시에 남지 않아 다음 새로고침 때 바로 다시 시도.
    장이 닫힌 주말·휴일에도 두 출처 모두 마지막 거래일까지의 데이터를 돌려줍니다."""
    errors = []
    try:
        tk = yf.Ticker(symbol)
        df = tk.history(period=period, interval=interval)
        if df is None or df.empty or len(df) < 10:
            df = tk.history(period="6mo" if period in ("1d", "5d", "1mo") else period, interval="1d")
        if df is not None and not df.empty:
            df = df.dropna(subset=['Close'])
        if df is not None and not df.empty:
            return df, "yfinance"
        errors.append("yfinance: 빈 데이터")
    except Exception as e:
        errors.append(f"yfinance: {type(e).__name__} {str(e)[:120]}")
    code = _fdr_code(symbol)
    if code:
        try:
            start = (datetime.now() - timedelta(days=FDR_PERIOD_DAYS.get(period, 400))).strftime("%Y-%m-%d")
            df = fdr.DataReader(code, start)
            df = df[[c for c in ["Open", "High", "Low", "Close", "Volume"] if c in df.columns]].dropna(subset=['Close'])
            if not df.empty:
                return df, "FinanceDataReader (일봉)"
            errors.append("FinanceDataReader: 빈 데이터")
        except Exception as e:
            errors.append(f"FinanceDataReader: {type(e).__name__} {str(e)[:120]}")
    elif not symbol.startswith("^") and "=" not in symbol:
        # v2.15: 미국 종목 예비 경로 (일봉)
        try:
            df, src = us_daily(symbol, FDR_PERIOD_DAYS.get(period, 400))
            return df, f"{src} (일봉)"
        except Exception as e:
            errors.append(str(e))
    raise RuntimeError(" / ".join(errors) or "알 수 없는 오류")

@st.cache_data(ttl=3600, show_spinner=False)
def fetch_financials(symbol):
    try:
        info = yf.Ticker(symbol).info
        return {
            "PER (주가수익비율)": round(info.get("trailingPE"), 2) if info.get("trailingPE") else "N/A",
            "PBR (주가순자산비율)": round(info.get("priceToBook"), 2) if info.get("priceToBook") else "N/A",
            "ROE (자기자본이익률)": f"{round(info.get('returnOnEquity', 0) * 100, 2)}%" if info.get("returnOnEquity") else "N/A"
        }
    except Exception:
        return {"PER": "조회 불가", "PBR": "조회 불가", "ROE": "조회 불가"}

@st.cache_data(ttl=300, show_spinner=False)
def cached_news(query):
    return fetch_realtime_news(query)

def load_stable_data(symbol, period, interval, name_for_news):
    """v2.4.1: 예전에는 시세·재무·뉴스 중 하나만 실패해도 전체가 None이 되고, 그 실패가 60초 캐시에 남았음.
    이제 시세만 필수이고, 실패 이유는 st.session_state['data_error']에 남겨 화면에 보여줌."""
    st.session_state["data_error"], st.session_state["data_source"] = "", ""
    if not symbol:
        st.session_state["data_error"] = "종목 코드가 비어 있음"
        return None, [], {}
    try:
        df, src = fetch_price_history(symbol, period, interval)
        st.session_state["data_source"] = src
    except Exception as e:
        st.session_state["data_error"] = str(e)
        return None, [], {}
    df = add_technical_indicators(df)
    return df, cached_news(name_for_news), fetch_financials(symbol)

@st.cache_data(ttl=60)
def load_risk_daily(symbol):
    """v2.4 안전장치용 일봉 1년 (ATR·피벗·손절 판단). 실패하면 None → 데이터 불완전으로 처리."""
    if not symbol:
        return None
    try:
        return safety.prepare_daily(fetch_price_history(symbol, "1y", "1d")[0])
    except Exception:
        return None

@st.cache_data(ttl=600)
def load_kospi_daily():
    try:
        return safety.prepare_daily(fetch_price_history("^KS11", "2y", "1d")[0])
    except Exception:
        return None

@st.cache_data(ttl=3600)
def get_historical_hit_rate(symbol):
    if not symbol: return None
    try:
        df_1y = fetch_price_history(symbol, "1y", "1d")[0].copy()
        if df_1y.empty or len(df_1y) < 40: return None
        
        close = df_1y['Close'].astype(float)
        df_1y['EMA_20'] = close.ewm(span=20, adjust=False).mean()
        ema12 = close.ewm(span=12, adjust=False).mean()
        ema26 = close.ewm(span=26, adjust=False).mean()
        df_1y['MACD_12_26_9'] = ema12 - ema26
        df_1y['MACDs_12_26_9'] = df_1y['MACD_12_26_9'].ewm(span=9, adjust=False).mean()

        df_1y = df_1y.dropna(subset=['Close', 'EMA_20', 'MACD_12_26_9', 'MACDs_12_26_9'])
        if len(df_1y) < 15: return None
        
        df_1y['future_5d_ret'] = (df_1y['Close'].shift(-5) - df_1y['Close']) / df_1y['Close'] * 100
        
        cur_ema_above = df_1y['Close'].iloc[-1] > df_1y['EMA_20'].iloc[-1]
        cur_macd_golden = df_1y['MACD_12_26_9'].iloc[-1] > df_1y['MACDs_12_26_9'].iloc[-1]
        
        past_df = df_1y.iloc[:-5]
        matched = past_df[
            ((past_df['Close'] > past_df['EMA_20']) == cur_ema_above) &
            ((past_df['MACD_12_26_9'] > past_df['MACDs_12_26_9']) == cur_macd_golden)
        ]
        
        total_cnt = len(matched)
        if total_cnt == 0: return None
        
        win_cnt = (matched['future_5d_ret'] > 0).sum()
        win_rate = (win_cnt / total_cnt) * 100
        avg_ret = matched['future_5d_ret'].mean()
        
        cond_desc = f"20일선 {'상회' if cur_ema_above else '하회'} + MACD {'골든크로스' if cur_macd_golden else '데드크로스'}"
        return {
            "cond_desc": cond_desc,
            "total": int(total_cnt),
            "wins": int(win_cnt),
            "win_rate": round(win_rate, 1),
            "avg_ret": round(avg_ret, 2)
        }
    except Exception:
        return None

def evaluate_trade_signal(df_in, target_rr=1.5):
    if df_in is None or df_in.empty:
        return None
    d = df_in.copy()
    if isinstance(d.columns, pd.MultiIndex):
        d.columns = d.columns.get_level_values(0)
    d = d.loc[:, ~d.columns.duplicated()]

    req_cols = ['Close', 'High', 'Low', 'Volume']
    if not all(c in d.columns for c in req_cols):
        return None
    d = d.dropna(subset=req_cols)
    if len(d) < 30:
        return None

    close = d['Close'].astype(float)
    high = d['High'].astype(float)
    low = d['Low'].astype(float)
    vol = d['Volume'].astype(float)

    ema20 = close.ewm(span=20, adjust=False).mean()
    ema12 = close.ewm(span=12, adjust=False).mean()
    ema26 = close.ewm(span=26, adjust=False).mean()
    macd = ema12 - ema26
    macds = macd.ewm(span=9, adjust=False).mean()

    delta = close.diff()
    gain = delta.clip(lower=0).rolling(window=14).mean()
    loss = (-delta.clip(upper=0)).rolling(window=14).mean()
    rs = gain / loss.replace(0, 1e-9)
    rsi = 100 - (100 / (1 + rs))

    prev_close = close.shift(1)
    tr = pd.concat([high - low, (high - prev_close).abs(), (low - prev_close).abs()], axis=1).max(axis=1)
    atr = tr.rolling(window=14).mean()

    bb_m = close.rolling(window=20).mean()
    bb_s = close.rolling(window=20).std()
    bb_upper = bb_m + (2 * bb_s)

    cp = float(close.iloc[-1])
    if pd.isna(cp) or cp <= 0:
        return None

    rsi_v = float(rsi.iloc[-1]) if pd.notna(rsi.iloc[-1]) else 50.0
    macd_v = float(macd.iloc[-1]) if pd.notna(macd.iloc[-1]) else 0.0
    macds_v = float(macds.iloc[-1]) if pd.notna(macds.iloc[-1]) else 0.0
    e20_v = float(ema20.iloc[-1]) if pd.notna(ema20.iloc[-1]) else cp

    avg_v20 = float(vol.iloc[-21:-1].mean()) if len(vol) >= 21 else float(vol.mean())
    vol_rat = round((float(vol.iloc[-1]) / avg_v20) * 100, 1) if avg_v20 > 0 else 100.0

    atr_v = float(atr.iloc[-1]) if pd.notna(atr.iloc[-1]) and float(atr.iloc[-1]) > 0 else cp * 0.03

    rec_20_low = float(low.tail(20).min())
    atr_st = cp - (atr_v * 1.5)
    sup_cands = [p for p in [rec_20_low, e20_v, atr_st] if 0 < p < cp * 0.985]
    sl = max(sup_cands) if sup_cands else atr_st
    sl = max(min(sl, cp * 0.985), cp * 0.90)

    rec_60_high = float(high.tail(60).max())
    bb_u = float(bb_upper.iloc[-1]) if pd.notna(bb_upper.iloc[-1]) else cp * 1.06
    atr_tg = cp + (atr_v * 3.0)
    res_cands = [p for p in [rec_60_high, bb_u, atr_tg] if p > cp * 1.01]
    tp = min(res_cands) if res_cands else atr_tg

    r_pct = max(0.1, round(((cp - sl) / cp) * 100, 2))
    rw_pct = max(0.1, round(((tp - cp) / cp) * 100, 2))
    rr = round(rw_pct / r_pct, 2)

    q_score = 50
    if cp > e20_v: q_score += 12
    else: q_score -= 15
    if macd_v > macds_v: q_score += 12
    else: q_score -= 15
    if 50 <= rsi_v <= 68: q_score += 10
    elif rsi_v < 30: q_score += 8
    elif rsi_v > 70: q_score -= 12
    else: q_score -= 5
    if vol_rat >= 150: q_score += 10
    elif vol_rat < 60: q_score -= 5
    q_score = max(5, min(95, q_score))

    vcp_res = calculate_vcp_score(d)

    if rr >= target_rr and (q_score >= 55 or vcp_res["total"] >= 60):
        sig = "🟢 초록불"
    elif rr >= target_rr * 0.75 and (q_score >= 45 or vcp_res["total"] >= 50):
        sig = "🟡 노란불"
    else:
        sig = "🔴 빨간불"

    return {
        "price": cp, "take_profit": tp, "stop_loss": sl,
        "reward_pct": rw_pct, "risk_pct": r_pct, "rr": rr,
        "quant_score": q_score, "vcp_score": vcp_res["total"],
        "vol_ratio": vol_rat, "rsi": round(rsi_v, 1),
        "signal": sig
    }

macro_data = load_macro_dashboard()
df, news_list, financial_data = load_stable_data(user_input_ticker, period_str, interval_str, display_name.split()[0])
vcp_data = calculate_vcp_score(df)
krx_flow = fetch_krx_investor_flow(user_input_ticker)
dart_info = fetch_dart_disclosures(user_input_ticker)

if df is None or df.empty:
    st.warning(f"⚠️ '{display_name}' 시세를 불러오지 못했습니다. (장이 닫힌 주말에도 보통은 마지막 거래일 데이터가 나옵니다)")
    _derr = st.session_state.get('data_error') or '알 수 없음'
    with st.expander("🔎 왜 실패했는지 보기 (출처별 원인)", expanded=True):
        for _part in _derr.split(" / "):
            st.markdown(f"- `{_part.strip()[:160]}`")
    _hint = yf_fix_hint(_derr)
    if _hint:
        st.info("💡 " + _hint)
    if all(k in _derr for k in ("yfinance", "네이버", "stooq")):
        st.caption("미국 시세 출처 4곳이 모두 실패했어요. 인터넷 연결(회사·학교 보안망, VPN)을 확인하거나 잠시 뒤 '🔄 실시간 시세 즉시 업데이트'를 눌러 보세요.")
    st.caption("해결: ① 사이드바 '🔄 실시간 시세 즉시 업데이트' 다시 누르기 ② 터미널에서 pip install -U yfinance finance-datareader ③ 종목 코드 확인 (예: 005930.KS, TSLA)")
    st.stop()

_last_bar_day = pd.Timestamp(df.index[-1]).date()
if _last_bar_day < datetime.now().date():
    st.info(f"📅 장이 닫혀 있어 마지막 거래일 **{_last_bar_day}** 데이터로 보여드립니다. (출처: {st.session_state.get('data_source', '-')})")
elif st.session_state.get("data_source", "") not in ("", "yfinance"):
    st.info(f"ℹ️ yfinance 응답이 없어 **{st.session_state['data_source']}** 데이터로 대신 표시합니다."
            + (" (분봉·시간봉은 일봉으로 보여요)" if interval_str != "1d" else ""))

latest = df.iloc[-1]
current_price = round(float(latest['Close']), 2)
fmt_price = lambda p: f"{int(round(p)):,}원" if currency_symbol == "원" else f"${p:,.2f}"

auto_exit_msg = None
port_ref = st.session_state.portfolio

# ── v2.4 안전장치: 시장 국면 → 보유 한국 종목 전체 청산 판단 → 서킷브레이커 ──
risk_now = datetime.now()
risk_state = safety.load_state(_acct)
risk_state.purge_expired_locks(risk_now)
kospi_daily = load_kospi_daily()
risk_regime = safety.combined_regime(kospi_daily, macro_data.get("state"), risk_now)
risk_daily = {}
for _n, _h in port_ref["holdings"].items():
    if _h.get("qty", 0) > 0 and safety.is_kr(_h.get("ticker")):
        risk_daily[_h["ticker"]] = load_risk_daily(_h["ticker"])
if safety.is_kr(user_input_ticker):
    risk_daily[user_input_ticker] = load_risk_daily(user_input_ticker)
    if display_name in port_ref["holdings"] and port_ref["holdings"][display_name].get("qty", 0) > 0:
        port_ref["holdings"][display_name].setdefault("ticker", user_input_ticker)
_current_px = {display_name: current_price} if safety.is_kr(user_input_ticker) else {}
risk_exit_msgs = safety.run_exits(port=port_ref, state=risk_state, daily=risk_daily, current=_current_px,
                                  regime=risk_regime, now=risk_now, fmt=fmt_price)
risk_prices = safety.mark_prices(port_ref, risk_daily, _current_px)
risk_breaker = safety.breaker_status(risk_state, port_ref, risk_prices, risk_daily, risk_regime, risk_now)
risk_state.save()
notify_breaker_once(port_ref, risk_breaker, risk_now)
try:
    maybe_send_close_summary(port_ref, risk_state, risk_prices, fmt_price)
    if port_ref.get("_notify"):
        safety.save_portfolio(port_ref)
except Exception:
    pass
if st.session_state.pop("discord_send_summary", False):
    _ok = maybe_send_close_summary(port_ref, risk_state, risk_prices, fmt_price, force=True)
    st.session_state.discord_msg = ("✅ 오늘 요약을 디스코드로 보냈어요" if _ok and _ok[0] else f"⚠️ 요약 전송 실패: {(_ok or (0, '알 수 없음'))[1]}")
    st.toast(st.session_state.discord_msg)
risk_open_risk = safety.open_risk_of(port_ref)
risk_equity = safety.equity_of(port_ref, risk_prices)

if display_name in port_ref["holdings"] and not safety.is_kr(port_ref["holdings"][display_name].get("ticker", user_input_ticker)):
    h_info = port_ref["holdings"][display_name]
    if h_info.get("qty", 0) > 0:
        tp_set = h_info.get("tp", 0)
        sl_set = h_info.get("sl", 0)
        if tp_set > 0 and current_price >= tp_set:
            proceeds = h_info["qty"] * current_price
            pnl = (current_price - h_info["avg_price"]) * h_info["qty"]
            port_ref["cash"] += proceeds
            port_ref["history"].append({
                "시간": datetime.now().strftime("%m/%d %H:%M"),
                "종목": display_name,
                "구분": "🟢 자동 익절 체결",
                "수량": h_info["qty"],
                "체결가": fmt_price(current_price),
                "손익": f"{pnl:+,.0f} {currency_symbol}"
            })
            notify_sell(display_name, user_input_ticker, h_info["qty"], current_price, pnl,
                        (current_price / h_info["avg_price"] - 1) * 100 if h_info["avg_price"] else 0.0, "익절 (예약 목표가 도달)", fmt_price, closed=True)
            port_ref["holdings"][display_name] = {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"}
            auto_exit_msg = ("success", f"🎉 **[자동 익절 체결]** {display_name} 주가가 예약 목표가({fmt_price(tp_set)})에 도달해 전량 자동 매도되었습니다! (손익: {pnl:+,.0f} {currency_symbol})")
        elif sl_set > 0 and current_price <= sl_set:
            proceeds = h_info["qty"] * current_price
            pnl = (current_price - h_info["avg_price"]) * h_info["qty"]
            port_ref["cash"] += proceeds
            port_ref["history"].append({
                "시간": datetime.now().strftime("%m/%d %H:%M"),
                "종목": display_name,
                "구분": "🔴 자동 손절 체결",
                "수량": h_info["qty"],
                "체결가": fmt_price(current_price),
                "손익": f"{pnl:+,.0f} {currency_symbol}"
            })
            notify_sell(display_name, user_input_ticker, h_info["qty"], current_price, pnl,
                        (current_price / h_info["avg_price"] - 1) * 100 if h_info["avg_price"] else 0.0, "손절 (예약 손절선 이탈)", fmt_price, closed=True)
            port_ref["holdings"][display_name] = {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"}
            auto_exit_msg = ("error", f"✂️ **[자동 손절 체결]** {display_name} 주가가 예약 손절선({fmt_price(sl_set)})을 이탈해 계좌 보호를 위해 전량 자동 매도되었습니다! (손익: {pnl:+,.0f} {currency_symbol})")

# ==========================================
# 5-1. 차트 기반 진입/손절/목표가 및 퀀트/VCP 점수 산출
# ==========================================
rsi_val = float(latest.get('RSI_14', 50)) if pd.notna(latest.get('RSI_14')) else 50.0
macd_val = float(latest.get('MACD_12_26_9', 0)) if pd.notna(latest.get('MACD_12_26_9')) else 0.0
macd_sig = float(latest.get('MACDs_12_26_9', 0)) if pd.notna(latest.get('MACDs_12_26_9')) else 0.0
ema_20 = float(latest.get('EMA_20', current_price)) if pd.notna(latest.get('EMA_20')) else current_price

ret_5d = round(((current_price - float(df['Close'].iloc[-6])) / float(df['Close'].iloc[-6])) * 100, 2) if len(df) >= 6 else 0.0
avg_vol_20 = float(df['Volume'].iloc[-21:-1].mean()) if len(df) >= 21 else float(df['Volume'].mean())
vol_ratio_now = round((float(latest.get('Volume', 0)) / avg_vol_20) * 100, 1) if avg_vol_20 > 0 else 100.0

atr_val = float(latest.get('ATRr_14', current_price * 0.03))
if pd.isna(atr_val) or atr_val <= 0:
    atr_val = current_price * 0.03

recent_20_low = float(df['Low'].tail(20).min())
atr_stop = current_price - (atr_val * 1.5)
support_candidates = [p for p in [recent_20_low, ema_20, atr_stop] if 0 < p < current_price * 0.985]
stop_loss = max(support_candidates) if support_candidates else atr_stop
stop_loss = max(min(stop_loss, current_price * 0.985), current_price * 0.90)

recent_3_low = float(df['Low'].tail(3).min())
tight_stop = max(recent_3_low, current_price - (atr_val * 0.8))
tight_stop = min(tight_stop, current_price * 0.99)
if tight_stop <= stop_loss:
    tight_stop = current_price - ((current_price - stop_loss) * 0.55)

recent_60_high = float(df['High'].tail(60).max())
bb_up_val = float(latest.get('BB_Upper', current_price * 1.06)) if pd.notna(latest.get('BB_Upper')) else current_price * 1.06
atr_target = current_price + (atr_val * 3.0)
resist_candidates = [p for p in [recent_60_high, bb_up_val, atr_target] if p > current_price * 1.01]
take_profit = min(resist_candidates) if resist_candidates else atr_target

risk_pct = max(0.1, round(((current_price - stop_loss) / current_price) * 100, 2))
reward_pct = max(0.1, round(((take_profit - current_price) / current_price) * 100, 2))
tight_risk_pct = max(0.1, round(((current_price - tight_stop) / current_price) * 100, 2))
actual_rr = round(reward_pct / risk_pct, 2)

sim_gain_man = round(100 * (reward_pct / 100), 1)
sim_loss_man = round(100 * (risk_pct / 100), 1)

quant_score = 50
score_receipt = ["기본 중립: 50점"]

if current_price > ema_20:
    quant_score += 12
    score_receipt.append("20일선 상회(단기 상승 추세): +12점")
else:
    quant_score -= 15
    score_receipt.append("20일선 하회(단기 약세): -15점")

if macd_val > macd_sig:
    quant_score += 12
    score_receipt.append("MACD 골든크로스(모멘텀 우세): +12점")
else:
    quant_score -= 15
    score_receipt.append("MACD 데드크로스(하락 압력): -15점")

if 50 <= rsi_val <= 68:
    quant_score += 10
    score_receipt.append(f"RSI 강세 적정 구간({rsi_val:.1f}): +10점")
elif rsi_val < 30:
    quant_score += 8
    score_receipt.append(f"RSI 과매도 반등 구간({rsi_val:.1f}): +8점")
elif rsi_val > 70:
    quant_score -= 12
    score_receipt.append(f"RSI 과열 주의({rsi_val:.1f}): -12점")
else:
    quant_score -= 5
    score_receipt.append(f"RSI 약세 구간({rsi_val:.1f}): -5점")

if vol_ratio_now >= 150:
    quant_score += 10
    score_receipt.append(f"거래량 급증({vol_ratio_now:.0f}%): +10점")
elif vol_ratio_now < 60:
    quant_score -= 5
    score_receipt.append(f"거래량 부진({vol_ratio_now:.0f}%): -5점")

quant_score = max(5, min(95, quant_score))
hist_stats = get_historical_hit_rate(user_input_ticker)

market_rules_note = (
    "한국장 거래 규칙 적용: 상·하한가 ±30%, 정적/동적 VI(변동성 완화장치) 발동 주의, "
    "매도 시 증권거래세 및 수수료(약 0.20~0.23%) 왕복 비용 차감 필수"
    if user_input_ticker.endswith(('.KS', '.KQ'))
    else "미국장 거래 규칙 적용: 가격 제한폭 없음, 프리/애프터마켓 변동성 및 환전 수수료 고려"
)

market_data = {
    "종목명": display_name, 
    "현재가(기준진입가)": fmt_price(current_price),
    "최근_5봉_등락률": f"{ret_5d:+.2f}%",
    "평균대비_거래량비율": f"{vol_ratio_now}%",
    "RSI": round(rsi_val, 2),
    "MACD_상태": "골든크로스" if macd_val > macd_sig else "데드크로스",
    "20일선_위치": f"{'상회' if current_price > ema_20 else '하회'} ({fmt_price(ema_20)})",
    "차트기반_1차목표가": f"{fmt_price(take_profit)} (+{reward_pct}%)",
    "차트기반_기본손절선": f"{fmt_price(stop_loss)} (-{risk_pct}%)",
    "공격형_칼손절선": f"{fmt_price(tight_stop)} (-{tight_risk_pct}%)",
    "수익대비_손실배수": f"수익이 손실의 {actual_rr}배",
    "코드산출_추세점수": f"{quant_score}점 / 100점",
    "VCP_변동성수축점수": f"{vcp_data['total']}점 / 100점 (기준 60점 이상 합격) — {vcp_data['detail']}",
    "한국장_외국인기관_수급": krx_flow["summary"],
    "DART_최근7일_공시": f"{dart_info['summary']} | 목록: {', '.join(dart_info['items']) if dart_info['items'] else '없음'}",
    "시장_거래규칙_및_세금": market_rules_note,
    "과거1년_유사패턴_실제승률": f"{hist_stats['win_rate']}% (평균 {hist_stats['avg_ret']:+.2f}%, {hist_stats['total']}회 발생)" if hist_stats else "데이터 부족",
    "매크로_시장스위치": f"{macro_data['badge']} - {macro_data['desc']}",
    "시장_위험점수(분배일)": str(risk_regime),
    "계좌_서킷브레이커": str(risk_breaker),
    "매크로_지표": macro_data["metrics"],
    "최신뉴스": news_list,
    "재무제표(펀더멘털)": financial_data
}

# ==========================================
# 5-9. v2.6 전략 검증실: 백테스트(과거 시뮬레이션) 엔진
#   과거 일봉에 "이 규칙대로 샀다 팔았다"를 그대로 적용해 수익률·승률·MDD를 계산합니다.
#   신호는 그날 종가로 판단 → 다음 날 시가에 매수 (미래 데이터 안 씀)
#   비용: 수수료 편도 0.015% · 매도세 0.20%(한국) · 체결 미끄러짐 0.1%
# ==========================================
BT_STEP_LABELS = {
    "market": "① 시장 필터: 지수 50일선 위 · 시장 위험 RED면 매수 금지",
    "stock": "② 종목 조건: 상승 추세 · 52주 고점 근처 · VCP 점수",
    "timing": "③ 매수 타이밍: 피벗(20일 고가) 돌파 + 거래량 배수",
    "reject": "④ 거부 조건: 악재 공시 · 수급 이탈",
    "stop": "⑤-1 손절: 2×ATR (3~8% 사이)",
    "half": "⑤-2 절반 익절: 2R 도달 시 절반 매도 + 손절선 본전으로",
    "trail": "⑤-3 트레일링 스탑: 최고 종가 - 2.5×ATR",
    "three": "⑤-4 3일 룰: 3거래일 안에 +0.5R 못 가면 정리",
}
BT_PRESETS = {
    "⚡ 단타 (돌파 스윙)": {"market": True, "stock": True, "timing": True, "stop": True, "half": True, "trail": True, "three": True},
    "🌳 장기 (추세 보유)": {"market": True, "stock": True, "timing": True, "stop": True, "half": False, "trail": False, "three": False},
}


def _bt_clean(df):
    df = df.copy()
    if isinstance(df.columns, pd.MultiIndex):
        df.columns = df.columns.get_level_values(0)
    keep = [c for c in ["Open", "High", "Low", "Close", "Volume"] if c in df.columns]
    df = df[keep].dropna(subset=["Close"])
    if "Volume" not in df.columns:
        df["Volume"] = 0
    idx = pd.to_datetime(df.index)
    if getattr(idx, "tz", None) is not None:
        idx = idx.tz_localize(None)
    df.index = idx.normalize()
    return df[~df.index.duplicated(keep="last")].sort_index()


@st.cache_data(ttl=3600, show_spinner=False)
def bt_load_daily(symbol, years):
    """백테스트용 긴 일봉. ① yfinance → ② FinanceDataReader. 지표 계산용으로 1년 이상 더 받아 옴."""
    start = (datetime.now() - timedelta(days=int(365 * years) + 450)).strftime("%Y-%m-%d")
    errors = []
    try:
        df = _bt_clean(yf.Ticker(symbol).history(start=start, interval="1d"))
        if len(df) > 120:
            return df, "yfinance"
        errors.append(f"yfinance: {len(df)}일뿐")
    except Exception as e:
        errors.append(f"yfinance: {type(e).__name__}")
    fdr_alias = {"^KS11": "KS11", "^KQ11": "KQ11", "^IXIC": "IXIC", "^GSPC": "US500"}
    for code in [fdr_alias.get(symbol), _fdr_code(symbol), symbol]:
        if not code:
            continue
        try:
            df = _bt_clean(fdr.DataReader(code, start))
            if len(df) > 120:
                return df, "FinanceDataReader"
            if len(df) > 0:
                errors.append(f"{len(df)}거래일뿐 (상장한 지 얼마 안 된 종목일 수 있어요, 120일 필요)")
        except Exception as e:
            errors.append(f"FDR({code}): {type(e).__name__}")
    if not _fdr_code(symbol) and not symbol.startswith("^"):
        try:
            df, src = us_daily(symbol, int(365 * years) + 450, skip=("FinanceDataReader",))
            df = _bt_clean(df)
            if len(df) > 120:
                return df, src
            errors.append(f"{src}: {len(df)}거래일뿐")
        except Exception as e:
            errors.append(str(e))
    raise RuntimeError(" / ".join(errors) or "데이터 없음")


@st.cache_data(ttl=3600, show_spinner=False)
def bt_prepare(df, start_date):
    """지표 + 매일 기준 VCP 점수(그날까지의 데이터만 사용)."""
    d = add_indicators(df)
    d["MA200"] = d["Close"].rolling(200).mean()
    d["HIGH252"] = d["High"].rolling(252, min_periods=120).max()
    vcp = [float("nan")] * len(d)
    first = max(35, int(d.index.searchsorted(pd.Timestamp(start_date))) - 1)
    for i in range(first, len(d)):
        vcp[i] = calculate_vcp_score(d.iloc[max(0, i - 59):i + 1])["total"]
    d["VCP"] = vcp
    return d


@st.cache_data(ttl=3600, show_spinner=False)
def bt_market_flags(idx_df, start_date):
    """날짜별 (매수 허용 여부, 설명). 지수 50일선 위 + 위험 점수 RED 아님."""
    out = {}
    if idx_df is None or len(idx_df) < 60:
        return out
    ma50 = idx_df["Close"].rolling(50).mean()
    for d in idx_df.index[idx_df.index >= pd.Timestamp(start_date) - pd.Timedelta(days=7)]:
        sub = idx_df.loc[:d]
        above = bool(sub["Close"].iloc[-1] > ma50.loc[d]) if pd.notna(ma50.loc[d]) else False
        zone = market_regime(sub).zone
        out[d] = (above and zone != "RED", f"지수 {'50일선 위' if above else '50일선 아래'} · 위험 {zone}")
    return out


def run_backtest(d, mkt, start_date, cfg, is_kr):
    fee, tax, slip = C.FEE, (C.SELL_TAX if is_kr else 0.0), C.SLIPPAGE
    if cfg.get("no_cost"):
        fee, tax, slip = 0.0, 0.0, 0.0
    stop_mult, stop_max = cfg.get("stop_mult", 2.0), cfg.get("stop_max", C.MAX_STOP_PCT)
    max_chase = cfg.get("max_chase")
    pend_pivot = None
    long_mode = cfg["strategy"].startswith("🌳")
    cash = float(cfg["cash"])
    pos, pending, trades, curve, buys, sells = None, False, [], [], [], []
    rows = d[d.index >= pd.Timestamp(start_date)]
    if len(rows) < 5:
        return None
    pos_i = d.index.get_indexer(rows.index)

    def _sell(qty, px, date, why):
        nonlocal cash
        got = qty * px * (1 - slip) * (1 - fee - tax)
        cash += got
        pos["qty"] -= qty
        pos["proceeds"] += got
        sells.append((date, px, why))
        if pos["qty"] <= 0:
            pnl = pos["proceeds"] - pos["cost"]
            trades.append({
                "매수일": pos["date"].date(), "매도일": date.date(), "보유일": pos["days"],
                "매수가": round(pos["entry"], 2), "최종 매도가": round(px, 2), "수량": pos["q0"],
                "손익": round(pnl), "수익률(%)": round(pnl / pos["cost"] * 100, 2),
                "청산 이유": why + (" (절반 익절 후)" if pos["half"] else ""),
            })
            return True
        return False

    for k, i in enumerate(pos_i):
        row, date = d.iloc[i], d.index[i]
        atr = float(d["ATR"].iloc[i - 1]) if i > 0 and pd.notna(d["ATR"].iloc[i - 1]) else float(row["Close"]) * 0.03

        # 1) 어제 신호 → 오늘 시가 매수
        if pending and pos is None and max_chase and not long_mode and pend_pivot \
                and float(row["Open"]) > pend_pivot * (1 + max_chase):
            pending = False          # 시가가 돌파 기준가보다 너무 높게 뜨면 추격하지 않음
        if pending and pos is None:
            entry = float(row["Open"]) * (1 + slip)
            stop_pct = min(max(stop_mult * atr / entry, C.MIN_STOP_PCT), stop_max)
            r = entry * stop_pct
            qty = int((cash * cfg["weight"]) // (entry * (1 + fee)))
            if qty > 0:
                cost = qty * entry * (1 + fee)
                cash -= cost
                pos = {"entry": entry, "qty": qty, "q0": qty, "stop": entry - r, "r": r, "t1": entry + 2 * r,
                       "half": False, "hi": entry, "days": 0, "date": date, "cost": cost, "proceeds": 0.0}
                buys.append((date, entry))
        pending = False

        # 2) 보유 중이면 청산 규칙 확인
        if pos is not None:
            pos["days"] += 1
            closed = False
            if cfg["stop"] and float(row["Low"]) <= pos["stop"]:
                closed = _sell(pos["qty"], min(float(row["Open"]), pos["stop"]), date,
                               "본전 손절" if pos["half"] and pos["stop"] >= pos["entry"] else "손절")
            if not closed and cfg["half"] and not pos["half"] and float(row["High"]) >= pos["t1"]:
                q = pos["qty"] // 2
                pos["half"] = True
                pos["stop"] = max(pos["stop"], pos["entry"])
                if q > 0:
                    _sell(q, max(float(row["Open"]), pos["t1"]), date, "2R 절반 익절")
            if not closed:
                pos["hi"] = max(pos["hi"], float(row["Close"]))
                trail_on = pos["half"] or (not cfg["half"] and pos["hi"] >= pos["entry"] + pos["r"])
                if cfg["trail"] and trail_on and float(row["Close"]) < pos["hi"] - C.TRAIL_ATR_MULT * atr:
                    closed = _sell(pos["qty"], float(row["Close"]), date, "트레일링 스탑")
                elif cfg["three"] and not pos["half"] and pos["days"] >= C.TIMEOUT_DAYS \
                        and pos["hi"] < pos["entry"] + C.TIMEOUT_MIN_R * pos["r"]:
                    closed = _sell(pos["qty"], float(row["Close"]), date, "3일 룰 (미반응)")
                elif long_mode and pd.notna(row["MA50"]) and float(row["Close"]) < float(row["MA50"]):
                    closed = _sell(pos["qty"], float(row["Close"]), date, "50일선 이탈 (추세 종료)")
            if closed:
                pos = None
            elif k == len(pos_i) - 1:
                _sell(pos["qty"], float(row["Close"]), date, "기간 종료 (평가)")
                pos = None

        # 3) 오늘 종가로 신호 판단 → 내일 시가 매수
        if pos is None and k < len(pos_i) - 1:
            ok = True
            if cfg["market"]:
                ok = ok and mkt.get(date, (True, ""))[0]
            if cfg["stock"]:
                ma50, ma200 = row["MA50"], row["MA200"]
                trend = pd.notna(ma50) and row["Close"] > ma50 and (
                    (pd.notna(ma200) and ma50 > ma200) or (pd.isna(ma200) and i >= 5 and ma50 > d["MA50"].iloc[i - 5]))
                near_high = pd.notna(row["HIGH252"]) and row["Close"] >= 0.75 * row["HIGH252"]
                vcp_ok = pd.notna(row["VCP"]) and row["VCP"] >= cfg["vcp_min"]
                ok = ok and bool(trend and near_high and vcp_ok)
            if cfg["timing"]:
                if long_mode:
                    prev = d.iloc[i - 1] if i > 0 else row
                    ok = ok and pd.notna(row["MA20"]) and row["Close"] > row["MA20"] and prev["Close"] <= prev["MA20"]
                else:
                    ok = ok and pd.notna(row["PIVOT"]) and row["Close"] > row["PIVOT"] \
                         and pd.notna(row["VOL_RATIO"]) and row["VOL_RATIO"] >= cfg["vol_mult"]
            pending = bool(ok)
            pend_pivot = float(row["PIVOT"]) if pd.notna(row.get("PIVOT")) else None

        curve.append((date, cash + (pos["qty"] * float(row["Close"]) if pos else 0.0)))

    eq = pd.Series([v for _, v in curve], index=[t for t, _ in curve])
    first_open = float(rows["Open"].iloc[0])
    hold = float(cfg["cash"]) * rows["Close"] / first_open
    tdf = pd.DataFrame(trades)
    n = len(tdf)
    wins = int((tdf["손익"] > 0).sum()) if n else 0
    in_market = sum(t["보유일"] for t in trades)
    return {
        "equity": eq, "hold": hold, "trades": tdf, "buys": buys, "sells": sells,
        "total_ret": (eq.iloc[-1] / float(cfg["cash"]) - 1) * 100,
        "hold_ret": (hold.iloc[-1] / float(cfg["cash"]) - 1) * 100,
        "mdd": float((eq / eq.cummax() - 1).min() * 100),
        "hold_mdd": float((hold / hold.cummax() - 1).min() * 100),
        "n": n, "win_rate": (wins / n * 100) if n else 0.0,
        "avg_win": float(tdf.loc[tdf["손익"] > 0, "수익률(%)"].mean()) if wins else 0.0,
        "avg_loss": float(tdf.loc[tdf["손익"] <= 0, "수익률(%)"].mean()) if n - wins else 0.0,
        "exposure": (in_market / len(eq) * 100) if len(eq) else 0.0,
    }

def _won(x):
    """원 단위를 '1,336만 원'처럼 읽기 쉽게."""
    x = float(x)
    if abs(x) >= 1e8:
        return f"{x / 1e8:,.2f}억 원"
    return f"{x / 1e4:,.0f}만 원"


def bt_story(res, cfg, years):
    """결과를 쉬운 말로: (결론 문장, 배운 점 목록, 조심할 점 목록)."""
    start = float(cfg["cash"])
    end, hold_end = float(res["equity"].iloc[-1]), float(res["hold"].iloc[-1])
    diff = res["total_ret"] - res["hold_ret"]
    head = (f"이 규칙대로 {years}년 동안 사고팔았다면 <b>{_won(start)} → {_won(end)}</b> "
            f"({res['total_ret']:+.1f}%)이 됐어요. 그냥 사서 들고만 있었다면 <b>{_won(hold_end)}</b> ({res['hold_ret']:+.1f}%)예요. ")
    if res["n"] == 0:
        tail = "조건을 모두 만족한 날이 없어서 한 번도 사지 않았어요. 규칙이 너무 깐깐해요."
    elif diff >= 0 and res["mdd"] > res["hold_mdd"]:
        tail = "그냥 보유보다 결과가 좋았고, 크게 빠지는 구간도 더 잘 피했어요."
    elif diff >= 0:
        tail = "그냥 보유보다 결과가 좋았지만, 중간에 더 크게 빠진 적도 있어요."
    elif res["mdd"] > res["hold_mdd"] + 10:
        tail = (f"손실은 훨씬 작았지만(최악 {res['mdd']:.1f}% vs 보유 {res['hold_mdd']:.1f}%), "
                f"기간의 {res['exposure']:.0f}%만 투자해서 큰 상승을 많이 놓쳤어요.")
    else:
        tail = "그냥 보유보다 결과가 나빴고 손실 방어 효과도 크지 않았어요. 규칙을 다시 손봐야 해요."
    learn, warn = [], []
    if res["n"]:
        if res["mdd"] > res["hold_mdd"] + 10:
            learn.append(f"🛡️ <b>손실 방어</b>: 그냥 보유는 한때 {res['hold_mdd']:.0f}%까지 빠졌지만, 이 규칙은 최악일 때도 {res['mdd']:.0f}%였어요. 손절·시장 필터가 제 역할을 했어요.")
        if diff < -20:
            warn.append(f"📉 <b>상승장 놓침</b>: 그냥 보유보다 결과가 {abs(diff):.0f}%p 나빴어요. 강하게 오르는 장에서는 조건이 깐깐할수록 기회를 놓쳐요. 고급 설정에서 조건을 하나씩 꺼 비교해 보세요.")
        elif diff > 5:
            learn.append(f"📈 <b>보유보다 나음</b>: 그냥 들고 있는 것보다 결과가 {diff:.0f}%p 좋았어요.")
        if res["win_rate"] == 0:
            warn.append("🚫 <b>이긴 거래가 한 번도 없어요</b>: 이 종목·기간에는 이 규칙이 맞지 않았어요. 다른 스타일로 바꿔 보세요.")
        elif res["avg_win"] > abs(res["avg_loss"]) * 1.5:
            learn.append(f"⚖️ <b>작게 잃고 크게 벌기</b>: 이길 때 평균 {res['avg_win']:+.1f}%, 질 때 {res['avg_loss']:+.1f}%. 승률이 {res['win_rate']:.0f}%여도 돈이 남는 구조예요.")
        elif res["avg_win"] < abs(res["avg_loss"]):
            warn.append(f"⚖️ <b>크게 잃고 작게 벌기</b>: 질 때 평균 {res['avg_loss']:+.1f}%가 이길 때 {res['avg_win']:+.1f}%보다 커요. 손절을 더 빨리, 익절은 더 길게 가져가야 해요.")
        reasons = res["trades"]["청산 이유"].str.replace(r" \(.*\)$", "", regex=True).value_counts()
        top, cnt = reasons.index[0], int(reasons.iloc[0])
        if top.startswith("손절") and cnt >= max(2, res["n"] // 2):
            warn.append(f"✂️ <b>손절이 많아요</b>: {res['n']}번 중 {cnt}번이 손절로 끝났어요. 사는 타이밍(③)이 너무 이르거나, 시장이 나쁠 때 산 경우가 많을 수 있어요.")
        elif top.startswith("3일 룰") and cnt >= max(2, res["n"] // 2):
            warn.append(f"⏳ <b>사고 나서 안 오른 경우가 많아요</b>: {cnt}번이 3일 룰로 정리됐어요. 돌파 후 힘이 약한 종목일 수 있어요.")
        if res["exposure"] < 30:
            learn.append(f"💤 <b>대부분 쉬었어요</b>: 기간의 {100 - res['exposure']:.0f}%는 현금으로 기다렸어요. 기다리는 것도 전략이지만, 그만큼 상승장을 놓칠 수 있어요.")
    if res["n"] < 10:
        warn.append(f"🎲 <b>거래가 {res['n']}번뿐</b>이라 우연일 수 있어요. 다른 종목·기간에서도 비슷하게 나오는지 꼭 확인하세요.")
    warn.append("🔮 과거에 통했다고 앞으로도 통한다는 보장은 없어요. 실전 모의투자 탭에서 몇 주 더 확인한 뒤 실제 돈을 넣으세요.")
    if not learn:
        learn.append("🔍 이번 결과에서 뚜렷한 장점은 안 보여요. 스타일이나 기간을 바꿔 다시 돌려 보세요.")
    return head + tail, learn, warn


def bt_similar_outlook(d, horizon=20):
    """지금과 비슷한 차트 상태였던 과거 날들 → 그 뒤 horizon거래일 동안의 움직임(확률 범위).
    비슷함 = 50일선 위/아래 같음 · 50일선>200일선 여부 같음 · RSI ±8 · 최근 20일 수익률 ±5%p"""
    if d is None or len(d) < 120:
        return None
    c = d["Close"]
    ret20 = c / c.shift(20) - 1
    above50 = c > d["MA50"]
    up_trend = d["MA50"] > d["MA200"]
    now = len(d) - 1
    if pd.isna(d["RSI"].iloc[now]) or pd.isna(ret20.iloc[now]):
        return None

    def _match(i, loose):
        if pd.isna(d["RSI"].iloc[i]) or pd.isna(ret20.iloc[i]) or above50.iloc[i] != above50.iloc[now]:
            return False
        if not loose and pd.notna(d["MA200"].iloc[i]) and pd.notna(d["MA200"].iloc[now]) and up_trend.iloc[i] != up_trend.iloc[now]:
            return False
        return abs(d["RSI"].iloc[i] - d["RSI"].iloc[now]) <= (12 if loose else 8) \
            and abs(ret20.iloc[i] - ret20.iloc[now]) <= (0.08 if loose else 0.05)

    for loose in (False, True):
        cand, last = [], -999
        for i in range(60, now - horizon):
            if _match(i, loose) and i - last >= 5:   # 붙어 있는 날은 하나로 (중복 세기 방지)
                cand.append(i)
                last = i
        if len(cand) >= 8:
            break
    if len(cand) < 5:
        return None
    paths = pd.DataFrame([(c.iloc[i:i + horizon + 1].values / c.iloc[i] - 1) * 100 for i in cand])
    final = paths.iloc[:, -1]
    return {
        "n": len(cand), "loose": loose, "horizon": horizon,
        "up_prob": float((final > 0).mean() * 100),
        "median": float(final.median()), "p10": float(final.quantile(0.1)), "p90": float(final.quantile(0.9)),
        "band_lo": paths.quantile(0.1).values, "band_mid": paths.median().values, "band_hi": paths.quantile(0.9).values,
        "above50": bool(above50.iloc[now]), "rsi": float(d["RSI"].iloc[now]), "ret20": float(ret20.iloc[now] * 100),
        "dates": [d.index[i].date() for i in cand],
    }



# ==========================================
# 5-10. v2.8 미래 시나리오: 과거 움직임을 '묶음'으로 섞어 가상 미래 경로를 만들고, 그 위에 매매 규칙을 적용
#   블록 부트스트랩: 과거 10거래일씩 이어진 실제 움직임(시가·고가·저가·종가·거래량 비율)을 무작위로 골라 이어 붙임
#   → 하루하루 따로 섞는 것보다 '며칠 이어지는 추세·급락'의 성질이 살아 있음
#   지수도 같은 날짜 묶음을 써서 시장 필터(①)까지 함께 흉내 냄
# ==========================================
def _vcp_fast(d):
    """calculate_vcp_score를 표 전체에 한 번에 계산하는 빠른 버전 (가상 경로용, 결과는 거의 같음)."""
    c, h, l = d["Close"], d["High"], d["Low"]
    v = d["Volume"].replace(0, float("nan")).fillna(1.0)
    prox = c / h.rolling(60, min_periods=35).max()
    s_high = ((prox - 0.85) / 0.11 * 25).clip(0, 25).where(prox < 0.96, 25.0).where(prox >= 0.85, 0.0)
    ret60 = (c / c.shift(59) - 1) * 100
    s_trend = ((ret60 / 15 * 18).clip(0, 18) + (c > c.ewm(span=20, adjust=False).mean()) * 7.0).clip(upper=25)
    rng = (h - l) / c.replace(0, 1e-9) * 100
    prev_r, curr_r = rng.shift(10).rolling(20).mean(), rng.rolling(10).mean()
    s_cont = ((1 - curr_r / prev_r) * 50).clip(5, 25).where(curr_r < prev_r, 5.0)
    prev_v, curr_v = v.shift(10).rolling(20).mean(), v.rolling(10).mean()
    s_vol = ((1 - curr_v / prev_v) * 45).clip(5, 25).where(curr_v < prev_v, 5.0)
    return (s_high + s_trend + s_cont + s_vol).round(1)


def _market_flags_fast(idx):
    """market_regime + 50일선 조건을 표 전체에 한 번에 (가상 지수 경로용)."""
    c, vol = idx["Close"], idx["Volume"].fillna(0)
    ma50, ma200 = c.rolling(50).mean(), c.rolling(200, min_periods=120).mean()
    if (vol <= 0).mean() > 0.2:
        dist = pd.Series(15.0, index=idx.index)
    else:
        dd = ((c.pct_change() <= C.DIST_DAY_DROP) & (vol > vol.shift(1))).astype(float).rolling(C.DIST_DAY_LOOKBACK).sum()
        dist = (dd * 7).clip(upper=40)
    score = dist + (c < ma50) * 20 + (c < ma200) * 15 + (ma50 < ma50.shift(5)) * 15 + ((c / c.rolling(60).max() - 1) <= -0.07) * 10
    ok = (c > ma50) & (score <= 65)
    return {t: (bool(v), "") for t, v in ok.items()}


@st.cache_data(ttl=3600, show_spinner=False)
def run_future_scenarios(stock_df, index_df, horizon, similar_only, cfg, is_kr, n_paths=300, block=10, seed=7):
    import numpy as np
    rnd = np.random.default_rng(seed)
    s = stock_df[["Open", "High", "Low", "Close", "Volume"]].copy()
    prev = s["Close"].shift(1)
    rel = pd.DataFrame({"o": s["Open"] / prev, "h": s["High"] / prev, "l": s["Low"] / prev,
                        "c": s["Close"] / prev, "v": s["Volume"]}, index=s.index).iloc[1:]
    if index_df is not None and len(index_df) > 200:
        ix = index_df[["Close", "Volume"]]
        ixr = pd.DataFrame({"ic": ix["Close"] / ix["Close"].shift(1), "iv": ix["Volume"]}, index=ix.index)
        rel = rel.join(ixr, how="inner")
    rel = rel.dropna(subset=["o", "h", "l", "c"])
    bad = (rel["c"] - 1).abs() > (0.30 if is_kr else 0.5)          # 분할·오류 의심 날은 빼기
    n_rel = len(rel)
    starts = [t for t in range(n_rel - block) if not bad.iloc[t:t + block].any()]

    # 비슷한 국면만: 지금과 50일선 위/아래 · 50일선>200일선 여부가 같았던 날에서 시작하는 묶음만 사용
    used_similar = False
    if similar_only:
        c = s["Close"]
        ma50, ma200 = c.rolling(50).mean(), c.rolling(200).mean()
        a50, up = (c > ma50), (ma50 > ma200)
        now_a50, now_up = bool(a50.iloc[-1]), bool(up.iloc[-1])
        pos_of = {t: k for k, t in enumerate(rel.index)}
        ok_dates = set(s.index[(a50 == now_a50) & ((up == now_up) | ma200.isna())])
        sim = [t for t in starts if rel.index[t] in ok_dates and rel.index[t] in pos_of]
        if len(sim) >= 30:
            starts, used_similar = sim, True
    if len(starts) < 20:
        return None

    has_idx = "ic" in rel.columns
    future_dates = pd.bdate_range(s.index[-1] + pd.Timedelta(days=1), periods=horizon)
    base = s.tail(320)
    base_idx = index_df[["Close", "Volume"]].tail(320) if has_idx else None
    R = rel[["o", "h", "l", "c", "v"] + (["ic", "iv"] if has_idx else [])].to_numpy()
    col = {k: i for i, k in enumerate(["o", "h", "l", "c", "v"] + (["ic", "iv"] if has_idx else []))}

    rule_ret, hold_ret, rule_mdd, hold_mdd, trades_n, paths, rule_rows = [], [], [], [], [], [], []
    for p in range(n_paths):
        picks = []
        while len(picks) < horizon:
            t0 = starts[int(rnd.integers(len(starts)))]
            picks.extend(range(t0, t0 + block))
        rows = R[picks[:horizon]]
        last_c = float(base["Close"].iloc[-1])
        closes = last_c * np.cumprod(rows[:, col["c"]])
        prev_c = np.concatenate([[last_c], closes[:-1]])
        fut = pd.DataFrame({"Open": prev_c * rows[:, col["o"]], "High": prev_c * rows[:, col["h"]],
                            "Low": prev_c * rows[:, col["l"]], "Close": closes, "Volume": rows[:, col["v"]]},
                           index=future_dates)
        d = pd.concat([base, fut])
        d = add_indicators(d)
        d["MA200"] = d["Close"].rolling(200, min_periods=120).mean()
        d["HIGH252"] = d["High"].rolling(252, min_periods=120).max()
        d["VCP"] = _vcp_fast(d)
        mkt = {}
        if has_idx and cfg.get("market"):
            last_i = float(base_idx["Close"].iloc[-1])
            fi = pd.DataFrame({"Close": last_i * np.cumprod(rows[:, col["ic"]]), "Volume": rows[:, col["iv"]]}, index=future_dates)
            mkt = _market_flags_fast(pd.concat([base_idx, fi]))
        c2 = dict(cfg)
        if not has_idx:
            c2["market"] = False
        r = run_backtest(d, mkt, future_dates[0], c2, is_kr)
        if r is None:
            continue
        rule_ret.append(r["total_ret"]); hold_ret.append(r["hold_ret"])
        rule_rows.append(r["n"] > 0)
        rule_mdd.append(r["mdd"]); hold_mdd.append(r["hold_mdd"]); trades_n.append(r["n"])
        if len(paths) < 300:
            paths.append(closes / last_c * 100 - 100)
    if not rule_ret:
        return None
    P = np.array(paths)
    q = lambda a, x: float(np.percentile(a, x))
    rr, hr = np.array(rule_ret), np.array(hold_ret)
    bought = rr[np.array(rule_rows, dtype=bool)]
    return {
        "n": len(rr), "horizon": horizon, "similar": used_similar, "has_idx": has_idx,
        "dates": list(future_dates), "last_close": float(base["Close"].iloc[-1]),
        "hist": base["Close"].tail(60),
        "band_lo": np.percentile(P, 10, axis=0), "band_mid": np.percentile(P, 50, axis=0),
        "band_hi": np.percentile(P, 90, axis=0), "samples": P[:8],
        "rule": {"win": float((rr > 0).mean() * 100), "med": q(rr, 50), "p10": q(rr, 10), "p90": q(rr, 90),
                 "mdd": float(np.median(rule_mdd)), "trades": float(np.mean(trades_n)), "all": rr,
                 "bought": float(len(bought) / len(rr) * 100),
                 "b_win": float((bought > 0).mean() * 100) if len(bought) else None,
                 "b_med": q(bought, 50) if len(bought) else None,
                 "b_p10": q(bought, 10) if len(bought) else None},
        "hold": {"win": float((hr > 0).mean() * 100), "med": q(hr, 50), "p10": q(hr, 10), "p90": q(hr, 90),
                 "mdd": float(np.median(hold_mdd)), "all": hr},
    }


def scenario_story(sc, style_name):
    r, h = sc["rule"], sc["hold"]
    months = "3개월" if sc["horizon"] <= 70 else "6개월"
    txt = (f"과거 움직임을 섞어 만든 앞으로 {months}의 가상 미래 <b>{sc['n']}개</b>에 {style_name} 규칙을 적용해 봤어요. "
           + (f"규칙은 100개 미래 중 <b>{r['bought']:.0f}개에서만 샀어요</b>. 안 산 미래는 <b>0% (현금 그대로, 돈을 지킴)</b>예요. "
              f"산 경우만 보면 <b>{r['b_win']:.0f}%가 이익</b>, 보통 <b>{r['b_med']:+.1f}%</b>, 나쁜 경우 <b>{r['b_p10']:+.1f}%</b>예요. "
              if r.get("bought") is not None and r.get("b_win") is not None and r["bought"] < 95 else
              f"규칙대로 하면 <b>100번 중 {r['win']:.0f}번 이익</b>, 보통 <b>{r['med']:+.1f}%</b>, 나쁜 경우(하위 10%) <b>{r['p10']:+.1f}%</b>예요. ") +
           f"그냥 들고 있으면 100번 중 {h['win']:.0f}번 이익, 보통 {h['med']:+.1f}%, 나쁜 경우 {h['p10']:+.1f}%예요. ")
    if r["trades"] < 0.5:
        return (f"과거 움직임을 섞어 만든 앞으로 {months}의 가상 미래 <b>{sc['n']}개</b>에 {style_name} 규칙을 적용해 봤는데, "
                f"<b>대부분의 미래에서 매수 조건이 맞지 않아 거의 사지 않았어요</b> (평균 {r['trades']:.1f}번). "
                f"그래서 돈이 대부분 현금으로 남아 결과가 0% 근처예요. 그냥 들고 있으면 100번 중 {h['win']:.0f}번 이익, "
                f"보통 {h['med']:+.1f}%, 나쁜 경우 {h['p10']:+.1f}%예요. "
                f"→ 지금 이 종목은 규칙상 <b>'기다릴 때'</b>라는 뜻이에요. 고급 설정에서 조건을 풀면 결과가 달라져요.")
    if r["p10"] > h["p10"] + 3 and r["p90"] < h["p90"] - 3:
        txt += "→ 규칙이 <b>나쁜 경우의 손실을 줄여 주지만</b>, 크게 오르는 경우의 수익도 함께 줄여요. 안전벨트 같은 역할이에요."
    elif r["med"] > h["med"] and r["p10"] >= h["p10"]:
        txt += "→ 이 가정에서는 규칙이 <b>보통 결과도, 나쁜 경우도 더 나았어요</b>."
    elif r["med"] < h["med"] and r["p10"] <= h["p10"]:
        txt += "→ 이 가정에서는 규칙이 <b>오히려 불리했어요</b>. 이 종목엔 다른 스타일이 맞을 수 있어요."
    else:
        txt += "→ 규칙과 그냥 보유의 차이가 크지 않아요."
    if r["trades"] < 1:
        txt += f" (사는 경우가 적었어요: 가상 미래 하나당 평균 {r['trades']:.1f}번)"
    return txt




# ==========================================
# 5-11. v2.11 스캐너 종목 한꺼번에: "이 종목들 지금 들어가면?"
#   스캐너 = '눈여겨볼 후보'(손익비·추세·VCP 점수)  /  매매 규칙 = '오늘 실제로 사는 날'(시장·추세·고점·VCP·돌파 모두 충족)
#   가상 미래에서 규칙이 안 산 경우는 0% (현금 그대로) → '산 경우'만 따로 떼어 보여줌
# ==========================================
BATCH_MAX = 10
RELAX = {"vcp_min": 30, "vol_mult": 1.2, "market": False}   # 조건 완화: VCP 30점 · 거래량 1.2배 · 시장 필터 끔
# 단타 규칙 약점 진단용 변형들 (과거 3년)
RULE_VARIANTS = [
    ("① 지금 기본 규칙", {}),
    ("② 3일 룰 끔 (자리 잡을 시간 주기)", {"three": False}),
    ("③ 손절 넓게 (3×ATR, 최대 12%)", {"stop_mult": 3.0, "stop_max": 0.12}),
    ("④ 추격 금지 (시가가 돌파가 +3% 넘으면 안 삼)", {"max_chase": 0.03}),
    ("⑤ 시장 필터 끔", {"market": False}),
    ("⑥ ②+③+④ 묶음 개선안", {"three": False, "stop_mult": 3.0, "stop_max": 0.12, "max_chase": 0.03}),
    ("⑦ (참고) 수수료·세금·미끄러짐 0", {"no_cost": True}),
]


def bt_signal_now(d, mkt, cfg):
    """오늘(마지막 봉) 기준 규칙상 매수 신호. (모두 충족 여부, 부족한 조건 목록, 확인한 조건 수)"""
    row, i = d.iloc[-1], len(d) - 1
    missing, total = [], 0
    if cfg["market"] and mkt:
        total += 1
        if not mkt.get(d.index[-1], (True, ""))[0]:
            missing.append("시장")
    if cfg["stock"]:
        total += 3
        ma50, ma200 = row["MA50"], row["MA200"]
        trend = pd.notna(ma50) and row["Close"] > ma50 and ((pd.notna(ma200) and ma50 > ma200) or pd.isna(ma200))
        if not trend:
            missing.append("추세")
        if not (pd.notna(row["HIGH252"]) and row["Close"] >= 0.75 * row["HIGH252"]):
            missing.append("고점 근처")
        if not (pd.notna(row["VCP"]) and row["VCP"] >= cfg["vcp_min"]):
            missing.append("VCP")
    if cfg["timing"]:
        total += 1
        if cfg["strategy"].startswith("🌳"):
            prev = d.iloc[i - 1]
            if not (pd.notna(row["MA20"]) and row["Close"] > row["MA20"] and prev["Close"] <= prev["MA20"]):
                missing.append("20일선 돌파")
        elif not (pd.notna(row["PIVOT"]) and row["Close"] > row["PIVOT"] and pd.notna(row["VOL_RATIO"]) and row["VOL_RATIO"] >= cfg["vol_mult"]):
            missing.append("돌파+거래량")
    return (not missing), missing, total


def _batch_cfg(style, relaxed):
    pre = BT_PRESETS[style]
    cfg = {"strategy": style, "weight": 1.0, "cash": float(C.START_CASH), "vcp_min": 50, "vol_mult": 1.5, **pre}
    if relaxed:
        cfg.update(RELAX)
    return cfg


def _fmt_pct(x):
    return "-" if x is None else f"{x:+.1f}%"


def run_batch_outlook(items, style, horizon, with_relaxed, progress=None):
    """items: [(이름, 코드)] → 종목별 결과 dict 목록."""
    out = []
    start_bt = (pd.Timestamp(datetime.now().date()) - pd.DateOffset(years=3)).normalize()
    idx_cache = {}
    scan_sig = {r["종목명"]: r["신호등"] for r in (st.session_state.get("scan_results") or [])}
    for k, (name, code) in enumerate(items):
        if progress:
            progress.progress((k + 0.1) / len(items), text=f"{name} 확인 중... ({k + 1}/{len(items)})")
        row = {"종목": name, "스캐너 판정": scan_sig.get(name, "-"), "_code": code}
        try:
            raw, _ = bt_load_daily(code, 5)
            is_kr = safety.is_kr(code)
            isym = "^KS11" if code.endswith(".KS") else ("^KQ11" if code.endswith(".KQ") else "^IXIC")
            if isym not in idx_cache:
                try:
                    idx_cache[isym] = bt_load_daily(isym, 5)[0]
                except Exception:
                    idx_cache[isym] = None
            idx = idx_cache[isym]
            d = bt_prepare(raw, start_bt)
            mkt = bt_market_flags(idx, start_bt) if idx is not None else {}
            for tag, relaxed in [("", False)] + ([("완화 ", True)] if with_relaxed else []):
                cfg = _batch_cfg(style, relaxed)
                ok, miss, total = bt_signal_now(d, mkt, cfg)
                sc = run_future_scenarios(raw, idx, horizon, False, cfg, is_kr, n_paths=100)
                past = run_backtest(d, mkt, start_bt, cfg, is_kr)
                row[f"{tag}오늘 규칙 판정"] = (f"✅ 오늘 사는 날 ({total}/{total})" if ok
                                          else f"⏳ 기다림 ({total - len(miss)}/{total} 충족 · 부족: {'·'.join(miss)})")
                if sc:
                    rr = sc["rule"]
                    row[f"{tag}가상 미래 100개 중 산 횟수"] = round(rr["bought"])
                    row[f"{tag}산 경우 이긴 비율"] = "-" if rr["b_win"] is None else f"{rr['b_win']:.0f}%"
                    row[f"{tag}산 경우 보통 결과"] = _fmt_pct(rr["b_med"])
                    row[f"{tag}산 경우 나쁜 경우"] = _fmt_pct(rr["b_p10"])
                    row[f"_{tag}bought"], row[f"_{tag}b_win"], row[f"_{tag}b_med"] = rr["bought"], rr["b_win"], rr["b_med"]
                    if not relaxed:
                        row["그냥 보유: 100개 중 이익"] = round(sc["hold"]["win"])
                        row["그냥 보유: 보통 결과"] = _fmt_pct(sc["hold"]["med"])
                if past and not relaxed:
                    row["과거 3년: 규칙"] = _fmt_pct(past["total_ret"])
                    row["과거 3년: 그냥 보유"] = _fmt_pct(past["hold_ret"])
                    row["과거 3년 거래 수"] = past["n"]
                    row["_past"], row["_hold_past"] = past["total_ret"], past["hold_ret"]
                row[f"_{tag}ok"] = ok
                row[f"_{tag}met"] = (total - len(miss)) / total if total else 0
        except Exception as e:
            msg = str(e)
            row["오늘 규칙 판정"] = ("⚠️ 데이터 부족 (최근 상장 종목?)" if "거래일뿐" in msg or "일뿐" in msg
                                 else f"⚠️ 시세 오류 ({type(e).__name__})")
            row["_err"] = msg[:120]
        out.append(row)
    if progress:
        progress.progress(1.0, text="완료!")
    out.sort(key=lambda r: (r.get("_ok", False), r.get("_met", -1), r.get("_b_win") or -1, r.get("_b_med") or -99), reverse=True)
    return out


def batch_story(rows, style, with_relaxed):
    good = [r for r in rows if "_bought" in r]
    if not good:
        return "결과를 만들 수 있는 종목이 없었어요. 시세를 불러오지 못했을 수 있어요."
    sname = style.split(" (")[0]
    now_ok = [r["종목"] for r in good if r.get("_ok")]
    avg_b = sum(r["_bought"] for r in good) / len(good)
    txt = ""
    if now_ok:
        txt += f"<b>오늘 바로 {sname} 규칙상 '사는 날'인 종목: {', '.join(now_ok)}</b>. "
    else:
        txt += (f"<b>오늘 {sname} 규칙상 '사는 날'인 종목은 없어요.</b> 스캐너는 '눈여겨볼 후보'를 고르는 체이고, "
                f"규칙은 '오늘 실제로 사는 날'을 고르는 방아쇠라서 기준이 더 깐깐해요. ")
    txt += (f"가상 미래 100개를 돌려 보니 규칙이 실제로 산 경우는 종목당 평균 <b>{avg_b:.0f}번</b>뿐이고, "
            f"나머지는 <b>안 사고 현금을 지켜서 0%</b>예요. 그래서 '이익 횟수'가 적게 보여도 손해를 본 게 아니에요. ")
    bought = [r for r in good if r.get("_b_win") is not None and r["_bought"] >= 5]
    if bought:
        best = max(bought, key=lambda r: (r["_b_win"], r["_b_med"]))
        txt += (f"산 경우만 떼어 보면 가장 좋았던 건 <b>{best['종목']}</b>: 산 {best['_bought']:.0f}번 중 "
                f"{best['_b_win']:.0f}%가 이익, 보통 {best['_b_med']:+.1f}%예요. ")
    past = [r for r in good if "_past" in r]
    if past:
        worse = sum(1 for r in past if r["_past"] < r["_hold_past"])
        neg = sum(1 for r in past if r["_past"] < 0)
        if worse:
            txt += (f"⚠️ 다만 과거 3년 검증에서 {len(past)}개 중 <b>{worse}개는 규칙이 그냥 보유보다 나빴어요</b>. "
                    f"아래 '🔧 규칙 약점 진단'으로 어디가 문제인지 확인해 보세요.")
        elif neg:
            txt += (f"과거 3년 검증에선 규칙이 그냥 보유보다는 나았지만 {len(past)}개 중 <b>{neg}개는 마이너스</b>였어요 "
                    f"(하락장에서 손실을 줄인 것). 아래 '🔧 규칙 약점 진단'으로 더 나은 설정이 있는지 확인해 보세요.")
        else:
            txt += f"과거 3년 검증에선 {len(past)}개 모두 규칙 결과가 플러스였어요."
    if with_relaxed:
        more = [r["종목"] for r in good if r.get("_완화 ok") and not r.get("_ok")]
        if more:
            txt += f" 조건을 풀면 {', '.join(more)}도 오늘 사는 날이 돼요."
    return txt


def run_rule_diagnosis(items, style, progress=None):
    """스캐너 종목들 과거 3년에 규칙 변형 7가지를 돌려 평균을 비교."""
    start_bt = (pd.Timestamp(datetime.now().date()) - pd.DateOffset(years=3)).normalize()
    prepared = []
    idx_cache = {}
    for k, (name, code) in enumerate(items):
        if progress:
            progress.progress((k + 0.1) / (len(items) + 1), text=f"{name} 과거 3년 준비 중...")
        try:
            raw, _ = bt_load_daily(code, 3)
            isym = "^KS11" if code.endswith(".KS") else ("^KQ11" if code.endswith(".KQ") else "^IXIC")
            if isym not in idx_cache:
                try:
                    idx_cache[isym] = bt_market_flags(bt_load_daily(isym, 3)[0], start_bt)
                except Exception:
                    idx_cache[isym] = {}
            prepared.append((name, bt_prepare(raw, start_bt), idx_cache[isym], safety.is_kr(code)))
        except Exception:
            continue
    rows = []
    for label, change in RULE_VARIANTS:
        cfg = {**_batch_cfg(style, False), **change}
        rets, holds, wins, mdds, ntr, pos_cnt, reasons = [], [], [], [], 0, 0, Counter()
        for name, d, mkt, is_kr in prepared:
            r = run_backtest(d, mkt, start_bt, cfg, is_kr)
            if not r:
                continue
            rets.append(r["total_ret"]); holds.append(r["hold_ret"]); mdds.append(r["mdd"]); ntr += r["n"]
            pos_cnt += r["total_ret"] > 0
            if r["n"]:
                wins.append(r["win_rate"])
                reasons.update(r["trades"]["청산 이유"].str.replace(r" \(.*\)$", "", regex=True))
        if not rets:
            continue
        top = reasons.most_common(1)[0] if reasons else ("-", 0)
        rows.append({"규칙": label, "평균 수익(3년)": round(sum(rets) / len(rets), 1),
                     "그냥 보유 평균": round(sum(holds) / len(holds), 1),
                     "플러스 종목": f"{pos_cnt}/{len(rets)}",
                     "평균 승률": round(sum(wins) / len(wins), 1) if wins else 0.0,
                     "평균 최악 낙폭": round(sum(mdds) / len(mdds), 1), "총 거래 수": ntr,
                     "가장 많은 청산 이유": f"{top[0]} ({top[1]}번)"})
    if progress:
        progress.progress(1.0, text="완료!")
    return rows, len(prepared)


def diagnosis_story(rows):
    if not rows:
        return "진단할 데이터가 없었어요."
    base = rows[0]
    best = max(rows[1:-1], key=lambda r: r["평균 수익(3년)"]) if len(rows) > 2 else base
    cost = rows[-1] if rows[-1]["규칙"].startswith("⑦") else None
    txt = (f"지금 기본 규칙은 과거 3년 평균 <b>{base['평균 수익(3년)']:+.1f}%</b> (그냥 보유 {base['그냥 보유 평균']:+.1f}%), "
           f"승률 {base['평균 승률']:.0f}%, 가장 많이 끝난 이유는 '<b>{base['가장 많은 청산 이유']}</b>'예요. ")
    if best["평균 수익(3년)"] > base["평균 수익(3년)"] + 2:
        txt += (f"7가지 중 <b>{best['규칙']}</b>이 평균 {best['평균 수익(3년)']:+.1f}%로 가장 나았어요 "
                f"(최악 낙폭 {best['평균 최악 낙폭']:.1f}%). 이 방향으로 고치는 게 좋아 보여요. ")
    else:
        txt += "바꿔 본 변형 중 뚜렷하게 나은 건 없었어요. 단타 돌파 자체가 지금 이 종목들·기간과 잘 안 맞을 수 있어요(장기 스타일도 비교해 보세요). "
    if cost:
        gap = cost["평균 수익(3년)"] - base["평균 수익(3년)"]
        txt += f"수수료·세금·미끄러짐이 3년 동안 평균 <b>{gap:.1f}%p</b>를 깎았어요" + (" (거래가 많을수록 커져요)." if gap > 3 else " (큰 원인은 아니에요).")
    return txt


def render_batch_section(items, key):
    """스캐너 화면과 전략 검증실에서 함께 쓰는 '이 종목들 지금 들어가면?' 블록."""
    if not items:
        st.caption("먼저 '🎯 오늘의 스윙·VCP 포착 스캐너'에서 스캔을 돌려 주세요. 걸러진 종목이 여기로 넘어와요.")
        return
    use = items[:BATCH_MAX]
    st.caption(f"대상: {', '.join(n for n, _ in use)}" + (f" 외 {len(items) - BATCH_MAX}개는 시간이 오래 걸려 제외" if len(items) > BATCH_MAX else ""))
    c1, c2, c3 = st.columns([1.3, 0.8, 1.2])
    style = c1.radio("스타일", list(BT_PRESETS.keys()), horizontal=True, key=f"{key}_style")
    horizon = c2.radio("기간", [63, 126], horizontal=True, key=f"{key}_h", format_func=lambda h: "3개월" if h == 63 else "6개월")
    relaxed = c3.checkbox("조건 완화도 같이 비교 (VCP 30점 · 거래량 1.2배 · 시장 필터 끔)", key=f"{key}_relax",
                          help="기본 조건이 너무 깐깐해서 아무것도 안 걸릴 때, 조건을 풀면 어떻게 달라지는지 옆 칸에 같이 보여줘요. 시간은 두 배 걸려요.")
    b1, b2 = st.columns([1.4, 1])
    if b1.button(f"🔮 이 종목들 지금 들어가면? ({len(use)}개 · 약 {len(use) * (8 if relaxed else 4)}초)",
                 type="primary", use_container_width=True, key=f"{key}_run"):
        bar = st.progress(0.0, text="준비 중...")
        rows = run_batch_outlook(use, style, horizon, relaxed, progress=bar)
        st.session_state.batch_result = {"rows": rows, "style": style, "relaxed": relaxed, "names": [n for n, _ in use], "h": horizon}
    if b2.button(f"🔧 {style.split(' (')[0]} 규칙 약점 진단 (과거 3년 · 7가지 변형)", use_container_width=True, key=f"{key}_diag",
                 help="손절 폭, 3일 룰, 추격 금지, 시장 필터, 비용을 하나씩 바꿔서 이 종목들의 과거 3년 결과를 비교해요."):
        bar = st.progress(0.0, text="준비 중...")
        drows, n_ok = run_rule_diagnosis(use, style, progress=bar)
        st.session_state.diag_result = {"rows": drows, "n": n_ok, "names": [n for n, _ in use], "style": style}

    br = st.session_state.get("batch_result")
    if br and br["names"] == [n for n, _ in use]:
        st.markdown(f"<div style='padding:16px 18px;border-radius:12px;background:#171C24;border:1px solid #2E3542;"
                    f"font-size:16px;line-height:1.75;margin:8px 0'>{batch_story(br['rows'], br['style'], br['relaxed'])}</div>",
                    unsafe_allow_html=True)
        cols = ["종목", "스캐너 판정", "오늘 규칙 판정", "가상 미래 100개 중 산 횟수", "산 경우 이긴 비율", "산 경우 보통 결과",
                "산 경우 나쁜 경우", "그냥 보유: 100개 중 이익", "그냥 보유: 보통 결과", "과거 3년: 규칙", "과거 3년: 그냥 보유", "과거 3년 거래 수"]
        if br["relaxed"]:
            cols += ["완화 오늘 규칙 판정", "완화 가상 미래 100개 중 산 횟수", "완화 산 경우 이긴 비율", "완화 산 경우 보통 결과"]
        df_b = pd.DataFrame(br["rows"])
        st.dataframe(df_b[[c for c in cols if c in df_b.columns]], use_container_width=True, hide_index=True)
        with st.expander("❓ 표 읽는 법", expanded=False):
            st.markdown(
                "- **스캐너 판정**: '눈여겨볼 만한가' (손익비·추세 점수·VCP). 후보를 고르는 넓은 체예요.\n"
                "- **오늘 규칙 판정**: '오늘 실제로 사는 날인가'. 단타는 시장·추세·52주 고점 근처·VCP·**오늘 돌파+거래량**을 모두 봐요. "
                "(○/○ 충족)에서 몇 개를 넘었는지, '부족'에 무엇이 모자란지 나와요. 돌파는 특정한 날에만 생겨서 대부분 '기다림'이 정상이에요.\n"
                f"- **가상 미래 100개 중 산 횟수**: 앞으로 {'3' if br['h'] == 63 else '6'}개월 가상 미래 100개 중 규칙이 한 번이라도 산 미래 수. "
                "**안 산 미래는 현금 그대로라 0%**예요 (손해 아님).\n"
                "- **산 경우 이긴 비율 / 보통 결과 / 나쁜 경우**: 실제로 산 미래만 모아서 본 결과예요. 산 횟수가 5번 미만이면 숫자를 믿기 어려워요.\n"
                "- **과거 3년**: 같은 규칙을 지난 3년 실제 차트에 적용한 결과와, 그냥 사서 들고 있었을 때 비교예요.")
        errs = [r for r in br["rows"] if "_err" in r]
        for r in errs:
            st.caption(f"⚠️ {r['종목']}: {r['_err']}")

    dr = st.session_state.get("diag_result")
    if dr and dr["names"] == [n for n, _ in use] and dr["rows"]:
        st.markdown(f"#### 🔧 {dr['style'].split(' (')[0]} 규칙 약점 진단 ({dr['n']}개 종목 · 과거 3년 · 종목마다 계좌 100%)")
        st.markdown(f"<div style='padding:16px 18px;border-radius:12px;background:#171C24;border:1px solid #2E3542;"
                    f"font-size:16px;line-height:1.75;margin:8px 0'>{diagnosis_story(dr['rows'])}</div>", unsafe_allow_html=True)
        st.dataframe(pd.DataFrame(dr["rows"]), use_container_width=True, hide_index=True)
        st.caption("평균 수익이 높아도 '평균 최악 낙폭'이 크게 나빠지면 좋은 개선이 아니에요. 종목 수가 적으면 우연일 수 있으니 다른 날 스캔 결과로도 다시 돌려 보세요.")


def scan_items_from_state():
    """스캐너 결과 → [(이름, 코드)]"""
    items = []
    for r in st.session_state.get("scan_results") or []:
        code = r.get("_code") or popular_stocks.get(r["종목명"])
        if code and code != "CUSTOM":
            items.append((r["종목명"], code))
    return items


# ==========================================
# 5-12. v2.16 ☀️ 오늘의 작전: ① 시장 → ② 스캐너 → ③ 시뮬레이션 → ④ AI 토론 → ⑤ 최종 판정 + 계획 저장
#   저장 파일: app_data/accounts/<계좌>/plans/plan_YYYY-MM-DD.json (+ latest_plan.json)
#   나중에 만들 자동매매 엔진이 이 JSON을 읽어 매매합니다 (schema: daily_plan.v1)
# ==========================================
OP_STEPS = ["① 시장 상태", "② 스캐너", "③ 후보 시뮬레이션", "④ AI 토론", "⑤ 최종 판정"]
OP_SCOPES = {
    "⭐ 내 즐겨찾기": "fav",
    "🔥 한국 거래대금 상위 30": "kr_top",
    "🏆 코스피 시총 상위 30": "kr_cap",
    "🇺🇸 미국 주요 AI·기술주": "us_ai",
}


def op_local_now():
    return datetime.now(KST) - timedelta(hours=9 - LOCAL_UTC_OFFSET)


def op_clock_text():
    kst = datetime.now(KST)
    loc = op_local_now()
    open_kst = kst.replace(hour=9, minute=0, second=0, microsecond=0)
    close_kst = kst.replace(hour=15, minute=30, second=0, microsecond=0)
    if kst.weekday() >= 5:
        when = "오늘은 주말이라 한국장이 쉬어요 (계획은 다음 거래일용)"
    elif kst < open_kst:
        mins = int((open_kst - kst).total_seconds() // 60)
        when = f"한국장 개장까지 <b>{mins // 60}시간 {mins % 60}분</b>" if mins >= 60 else f"한국장 개장까지 <b>{mins}분</b>"
    elif kst < close_kst:
        when = "🟢 한국장 <b>열려 있어요</b>"
    else:
        when = "한국장이 끝났어요 (계획은 다음 거래일용)"
    return f"🕖 현지 {loc:%H:%M} · 한국 {kst:%H:%M} · {when}"


def op_trade_day():
    """계획이 쓰일 거래일 (KST). 주말이나 장 마감(15:30) 뒤면 다음 평일."""
    kst = datetime.now(KST)
    d = kst
    if kst.weekday() >= 5 or (kst.hour, kst.minute) >= (15, 30):
        d = kst + timedelta(days=1)
        while d.weekday() >= 5:
            d += timedelta(days=1)
    return d.replace(hour=9, minute=0, second=0, microsecond=0)


def op_universe(scopes, kr_n=30):
    uni = {}
    for sc in scopes:
        key = OP_SCOPES.get(sc)
        if key == "fav":
            for f in st.session_state.get("fav_list") or []:
                uni.setdefault(f["code"], f["name"])
        elif key == "kr_top":
            for n, c in list(get_scan_universe("🔥 오늘 거래대금 상위 50개 (주도주)", [], popular_stocks).items())[:kr_n]:
                uni.setdefault(c, n)
        elif key == "kr_cap":
            for n, c in list(get_scan_universe("🏆 코스피 시가총액 상위 50개 (대형주)", [], popular_stocks).items())[:kr_n]:
                uni.setdefault(c, n)
        elif key == "us_ai":
            for n, c in US_AI_TECH_STOCKS.items():
                uni.setdefault(c, n)
    return [(n, c) for c, n in uni.items() if c and c != "CUSTOM"]


def op_vcp_universe():
    """v2.19: '🎯 VCP 포착 스캐너'에서 걸러진 종목(초록불·노란불)을 먼저 후보로 씀."""
    return [(r["종목명"], r["_code"]) for r in (st.session_state.get("scan_results") or []) if r.get("_code")]


def op_step_market():
    fx = None
    try:
        fx = macro_data["metrics"]["원/달러"]["price"]
    except Exception:
        pass
    ok = risk_breaker.allows_new_risk and risk_regime.zone not in ("RED", "UNKNOWN")
    why = []
    if not risk_breaker.allows_new_risk:
        why.append(f"서킷브레이커 {risk_breaker.status}: " + ("; ".join(risk_breaker.reasons[:2]) or "-"))
    if risk_regime.zone in ("RED", "UNKNOWN"):
        why.append(f"시장 국면 {risk_regime.zone}" + (f" ({'; '.join(risk_regime.reasons[:2])})" if risk_regime.reasons else ""))
    return {"ok": ok, "why": why, "macro_state": macro_data.get("state"), "macro_badge": macro_data.get("badge"),
            "macro_desc": macro_data.get("desc"), "zone": risk_regime.zone, "score": risk_regime.score,
            "risk_mult": risk_regime.risk_mult, "regime_reasons": risk_regime.reasons[:4],
            "breaker": risk_breaker.status, "breaker_reasons": risk_breaker.reasons[:4], "usdkrw": fx}


def _op_load(code):
    try:
        df, src = fetch_price_history(code, "6mo", "1d")
        return df, src
    except Exception as e:
        return None, str(e)[:80]


def op_step_scan(universe, target_rr, progress=None):
    from concurrent.futures import ThreadPoolExecutor
    rows, failed = [], []
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {c: ex.submit(_op_load, c) for _, c in universe}
        for k, (name, code) in enumerate(universe):
            df, src = futs[code].result()
            if progress:
                progress(k + 1, len(universe), f"{name} 확인 중")
            ev = evaluate_trade_signal(df, target_rr=target_rr) if df is not None else None
            if not ev:
                failed.append(name)
                continue
            rows.append({"name": name, "code": code, **ev,
                         "score": ev["quant_score"] * 0.5 + ev["vcp_score"] * 0.5 + min(ev["rr"], 3) * 5})
    order = {"🟢 초록불": 0, "🟡 노란불": 1, "🔴 빨간불": 2}
    rows.sort(key=lambda r: (order.get(r["signal"], 3), -r["score"]))
    return {"rows": rows, "failed": failed, "n": len(universe)}


def op_step_sim(cands, style, progress=None):
    """후보 → run_batch_outlook (오늘 규칙 판정 · 가상 미래 100개 · 과거 3년)."""
    class _P:
        def progress(self, v, text=""):
            if progress:
                progress(v, 1.0, text)
    rows = run_batch_outlook([(c["name"], c["code"]) for c in cands], style, 60, False, _P())
    by = {r["_code"]: r for r in rows}
    return {"rows": rows, "by": by}


def _op_fact(c, sim, mkt):
    s = sim.get(c["code"], {}) if sim else {}
    return (f"종목={c['name']}({c['code']}) | 현재가={c['price']:,.2f} | 스캐너={c['signal']} | 추세={c['quant_score']}점 | "
            f"VCP={c['vcp_score']}점 | RSI={c['rsi']} | 거래량={c['vol_ratio']:.0f}% | 손절={c['stop_loss']:,.2f}(-{c['risk_pct']}%) | "
            f"목표={c['take_profit']:,.2f}(+{c['reward_pct']}%) | 손익비={c['rr']}배 | "
            f"오늘규칙={s.get('오늘 규칙 판정', '-')} | 가상미래 산횟수={s.get('가상 미래 100개 중 산 횟수', '-')}/100, "
            f"산경우승률={s.get('산 경우 이긴 비율', '-')}, 산경우보통={s.get('산 경우 보통 결과', '-')} | "
            f"과거3년 규칙={s.get('과거 3년: 규칙', '-')} vs 보유={s.get('과거 3년: 그냥 보유', '-')} | "
            f"시장={mkt.get('macro_badge')} 국면={mkt.get('zone')}({mkt.get('score')}) 서킷={mkt.get('breaker')}")


def op_step_ai(cands, sim, mkt, n_ai, progress=None):
    out = {}
    if n_ai <= 0:
        return {"skipped": "AI 토론 끔", "res": out}
    if not os.getenv("OPENAI_API_KEY"):
        return {"skipped": ".env 에 OPENAI_API_KEY 가 없어서 AI 토론을 건너뛰었어요 (규칙만으로 판정)", "res": out}
    llm = ChatOpenAI(model="gpt-4o-mini", temperature=0.2, timeout=40)
    for k, c in enumerate(cands[:n_ai]):
        if progress:
            progress(k + 0.5, n_ai, f"{c['name']} 강세 vs 약세 토론 중")
        fact = _op_fact(c, sim, mkt)
        try:
            bull = (PromptTemplate.from_template(
                "당신은 '강세 AI'입니다. 팩트만 근거로 오늘 진입 찬성 논거를 2줄로. 없는 숫자 금지.\n팩트: {fact}") | llm).invoke({"fact": fact}).content
            bear = (PromptTemplate.from_template(
                "당신은 계좌를 지키는 '약세 AI'입니다. 강세 주장을 반박하고 위험(추세·VCP·과거 검증 부진·시장 부담·손익비)을 2줄로.\n팩트: {fact}\n강세: {bull}") | llm).invoke({"fact": fact, "bull": bull}).content
            judge = (PromptTemplate.from_template(
                "당신은 최종 심사 AI입니다. 아래 형식 2줄로만 답하세요.\n"
                "판정: PASS 또는 CAUTION 또는 VETO\n이유: 숫자를 인용한 한 문장\n팩트: {fact}\n강세: {bull}\n약세: {bear}") | llm).invoke(
                {"fact": fact, "bull": bull, "bear": bear}).content
            up = judge.upper()
            verdict = "VETO" if "VETO" in up else ("PASS" if "PASS" in up else "CAUTION")
            reason = next((l.split(":", 1)[-1].strip() for l in judge.splitlines() if l.strip().startswith("이유")), judge.strip()[:120])
            out[c["code"]] = {"verdict": verdict, "reason": reason, "bull": bull.strip(), "bear": bear.strip()}
        except Exception as e:
            out[c["code"]] = {"verdict": "ERROR", "reason": f"AI 호출 실패: {type(e).__name__}", "bull": "", "bear": ""}
    return {"skipped": "", "res": out}


def op_step_final(mkt, scan, simr, ai, style, max_picks=2):
    """최종 판정 + 자동매매 엔진용 계획(dict)."""
    kst = datetime.now(KST)
    tday = op_trade_day()
    sim = (simr or {}).get("by", {})
    ai_res = (ai or {}).get("res", {})
    fx = mkt.get("usdkrw") or 1400.0
    if not (800 <= fx <= 2500):
        fx = 1400.0
    eq = risk_equity
    open_risk = risk_open_risk
    picks, watch, reasons_wait = [], [], []
    if not mkt["ok"]:
        reasons_wait += mkt["why"]
    cands = [c for c in (scan or {}).get("rows", []) if c["code"] in sim] or (scan or {}).get("rows", [])[:0]
    for c in cands:
        s = sim.get(c["code"], {})
        a = ai_res.get(c["code"], {})
        is_kr = safety.is_kr(c["code"])
        rule_ok = bool(s.get("_ok"))
        met = s.get("_met", 0) or 0
        b_win = s.get("_b_win")
        block = []
        if c["signal"] != "🟢 초록불":
            block.append(f"스캐너 {c['signal']}")
        if a.get("verdict") == "VETO":
            block.append("AI 심사 VETO")
        if not rule_ok and met < 0.6:
            block.append(f"매매 규칙 조건 {met * 100:.0f}%만 충족")
        if b_win is not None and s.get("_bought", 0) >= 5 and b_win < 40:
            block.append(f"가상 미래에서 산 경우 승률 {b_win:.0f}%")
        if s.get("_past") is not None and s.get("_hold_past") is not None and s["_past"] < -10:
            block.append(f"과거 3년 규칙 {s['_past']:+.1f}%")
        price = float(c["price"])
        pivot = None
        try:
            pivot = float(load_risk_daily(c["code"])["PIVOT"].iloc[-1]) if is_kr else None
        except Exception:
            pivot = None
        rt = (lambda x, up=False: round_to_tick(x, up)) if is_kr else (lambda x, up=False: round(x, 2))
        if rule_ok:
            entry = price
            entry_rule = {"type": "limit_at_open", "trigger_price": None, "limit_price": rt(price * 1.01, True),
                          "desc": "오늘 규칙 충족 → 장 시작 후 어제 종가 +1% 이내에서 지정가 매수"}
        else:
            trig = pivot if pivot and price < pivot <= price * 1.10 else price * 1.005
            entry = rt(trig, True)
        stop = max(float(c["stop_loss"]), entry * (1 - C.MAX_STOP_PCT))
        stop = rt(stop)
        fmt = (lambda p: f"{int(round(p)):,}원") if is_kr else (lambda p: f"${p:,.2f}")
        if not rule_ok:
            entry_rule = {"type": "breakout", "trigger_price": entry, "limit_price": rt(entry * 1.03, True),
                          "volume_ratio_min": 1.5,
                          "desc": f"{fmt(entry)} 위로 돌파하고 거래량이 평소 1.5배 이상일 때만 매수 (돌파가 +3% 넘게 뛰면 추격 금지)"}
        target1 = rt(entry + C.TARGET1_R * (entry - stop), True)
        entry_krw, stop_krw = (entry, stop) if is_kr else (entry * fx, stop * fx)
        sp = size_with_stop(eq, port_ref["cash"], entry_krw, stop_krw, risk_regime.risk_mult, open_risk)
        qty = int(sp.qty) if sp else 0
        if mkt["ok"] and not block and qty <= 0:
            block.append(f"수량 0 ({sp.binding if sp else '-'})")
        why3 = [f"스캐너 {c['signal']} · 추세 {c['quant_score']}점 · VCP {c['vcp_score']}점 · 손익비 {c['rr']}배",
                (f"가상 미래 100개 중 {s.get('_bought', 0):.0f}번 사고, 산 경우 {b_win:.0f}% 이익 (보통 {s.get('_b_med', 0):+.1f}%)"
                 if b_win is not None else f"오늘 규칙 판정: {s.get('오늘 규칙 판정', '-')}"),
                (f"AI 심사 {a['verdict']}: {a['reason']}" if a else
                 f"과거 3년: 규칙 {s.get('과거 3년: 규칙', '-')} / 그냥 보유 {s.get('과거 3년: 그냥 보유', '-')}")]
        order = {
            "name": c["name"], "ticker": c["code"], "market": "KR" if is_kr else "US",
            "currency": "KRW" if is_kr else "USD", "strategy": "swing_breakout", "style": style,
            "entry": entry_rule, "entry_price": entry, "last_price": round(price, 4),
            "stop": stop, "hard_stop": rt(min(stop, entry * (1 - C.HARD_STOP_PCT))),
            "target1": target1, "target_final": max(target1, round(float(c["take_profit"]), 4)),
            "qty": qty, "risk_amount_krw": round(qty * max(entry_krw - stop_krw, 0)),
            "size_binding": sp.binding if sp else "",
            "exit_rules": {"target1_sell_fraction": C.TARGET1_SELL_FRACTION, "move_stop_to_breakeven_after_target1": True,
                           "trail_atr_mult": C.TRAIL_ATR_MULT, "timeout_days": C.TIMEOUT_DAYS, "timeout_min_r": C.TIMEOUT_MIN_R,
                           "exit_if_market_red": True},
            "valid_until": tday.replace(hour=15, minute=20).isoformat() if is_kr
                           else (tday + timedelta(days=1)).replace(hour=5, minute=50).isoformat(),
            "reasons": why3, "ai_verdict": a.get("verdict", "SKIPPED"), "blocked_by": block,
        }
        if mkt["ok"] and not block and len(picks) < max_picks:
            picks.append(order)
        else:
            watch.append(order)
    if mkt["ok"] and not picks:
        if not cands:
            reasons_wait.append("스캐너를 통과한 후보가 없어요")
        else:
            top = watch[0] if watch else None
            reasons_wait.append("후보는 있었지만 모두 조건을 못 넘었어요" + (f" (예: {top['name']} — {', '.join(top['blocked_by'][:2])})" if top else ""))
    plan = {
        "schema": "daily_plan.v1", "created_at": kst.isoformat(), "trade_date": tday.date().isoformat(),
        "account": st.session_state.get("account_name", "기본"),
        "decision": "ENTER" if picks else "WAIT", "wait_reasons": [] if picks else reasons_wait,
        "market": {k: mkt[k] for k in ("macro_state", "zone", "score", "risk_mult", "breaker", "usdkrw")},
        "settings": {"style": style, "max_picks": max_picks, "fx_used": fx},
        "orders": picks, "watchlist": watch[:6],
    }
    return plan


def op_plan_dir(acct):
    return safety.account_dir(acct) / "plans"


def op_save_plan(plan, acct):
    d = op_plan_dir(acct)
    d.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(plan, ensure_ascii=False, indent=1, default=str)
    f = d / f"plan_{plan['trade_date']}.json"
    for path in (f, d / "latest_plan.json"):
        tmp = path.with_suffix(".tmp")
        tmp.write_text(txt, encoding="utf-8")
        tmp.replace(path)
    return f


def op_plan_to_discord(plan):
    if plan["decision"] == "ENTER":
        lines = [f"**오늘 들어갈 종목 {len(plan['orders'])}개**"]
        fields = []
        for o in plan["orders"]:
            cur = "원" if o["currency"] == "KRW" else "$"
            f = (lambda p: f"{p:,.0f}원") if cur == "원" else (lambda p: f"${p:,.2f}")
            fields.append((f"{o['name']} ({o['ticker']})",
                           f"진입: {o['entry']['desc']}\n손절 {f(o['stop'])} · 목표 {f(o['target1'])}\n수량 {o['qty']:,}주\n" + "\n".join("• " + r for r in o["reasons"][:3])))
        title, color = "☀️ 오늘의 작전: 매수 계획", 0xE5484D
    else:
        lines = ["**오늘은 관망해요.**"] + [f"• {r}" for r in plan["wait_reasons"][:4]]
        fields = [(f"👀 지켜볼 종목 · {o['name']}", ", ".join(o["blocked_by"][:2]) or "-") for o in plan["watchlist"][:3]]
        title, color = "☀️ 오늘의 작전: 관망", 0x8B96A3
    m = plan["market"]
    lines.append(f"시장: {m['macro_state']} · 국면 {m['zone']}({m['score']}) · 서킷 {m['breaker']}")
    return notify_discord(title, lines, color, fields, wait=True)


def render_today_ops():
    op = st.session_state.setdefault("op", {})
    st.markdown("## ☀️ 오늘의 작전")
    st.markdown(f"<div style='padding:10px 14px;border-radius:10px;background:#171C24;font-size:15px'>{op_clock_text()}</div>",
                unsafe_allow_html=True)
    st.caption("아침에 이 화면 하나로 끝내요: ① 시장 → ② 후보 찾기 → ③ 시뮬레이션 → ④ AI 토론 → ⑤ 오늘 살 종목 또는 관망. 모의 계좌 기준이에요.")

    with st.expander("⚙️ 설정 (처음엔 그대로 두셔도 돼요)", expanded=False):
        c1, c2 = st.columns(2)
        scopes = c1.multiselect("② VCP 스캐너 결과가 없을 때 어디서 찾을까요?", list(OP_SCOPES), default=list(OP_SCOPES)[1:3], key="op_scopes",
                                help="먼저 '🎯 VCP 포착 스캐너'에서 걸러진 종목을 쓰고, 거기서 쓸 만한 게 없으면 여기서 골라요.")
        style = c2.radio("매매 스타일", list(BT_PRESETS), horizontal=True, key="op_style")
        c3, c4, c5 = st.columns(3)
        top_n = c3.slider("③ 시뮬레이션할 후보 수", 3, 8, 5, key="op_topn", help="많을수록 오래 걸려요 (1개에 약 5초)")
        n_ai = c4.slider("④ AI 토론할 후보 수", 0, 3, 2, key="op_nai", help="OpenAI 비용이 들어서 상위 2~3개만 해요. 0이면 끔")
        max_picks = c5.slider("⑤ 하루 최대 매수 종목", 1, 3, 2, key="op_picks")
        rr_label = st.select_slider("초록불 기준 (수익이 손실의 몇 배 이상)", ["1.2배", "1.5배", "2.0배"], value="1.5배", key="op_rr")
    scopes = st.session_state.get("op_scopes", list(OP_SCOPES)[1:3])
    style = st.session_state.get("op_style", list(BT_PRESETS)[0])
    top_n, n_ai, max_picks = st.session_state.get("op_topn", 5), st.session_state.get("op_nai", 2), st.session_state.get("op_picks", 2)
    target_rr = float(st.session_state.get("op_rr", "1.5배").rstrip("배"))

    done = [k in op for k in ("market", "scan", "sim", "ai", "plan")]
    bar = st.progress(sum(done) / 5, text=f"진행률 {sum(done)}/5 단계 완료")

    run_all = st.button("🚀 전체 실행 (①~⑤ 한 번에 · 약 1~2분)", type="primary", use_container_width=True)
    bcols = st.columns(5)
    clicked = None
    for i, lab in enumerate(OP_STEPS):
        can = i == 0 or done[i - 1]
        if bcols[i].button(("✅ " if done[i] else "▶️ ") + lab, key=f"op_btn_{i}", use_container_width=True, disabled=not can):
            clicked = i

    def prog(step_i):
        def _p(k, n, text):
            frac = (step_i + min(1.0, k / max(n, 1))) / 5
            bar.progress(min(frac, 1.0), text=f"{OP_STEPS[step_i]} · {text}")
        return _p

    steps = list(range(5)) if run_all else ([clicked] if clicked is not None else [])
    for i in steps:
        for k in ("market", "scan", "sim", "ai", "plan")[i + 1:]:     # 앞 단계를 다시 돌리면 뒤 단계 결과는 지움
            op.pop(k, None)
        op.pop("saved", None)
        try:
            if i == 0:
                prog(0)(1, 2, "시장 확인 중")
                op["market"] = op_step_market()
            elif i == 1:
                # v2.19: ① VCP 포착 스캐너 결과에서 먼저 → ② 쓸 만한 게 없으면 설정한 범위(거래대금·시총 상위 30 등)에서
                vcp_uni = op_vcp_universe()
                sc_res = None
                if vcp_uni:
                    sc_res = op_step_scan(vcp_uni, target_rr, prog(1))
                    if any(r["signal"] != "🔴 빨간불" for r in sc_res["rows"]):
                        sc_res["source"] = f"🎯 VCP 포착 스캐너 결과 {len(vcp_uni)}개에서 찾았어요"
                    else:
                        sc_res = None
                if sc_res is None:
                    uni = op_universe(scopes)
                    if not uni:
                        st.warning("후보를 찾을 범위가 비어 있어요. 설정에서 범위를 고르거나 ⭐ 즐겨찾기를 추가해 주세요.")
                        break
                    sc_res = op_step_scan(uni, target_rr, prog(1))
                    sc_res["source"] = (("VCP 스캐너 종목이 오늘 조건을 못 넘어서 " if vcp_uni else "VCP 스캐너를 아직 안 돌려서 ")
                                        + "→ " + ", ".join(scopes) + "에서 찾았어요")
                op["scan"] = sc_res
                op["scan"]["scopes"] = scopes
            elif i == 2:
                rows = op["scan"]["rows"]
                cands = [r for r in rows if r["signal"] != "🔴 빨간불"][:top_n] or rows[:min(3, top_n)]
                op["sim"] = op_step_sim(cands, style, prog(2))
                op["sim"]["cands"] = [c["code"] for c in cands]
            elif i == 3:
                cands = [r for r in op["scan"]["rows"] if r["code"] in op["sim"]["by"]]
                order = {c: k for k, c in enumerate(r["_code"] for r in op["sim"]["rows"])}
                cands.sort(key=lambda r: order.get(r["code"], 99))
                op["ai"] = op_step_ai(cands, op["sim"]["by"], op["market"], n_ai, prog(3))
            elif i == 4:
                prog(4)(1, 2, "최종 판정 중")
                op["plan"] = op_step_final(op["market"], op["scan"], op["sim"], op["ai"], style, max_picks)
                op.pop("saved", None)
        except KeyError:
            st.warning("앞 단계를 먼저 실행해 주세요.")
            break
        except Exception as e:
            st.error(f"{OP_STEPS[i]} 단계에서 오류: {type(e).__name__} {str(e)[:120]}")
            break
    if steps:
        done = [k in op for k in ("market", "scan", "sim", "ai", "plan")]
        bar.progress(sum(done) / 5, text=f"진행률 {sum(done)}/5 단계 완료")

    # ── ⑤ 최종 판정 카드 (맨 위에) ──
    plan = op.get("plan")
    if plan:
        if plan["decision"] == "ENTER":
            st.markdown(f"### 🎯 오늘 들어갈 종목 {len(plan['orders'])}개")
            for o in plan["orders"]:
                f = (lambda p: f"{p:,.0f}원") if o["currency"] == "KRW" else (lambda p: f"${p:,.2f}")
                st.markdown(
                    f"<div style='padding:16px 18px;border-radius:12px;background:#12301F;border:1px solid #2E7D4F;margin-bottom:10px'>"
                    f"<div style='font-size:20px;font-weight:800'>{o['name']} <span style='font-size:13px;color:#9FB3A8'>{o['ticker']}</span></div>"
                    f"<div style='margin:8px 0;font-size:15px;line-height:1.7'>" + "<br>".join("✔️ " + r for r in o["reasons"]) + "</div>"
                    f"<div style='display:grid;grid-template-columns:repeat(4,1fr);gap:8px;font-size:14px'>"
                    f"<div><div style='color:#9FB3A8;font-size:12px'>진입</div><b>{f(o['entry_price'])}</b></div>"
                    f"<div><div style='color:#9FB3A8;font-size:12px'>손절</div><b style='color:#6FA8FF'>{f(o['stop'])}</b></div>"
                    f"<div><div style='color:#9FB3A8;font-size:12px'>1차 목표 (2R)</div><b style='color:#FF6B6B'>{f(o['target1'])}</b></div>"
                    f"<div><div style='color:#9FB3A8;font-size:12px'>권장 수량</div><b>{o['qty']:,}주</b></div></div>"
                    f"<div style='margin-top:8px;font-size:13px;color:#C9D4CE'>📌 {o['entry']['desc']}</div></div>",
                    unsafe_allow_html=True)
        else:
            st.markdown(
                "<div style='padding:16px 18px;border-radius:12px;background:#22262E;border:1px solid #3A414D'>"
                "<div style='font-size:20px;font-weight:800'>😌 오늘은 관망해요</div>"
                "<div style='margin-top:8px;font-size:15px;line-height:1.7'>" + "<br>".join("• " + r for r in plan["wait_reasons"]) +
                "</div><div style='margin-top:8px;font-size:13px;color:#AAB4C0'>현금을 지키는 것도 작전이에요. 아래 '지켜볼 종목'만 체크해 두세요.</div></div>",
                unsafe_allow_html=True)
        if plan["watchlist"]:
            with st.expander(f"👀 지켜볼 종목 {len(plan['watchlist'])}개 (왜 오늘은 안 사는지)"):
                for o in plan["watchlist"]:
                    st.markdown(f"- **{o['name']}**: {', '.join(o['blocked_by']) or '하루 최대 종목 수 초과'}")
        s1, s2 = st.columns(2)
        if s1.button("💾 오늘의 작전 계획 저장", type="primary", use_container_width=True):
            try:
                op["saved"] = str(op_save_plan(plan, _acct))
            except Exception as e:
                st.error(f"저장 실패: {e}")
        if s2.button("📨 디스코드로 작전 계획 보내기", use_container_width=True):
            r = op_plan_to_discord(plan)
            (st.success if r and r[0] else st.warning)("디스코드로 보냈어요" if r and r[0] else f"디스코드 전송 실패: {(r or (0, '-'))[1]}")
        if op.get("saved"):
            st.success(f"저장했어요 → `{op['saved']}` (자동매매 엔진이 읽을 파일: latest_plan.json)")
        with st.expander("🤖 자동매매 엔진이 읽을 계획 파일 (JSON) 미리보기"):
            st.json(plan, expanded=False)
        st.markdown("---")

    # ── ①~④ 단계별 결과 (짧게) ──
    if "market" in op:
        m = op["market"]
        with st.expander(f"{'✅' if m['ok'] else '⛔'} ① 시장 상태: {m['macro_badge']} · 국면 {m['zone']} · 서킷브레이커 {m['breaker']}", expanded=not plan):
            st.markdown(f"- 매크로: {m['macro_desc']}")
            st.markdown(f"- 시장 국면: **{m['zone']}** ({m['score']}점) · 새로 살 때 위험 {m['risk_mult']:.0%}만 사용" +
                        (f" — {'; '.join(m['regime_reasons'])}" if m['regime_reasons'] else ""))
            st.markdown(f"- 서킷브레이커: **{m['breaker']}**" + (f" — {'; '.join(m['breaker_reasons'])}" if m['breaker_reasons'] else ""))
            st.markdown("**→ 오늘 새로 사도 돼요**" if m["ok"] else "**→ 오늘은 새로 사면 안 돼요:** " + "; ".join(m["why"]))
    if "scan" in op:
        sc = op["scan"]
        g = sum(1 for r in sc["rows"] if r["signal"] == "🟢 초록불")
        y = sum(1 for r in sc["rows"] if r["signal"] == "🟡 노란불")
        with st.expander(f"✅ ② 스캐너: {sc['n']}개 중 🟢 {g}개 · 🟡 {y}개", expanded=False):
            if sc.get("source"):
                st.caption("어디서 찾았나: " + sc["source"])
            if sc["rows"]:
                st.dataframe(pd.DataFrame([{"신호": r["signal"], "종목": r["name"], "추세": r["quant_score"], "VCP": r["vcp_score"],
                                            "손익비": r["rr"], "거래량%": r["vol_ratio"]} for r in sc["rows"][:15]]),
                             hide_index=True, use_container_width=True)
            if sc["failed"]:
                st.caption(f"⚠️ 시세를 못 받은 종목 {len(sc['failed'])}개: {', '.join(sc['failed'][:8])}")
    if "sim" in op:
        with st.expander(f"✅ ③ 후보 {len(op['sim']['rows'])}개 시뮬레이션 (가상 미래 100개 + 과거 3년)", expanded=False):
            cols = ["종목", "오늘 규칙 판정", "가상 미래 100개 중 산 횟수", "산 경우 이긴 비율", "산 경우 보통 결과", "과거 3년: 규칙", "과거 3년: 그냥 보유"]
            st.dataframe(pd.DataFrame([{k: r.get(k, "-") for k in cols} for r in op["sim"]["rows"]]), hide_index=True, use_container_width=True)
            st.caption("'산 횟수'가 적으면 규칙이 거의 안 샀다는 뜻이고, 안 산 경우는 0%(현금 보유)예요.")
    if "ai" in op:
        a = op["ai"]
        with st.expander(f"✅ ④ AI 토론 {len(a['res'])}개" + (f" · {a['skipped']}" if a["skipped"] else ""), expanded=False):
            if a["skipped"]:
                st.info(a["skipped"])
            names = {r["code"]: r["name"] for r in op.get("scan", {}).get("rows", [])}
            for code, r in a["res"].items():
                icon = {"PASS": "✅", "CAUTION": "⚠️", "VETO": "🚫"}.get(r["verdict"], "❔")
                st.markdown(f"**{icon} {names.get(code, code)} — {r['verdict']}**: {r['reason']}")
                if r["bull"]:
                    st.caption(f"🐂 강세: {r['bull'][:300]}")
                    st.caption(f"🐻 약세: {r['bear'][:300]}")
    if not op:
        st.info("👆 위의 **🚀 전체 실행**을 누르면 1~2분 안에 오늘 살 종목(또는 관망)을 알려 드려요. 한 단계씩 보고 싶으면 아래 ①~⑤ 버튼을 차례로 누르세요.")


# ==========================================
# 6. 메인 화면 분기
# ==========================================
def show_risk_banner():
    for lvl, msg in risk_exit_msgs:
        getattr(st, lvl)(msg)
    zone_icon = {"GREEN": "🟢", "YELLOW": "🟡", "ORANGE": "🟠", "RED": "🔴", "UNKNOWN": "⚪"}[risk_regime.zone]
    brk_icon = {"OK": "✅", "BLOCKED": "⛔", "HALTED": "⏸️"}[risk_breaker.status]
    st.caption(
        f"🛡️ 안전장치 | 시장 위험 {zone_icon} {risk_regime.zone} "
        f"({'?' if risk_regime.score is None else risk_regime.score}점, 신규 위험 {risk_regime.risk_mult:.0%}) | "
        f"서킷브레이커 {brk_icon} {risk_breaker.status}"
        + (f" — {'; '.join(risk_breaker.reasons)}" if risk_breaker.reasons else "")
        + f" | 총 오픈 리스크 {risk_open_risk / risk_equity:.1%} / 6%" if risk_equity > 0 else "")

# ==========================================
# 5-14. v2.24 보유 vs 갈아타기 (1~3개월 스윙, 계산은 swap.py)
# ==========================================
@st.cache_data(ttl=1800, show_spinner=False)
def _sw_daily(code):
    df, _src = bt_load_daily(code, 5)
    return df


def _sw_step(num, text):
    st.markdown(f"<div style='font-size:16px;font-weight:700;margin:10px 0 4px'>"
                f"<span style='display:inline-block;width:26px;height:26px;border-radius:13px;background:#F5C451;color:#111;"
                f"text-align:center;line-height:26px;margin-right:8px'>{num}</span>{text}</div>", unsafe_allow_html=True)


# ------------------------------------------
# [화면] v2.25 ⚙️ 내 매매기준 — 계좌마다 매매 규칙을 다르게
# ------------------------------------------
def _rule_to_ui(spec, v):
    unit = spec[3]
    if unit == "list":
        return ", ".join(v or [])
    return round(v * 100, 2) if unit == "%" else v


def _rule_from_ui(spec, v):
    return v / 100 if spec[3] == "%" else v


def _rule_text(spec, v):
    unit = spec[3]
    if unit == "bool":
        return "켬" if v else "끔"
    if unit == "list":
        return ", ".join(v) if v else "없음"
    if unit == "%":
        return f"{v * 100:g}%"
    return f"{v:g}{unit}"


def render_my_rules_page():
    st.subheader("⚙️ 내 매매기준")
    st.caption(f"계좌 **'{_acct}'** 전용 규칙이에요. 친구마다 다르게 정하면, 같은 앱을 써도 서로 다른 종목을 "
               "다른 때에 사고팔게 돼요. 처음엔 위의 3가지 중 하나만 골라도 충분해요.")
    saved = safety.load_user_rules(_acct)
    pfx = f"rule_{_acct}_"
    for s in USER_RULE_SPECS:          # 처음 열 때(또는 다른 메뉴 다녀온 뒤) 저장된 값으로 화면 채움
        if pfx + s[0] not in st.session_state:
            st.session_state[pfx + s[0]] = _rule_to_ui(s, saved[s[0]])

    st.markdown("**① 스타일 고르기** (누르면 아래 값이 바뀌어요. 아직 저장 전이에요)")
    cols = st.columns(len(USER_RULE_PRESETS))
    for col, (pname, pv) in zip(cols, USER_RULE_PRESETS.items()):
        if col.button(pname, use_container_width=True, key=f"preset_{pname}"):
            for s in USER_RULE_SPECS:
                if s[0] in pv:
                    st.session_state[pfx + s[0]] = _rule_to_ui(s, pv[s[0]])
            st.rerun()

    st.markdown("**② 하나씩 바꾸기** (궁금하면 ❔에 마우스를 올려 보세요)")
    groups = []
    for s in USER_RULE_SPECS:
        if s[1] not in groups:
            groups.append(s[1])
    for g in groups:
        with st.expander(g, expanded=(g == groups[0])):
            for s in [x for x in USER_RULE_SPECS if x[1] == g]:
                key, _g, label, unit, dft, lo, hi, step, hlp = s
                k = pfx + key
                dft_txt = _rule_text(s, dft)
                if unit == "bool":
                    st.toggle(label, key=k, help=f"{hlp} (기본: {dft_txt})")
                elif unit == "list":
                    st.text_input(label, key=k, help=f"{hlp} (기본: 없음)", placeholder="예: 005930, 000660")
                elif isinstance(dft, int):
                    st.slider(f"{label} ({unit})", int(lo), int(hi), step=int(step), key=k,
                              help=f"{hlp} (기본: {dft_txt})")
                else:
                    ui_lo, ui_hi, ui_step = _rule_to_ui(s, lo), _rule_to_ui(s, hi), _rule_to_ui(s, step)
                    st.slider(f"{label} ({unit})", float(ui_lo), float(ui_hi), step=float(ui_step), key=k,
                              format="%.1f" if ui_step < 1 else "%.0f", help=f"{hlp} (기본: {dft_txt})")

    new = {}
    for s in USER_RULE_SPECS:
        v = st.session_state.get(pfx + s[0])
        new[s[0]] = v if s[3] in ("bool", "list") else _rule_from_ui(s, v)
    new = safety.clean_user_rules(new)

    diff = [s for s in USER_RULE_SPECS if new[s[0]] != USER_RULE_DEFAULTS[s[0]]]
    unsaved = new != saved
    st.markdown("**③ 저장하기**")
    if diff:
        st.dataframe(pd.DataFrame([{"항목": s[2], "기본": _rule_text(s, USER_RULE_DEFAULTS[s[0]]),
                                    "내 값": _rule_text(s, new[s[0]])} for s in diff]),
                     hide_index=True, use_container_width=True)
    else:
        st.info("지금은 전부 기본값이에요.")
    if new["max_weight"] * 100 > (1 - new["min_cash"]) * 100:
        st.warning("한 종목 최대 비중이 투자 가능한 돈(현금 남기고 남은 돈)보다 커요. 실제로는 남은 돈만큼만 사요.")
    if new["hard_stop"] < 0.05:
        st.warning("칼손절이 5%보다 좁으면 손절폭이 넓은 종목은 거의 못 사요.")
    b1, b2 = st.columns(2)
    if b1.button("💾 저장", type="primary", use_container_width=True, disabled=not unsaved):
        try:
            safety.save_user_rules(_acct, new)
            safety.set_user_rules(new, this_thread_only=True)
            st.success("저장했어요! 앱은 바로, 엔진은 다음 시작(평일 아침 자동 시작)부터 이 기준을 써요.")
            unsaved = False
        except Exception as e:
            st.error(f"저장 실패: {e}")
    if b2.button("↩️ 기본값으로 되돌리기", use_container_width=True):
        for s in USER_RULE_SPECS:
            st.session_state[pfx + s[0]] = _rule_to_ui(s, USER_RULE_DEFAULTS[s[0]])
        st.rerun()
    if unsaved:
        st.caption("⚠️ 바꾼 값이 아직 저장 안 됐어요.")
    st.caption("ℹ️ 지금 켜져 있는 엔진은 아침에 읽은 기준을 그대로 써요. 바로 적용하려면 엔진을 껐다 켜면 돼요. "
               f"저장 위치: app_data/accounts/{_acct}/my_rules.json")


def render_swap_page():
    # ── v2.24 보유 vs 갈아타기: 1~3개월 스윙. 같은 가상 미래 위에서 '계속 보유'와 '지금 팔고 후보 매수'를 비교 ──
    import swap as swap_lab
    from types import SimpleNamespace as _NS
    st.subheader("🔄 보유 vs 갈아타기 (1~3개월 스윙)")
    st.caption("지금 들고 있는 종목을 **계속 들고 있을 때**와 **지금 팔고 다른 종목으로 갈아탈 때**를 "
               "같은 가상 미래 2,000개 위에서 나란히 굴려 비교해요. 수수료(0.015%×2)·한국 매도세(0.20%)·체결 미끄러짐(0.1%×2)을 모두 빼요. "
               "버튼은 **모의 계좌**에서만 사고팔아요 (실제 돈 주문 없음).")

    def _sw_log(entry):
        f = safety.account_dir(_acct) / "swap_log.json"
        try:
            log = json.loads(f.read_text(encoding="utf-8")) if f.exists() else []
        except Exception:
            log = []
        log.append(entry)
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps(log[-300:], ensure_ascii=False, indent=1, default=str), encoding="utf-8")

    # ① 보유 종목
    sw_holds = [(n, h) for n, h in port_ref["holdings"].items() if h.get("qty", 0) > 0 and h.get("ticker")]
    if not sw_holds:
        st.info("모의 계좌에 들고 있는 종목이 없어요. 갈아탈 '지금 종목'이 있어야 비교할 수 있어요.")
        return
    _sw_step(1, "지금 들고 있는 종목")
    sw_hold_name = st.selectbox("보유 종목", [n for n, _ in sw_holds], key="sw_hold", label_visibility="collapsed",
                                format_func=lambda n: f"{n} · {port_ref['holdings'][n]['qty']:,}주 · 평단 {port_ref['holdings'][n]['avg_price']:,.0f}")
    sw_h = port_ref["holdings"][sw_hold_name]

    # ② 갈아탈 후보: 스캐너 결과 + 오늘의 작전 후보 + 지수 ETF(기준선) + 직접 입력
    _sw_step(2, "갈아탈 후보")
    cand_pool = {}
    for n, code in scan_items_from_state():
        cand_pool.setdefault(code, (n, "🎯 스캐너"))
    try:
        _lp = json.loads((op_plan_dir(_acct) / "latest_plan.json").read_text(encoding="utf-8"))
        for o in (_lp.get("orders") or []) + (_lp.get("watchlist") or []):
            if o.get("ticker"):
                cand_pool.setdefault(o["ticker"], (o.get("name", o["ticker"]), "☀️ 오늘의 작전"))
    except Exception:
        pass
    cand_pool.setdefault("069500.KS", ("KODEX 200 (코스피 지수 ETF)", "📏 기준선"))
    cand_pool.pop(sw_h["ticker"], None)
    held_codes = {h.get("ticker") for _, h in sw_holds}
    opts = list(cand_pool.keys())
    default = [c for c in opts if cand_pool[c][1] != "📏 기준선"][:5] + ["069500.KS"]
    sw_cands = st.multiselect("후보", opts, default=default, key="sw_cands", label_visibility="collapsed",
                              format_func=lambda c: f"{cand_pool[c][1]} · {cand_pool[c][0]}" + (" (이미 보유)" if c in held_codes else ""))
    sw_extra = st.text_input("직접 추가 (쉼표로 여러 개: 종목명 또는 6자리 코드)", key="sw_extra", placeholder="예: SK하이닉스, 005380")
    for t in [x.strip() for x in (sw_extra or "").split(",") if x.strip()]:
        code, nm = resolve_ticker(t)
        if code and code not in sw_cands and code != sw_h["ticker"]:
            cand_pool[code] = (nm or code, "✍️ 직접")
            sw_cands.append(code)
    if not scan_items_from_state():
        st.caption("💡 '🎯 오늘의 스윙·VCP 포착 스캐너'를 먼저 돌리면 그 결과가 여기 후보로 자동으로 들어와요.")

    # ③ 기간 · 정직 보정
    c1, c2 = st.columns([1, 1.6], gap="large")
    with c1:
        _sw_step(3, "얼마나 들고 갈까")
        sw_hz = st.radio("기간", [21, 42, 63], index=2, horizontal=True, key="sw_hz", label_visibility="collapsed",
                         format_func=lambda d: {21: "1개월", 42: "2개월", 63: "3개월"}[d])
    with c2:
        _sw_step(4, "종목의 과거 상승세를 얼마나 믿을까")
        sw_trust_lbl = st.radio("믿는 정도", ["정직하게 25% (추천)", "반반 50%", "과거 그대로 100% (과장 주의)"],
                                horizontal=True, key="sw_trust", label_visibility="collapsed",
                                help="과거 5년 많이 오른 종목이 앞으로도 똑같이 오른다고 보면 결과가 크게 부풀어요 "
                                     "(우리 검증에서 강세주 로테이션은 생존편향으로 부풀었어요). 25%는 종목 자기 추세는 1/4만 믿고 나머지는 시장 평균으로 봐요.")
    sw_trust = {"정직하게 25% (추천)": 0.25, "반반 50%": 0.5}.get(sw_trust_lbl, 1.0)

    if st.button(f"🔄 {sw_hold_name} 계속 보유 vs 후보 {len(sw_cands)}개로 갈아타기 비교하기", type="primary",
                 use_container_width=True, disabled=not sw_cands):
        rows, details = [], {}
        prog = st.progress(0.0, text="시세 불러오는 중...")
        try:
            h_df = _sw_daily(sw_h["ticker"])
        except Exception as e:
            st.error(f"{sw_hold_name} 시세를 불러오지 못했어요: {e}")
            return
        try:
            idx_df = _sw_daily("^KS11" if safety.is_kr(sw_h["ticker"]) else "^IXIC")
        except Exception:
            idx_df = None
        h_now = float(risk_prices.get(sw_hold_name) or h_df["Close"].iloc[-1])
        h_plan = sw_h.get("plan") or {}
        h_stop = float(sw_h.get("sl") or h_plan.get("stop") or sw_h["avg_price"] * (1 - safety.C.HARD_STOP_PCT))
        h_hard = float(h_plan.get("hard_stop") or min(h_stop, sw_h["avg_price"] * (1 - safety.C.HARD_STOP_PCT)))
        hold_leg = swap_lab.Leg(h_df, h_stop, h_hard, safety.is_kr(sw_h["ticker"]), new_buy=False)
        for i, code in enumerate(sw_cands):
            nm = cand_pool.get(code, (code, ""))[0]
            prog.progress((i + 0.5) / len(sw_cands), text=f"{nm} 가상 미래 2,000개 굴리는 중...")
            try:
                k_df = _sw_daily(code)
                k_px = float(k_df["Close"].iloc[-1])
                k_stop = round_to_tick(swap_lab.candidate_stop(k_df)) if safety.is_kr(code) else swap_lab.candidate_stop(k_df)
                k_hard = min(k_stop, k_px * (1 - safety.C.HARD_STOP_PCT))
                res = swap_lab.simulate_swap(hold_leg, swap_lab.Leg(k_df, k_stop, k_hard, safety.is_kr(code), new_buy=True),
                                             idx_df, sw_hz, sw_trust)
            except Exception as e:
                rows.append({"후보": nm, "판정": "⚠️ 계산 못함", "_code": code, "_err": str(e)[:80]})
                continue
            if not res:
                rows.append({"후보": nm, "판정": "⚠️ 데이터 부족", "_code": code})
                continue
            v, why = swap_lab.verdict(res)
            details[code] = {"res": res, "why": why, "name": nm, "px": k_px, "stop": k_stop, "hard": k_hard, "v": v}
            rows.append({"후보": nm, "판정": "🔁 갈아타기" if v == "SWITCH" else "🟢 잔류",
                         "기대값 차이": res["diff"]["mean"], "보통 차이": res["diff"]["med"],
                         "갈아탄 쪽 이긴 미래": res["diff"]["win"],
                         "후보 기대": res["switch"]["mean"], "후보 나쁜경우": res["switch"]["p10"],
                         "후보 손절됨": res["switch"]["stopped"], "_code": code})
        prog.empty()
        st.session_state.sw_result = {"hold": sw_hold_name, "hz": sw_hz, "trust": sw_trust, "rows": rows,
                                      "details": details, "h_now": h_now, "h_stop": h_stop, "time": datetime.now()}

    swr = st.session_state.get("sw_result")
    if swr and swr["hold"] == sw_hold_name:
        st.markdown("---")
        good = [r for r in swr["rows"] if "기대값 차이" in r]
        good.sort(key=lambda r: r["기대값 차이"], reverse=True)
        any_d = next(iter(swr["details"].values()), None)
        if any_d:
            hres = any_d["res"]["hold"]
            months = {21: "1개월", 42: "2개월", 63: "3개월"}[swr["hz"]]
            st.markdown(f"#### 🧺 {swr['hold']} 계속 들고 가면 ({months} 뒤, 가상 미래 2,000개)")
            m1, m2, m3, m4 = st.columns(4)
            m1.metric("기대값 (평균)", f"{hres['mean']:+.1f}%")
            m2.metric("보통 (중간값)", f"{hres['med']:+.1f}%")
            m3.metric("나쁜 경우 (하위 10%)", f"{hres['p10']:+.1f}%")
            m4.metric("손절선에 걸리는 미래", f"{hres['stopped']:.0f}%", f"손절선 {swr['h_stop']:,.0f}", delta_color="off")
            if any_d["res"].get("weak"):
                st.warning("📉 지금 지수가 50일선 아래(약세장)예요. 우리 5년 검증에서 약세장에 새로 산 강한 종목은 60일 평균 -3.5% "
                           "(코스피 -1.0%)였어요. 그래서 **새로 사는 후보에 감점**을 주고, 갈아타기 기준도 2배로 높였어요.")
        if good:
            best = good[0]
            bd = swr["details"][best["_code"]]
            st.markdown("#### 🏁 후보별 비교 (기대값 차이 큰 순)")
            tbl = pd.DataFrame([{k: v for k, v in r.items() if not k.startswith("_")} for r in good])
            for k in ["기대값 차이", "보통 차이"]:
                tbl[k] = tbl[k].map(lambda x: f"{x:+.1f}%p")
            for k in ["후보 기대", "후보 나쁜경우"]:
                tbl[k] = tbl[k].map(lambda x: f"{x:+.1f}%")
            for k in ["갈아탄 쪽 이긴 미래", "후보 손절됨"]:
                tbl[k] = tbl[k].map(lambda x: f"{x:.0f}%")
            st.dataframe(tbl, hide_index=True, use_container_width=True)
            st.caption(f"'기대값 차이' = 갈아탔을 때 평균 − 계속 보유 평균 (갈아타는 비용 약 {bd['res']['switch_cost']:.2f}% 이미 뺌). "
                       f"갈아타기 판정은 한 달당 +1%p 넘는 우위 + 절반 넘는 미래에서 손해 아님 + 나쁜 경우가 크게 나쁘지 않을 때만 나와요.")
            bad = [r for r in swr["rows"] if "기대값 차이" not in r]
            if bad:
                st.caption("계산 못한 후보: " + ", ".join(f"{r['후보']}({r['판정']})" for r in bad))

            # 가장 좋은 후보 상세
            res = bd["res"]
            is_sw = bd["v"] == "SWITCH"
            box = "#3A1E22" if is_sw else "#16281E"
            head = (f"🔁 <b>{bd['name']}</b>(으)로 갈아타는 쪽이 조금 더 유리해 보여요" if is_sw
                    else f"🟢 <b>{swr['hold']} 잔류</b>가 낫거나 차이가 비용·오차 안이에요")
            st.markdown(f"<div style='padding:16px 20px;border-radius:12px;background:{box};font-size:17px;line-height:1.7'>"
                        f"{head}<br><span style='font-size:14px'>가장 나은 후보: {bd['name']} · 기대값 차이 <b>{res['diff']['mean']:+.1f}%p</b>, "
                        f"보통 {res['diff']['med']:+.1f}%p, 갈아탄 쪽이 이긴 미래 {res['diff']['win']:.0f}%</span></div>",
                        unsafe_allow_html=True)
            for w in bd["why"]:
                st.caption(w)

            xs = res["dates"]
            fig_s = go.Figure()
            for lbl, band, color, fill in [(f"{swr['hold']} (보유)", res["band_hold"], "#7C8796", "rgba(124,135,150,0.15)"),
                                           (f"{bd['name']} (후보)", res["band_cand"], "#F5C451", "rgba(245,196,81,0.15)")]:
                fig_s.add_trace(go.Scatter(x=xs, y=band[2], mode="lines", line=dict(width=0), showlegend=False, hoverinfo="skip"))
                fig_s.add_trace(go.Scatter(x=xs, y=band[0], mode="lines", line=dict(width=0), fill="tonexty", fillcolor=fill,
                                           name=f"{lbl} 80% 범위"))
                fig_s.add_trace(go.Scatter(x=xs, y=band[1], mode="lines", line=dict(color=color, width=3), name=f"{lbl} 보통"))
            fig_s.add_hline(y=0, line_color="#E6EDF3", line_width=1)
            fig_s.update_layout(height=340, margin=dict(l=5, r=5, t=10, b=5), yaxis_ticksuffix="%", hovermode="x unified",
                                legend=dict(orientation="h", y=1.15, x=0), yaxis_title="지금 대비 주가 (손절 전)")
            st.plotly_chart(fig_s, use_container_width=True)
            fig_h = go.Figure()
            fig_h.add_trace(go.Histogram(x=res["all_hold"], name="계속 보유", marker_color="#7C8796", opacity=0.6, nbinsx=50))
            fig_h.add_trace(go.Histogram(x=res["all_switch"], name=f"{bd['name']}(으)로 갈아타기", marker_color="#F5C451", opacity=0.7, nbinsx=50))
            fig_h.add_vline(x=0, line_color="#E6EDF3", line_width=1)
            fig_h.update_layout(barmode="overlay", height=260, margin=dict(l=5, r=5, t=10, b=5), xaxis_ticksuffix="%",
                                xaxis_title="기간 끝 결과 (손절·비용 반영, 지금 평가금액 대비)", yaxis_title="가상 미래 수",
                                legend=dict(orientation="h", y=1.15, x=0))
            st.plotly_chart(fig_h, use_container_width=True)
            dr = res["drift"]
            st.caption(f"정직 보정: 과거 5년 연 상승률 {swr['hold']} {dr['h']['own_y']:+.0f}% → {dr['h']['used_y']:+.0f}%로, "
                       f"{bd['name']} {dr['k']['own_y']:+.0f}% → {dr['k']['used_y']:+.0f}%로 낮춰 계산했어요 "
                       f"(시장 평균 연 {res['mkt_y']:+.0f}%, 과거 추세 {swr['trust']:.0%}만 반영). 데이터 {res['from']} ~ {res['to']}.")
            st.warning("⚠️ **이건 예측이 아니에요.** 과거 움직임을 섞은 가정이에요. 실적·뉴스처럼 과거에 없던 일은 없고, "
                       "1차 목표 익절·트레일링은 빼고 '손절 아니면 기간 끝까지 보유'로만 계산했어요. "
                       "우리 5년 검증에서 '강한 종목으로 계속 갈아타기'는 생존편향 때문에 실제보다 좋아 보였고, "
                       "편향을 없애면 지수 보유와 비슷하거나 못했어요. 판정이 '갈아타기'여도 차이가 작으면 잔류가 안전해요.")

            # ── 실행 (모의 계좌) ──
            st.markdown("#### 🕹️ 결정하기 (모의 계좌)")
            pick_code = st.selectbox("갈아탈 종목", [r["_code"] for r in good], key="sw_pick",
                                     format_func=lambda c: f"{swr['details'][c]['name']} · {'🔁 갈아타기' if swr['details'][c]['v'] == 'SWITCH' else '🟢 잔류 판정'} · 기대값 차이 {swr['details'][c]['res']['diff']['mean']:+.1f}%p")
            pd_ = swr["details"][pick_code]
            both_kr = safety.is_kr(sw_h["ticker"]) and safety.is_kr(pick_code)
            sell_px = float(swr["h_now"])
            keep = sw_h["qty"] * (round_to_tick(sell_px * (1 - safety.C.SLIPPAGE)) if both_kr else sell_px) * (1 - safety.C.FEE - safety.C.SELL_TAX)
            buy_px = round_to_tick(pd_["px"] * (1 + safety.C.SLIPPAGE), up=True) if both_kr else pd_["px"]
            new_qty = int(keep // (buy_px * (1 + safety.C.FEE))) if buy_px > 0 else 0
            risk_eq = safety.equity_of(port_ref, risk_prices) or 1
            st.markdown(f"- 팔 것: **{sw_hold_name} {sw_h['qty']:,}주** × 약 {sell_px:,.0f}원 → 비용 빼고 약 **{keep:,.0f}원**\n"
                        f"- 살 것: **{pd_['name']} {new_qty:,}주** × 약 {buy_px:,.0f}원 · 손절 {pd_['stop']:,.0f}원 "
                        f"(손절 시 계좌 {new_qty * max(buy_px - pd_['stop'], 0) / risk_eq:.1%} 손실)\n"
                        f"- 가격은 최근 종가 기준이에요. 모의 계좌라 그 가격에 바로 체결된 것으로 기록해요.")
            cA, cB = st.columns(2)
            if cA.button(f"🟢 {sw_hold_name} 잔류 (기록만)", use_container_width=True):
                _sw_log({"time": datetime.now().isoformat(timespec="seconds"), "action": "STAY", "hold": sw_hold_name,
                         "best": bd["name"], "diff_mean": round(res["diff"]["mean"], 2), "horizon": swr["hz"], "trust": swr["trust"]})
                notify_discord("🟢 보유 vs 갈아타기: 잔류", [f"{sw_hold_name} 계속 보유",
                               f"가장 나은 후보 {bd['name']} 기대값 차이 {res['diff']['mean']:+.1f}%p"], 0x2EA043)
                st.success("잔류로 기록했어요. (swap_log.json)")
            against = pd_["v"] != "SWITCH"
            ok_against = st.checkbox("판정은 '잔류'지만 그래도 갈아탈래요", key="sw_force") if against else True
            blockers = []
            if not both_kr:
                blockers.append("모의 자동매매는 한국 종목만 다뤄요")
            if pick_code in held_codes:
                blockers.append("이미 들고 있는 종목이에요")
            if not risk_breaker.allows_new_risk:
                blockers.append(f"서킷브레이커 작동 중 ({risk_breaker})")
            if pick_code in (risk_state.reentry_block or {}):
                blockers.append("손절 후 재진입 금지 기간이에요")
            if new_qty <= 0:
                blockers.append("살 수량이 0주예요")
            for b in blockers:
                st.caption("⛔ " + b)
            if cB.button(f"🔁 {sw_hold_name} 전량 팔고 {pd_['name']} 사기 (모의)", type="primary", use_container_width=True,
                         disabled=bool(blockers) or not ok_against):
                now_ = datetime.now()
                old_ticker = sw_h["ticker"]
                pnl = safety.execute_sell(port=port_ref, state=risk_state, name=sw_hold_name, qty=sw_h["qty"], price=sell_px,
                                          reason=f"갈아타기 → {pd_['name']}", now=now_, fmt=lambda p: f"{p:,.0f}원",
                                          kind="🔁 갈아타기 매도")
                hard = min(pd_["stop"], round_to_tick(buy_px * (1 - safety.C.HARD_STOP_PCT)))
                plan_ = _NS(qty=new_qty, entry=pd_["px"], stop=round_to_tick(pd_["stop"]), hard_stop=hard)
                err = safety.execute_buy(port=port_ref, state=risk_state, name=pd_["name"], ticker=pick_code, plan=plan_,
                                         mode="🔁 갈아타기", now=now_, fmt=lambda p: f"{p:,.0f}원", daily=None)
                _sw_log({"time": now_.isoformat(timespec="seconds"), "action": "SWITCH", "from": sw_hold_name, "from_ticker": old_ticker,
                         "to": pd_["name"], "to_ticker": pick_code, "qty": new_qty, "sell_pnl": round(pnl),
                         "verdict": pd_["v"], "diff_mean": round(pd_["res"]["diff"]["mean"], 2), "horizon": swr["hz"],
                         "trust": swr["trust"], "buy_error": err})
                st.session_state.port_mtime = _port_mtime(_acct)
                st.session_state.pop("sw_result", None)
                if err:
                    st.error(f"매도는 했지만 매수는 못 했어요: {err} (돈은 예수금에 있어요)")
                else:
                    if port_ref["history"] and port_ref["history"][-1].get("종목") == pd_["name"]:
                        port_ref["history"][-1]["구분"] = "🔴 갈아타기 매수"
                        safety.save_portfolio(port_ref)
                        st.session_state.port_mtime = _port_mtime(_acct)
                    st.success(f"갈아타기 완료! {sw_hold_name} 매도 손익 {pnl:+,.0f}원 → {pd_['name']} {new_qty:,}주 매수 (모의)")
                    st.rerun()
        else:
            st.warning("비교할 수 있는 후보가 없었어요. " + ", ".join(f"{r['후보']}: {r.get('_err', r['판정'])}" for r in swr["rows"]))

    f_log = safety.account_dir(_acct) / "swap_log.json"
    if f_log.exists():
        with st.expander("📒 지난 잔류/갈아타기 기록"):
            try:
                st.dataframe(pd.DataFrame(json.loads(f_log.read_text(encoding="utf-8"))[::-1]), hide_index=True, use_container_width=True)
            except Exception:
                st.caption("기록을 읽지 못했어요.")


if app_mode == "📊 실시간 분석 모드":
    # ── v2.5 화면 구성 (C안: 트레이더 2단형) ──
    # 맨 위: 상태 한 줄 / 왼쪽: 큰 차트 + 보조지표 해설 / 오른쪽: 판정 · 가격 사다리 · 점수 · 주문 패널
    if auto_exit_msg:
        if auto_exit_msg[0] == "success": st.success(auto_exit_msg[1])
        else: st.error(auto_exit_msg[1])
    for _lvl, _msg in risk_exit_msgs:
        getattr(st, _lvl)(_msg)

    def _chip(text, color="#E6EDF3", bg="#1F2632"):
        return (f"<span style='display:inline-block;padding:4px 10px;margin:2px 6px 2px 0;border-radius:6px;"
                f"background:{bg};color:{color};font-size:13px;white-space:nowrap'>{text}</span>")

    def _md_bold(text):
        return re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", text)

    _zone_color = {"GREEN": "#7EE2A8", "YELLOW": "#F5C451", "ORANGE": "#FFB070", "RED": "#FF8A80", "UNKNOWN": "#B8C2CE"}
    _brk_color = {"OK": "#7EE2A8", "BLOCKED": "#FF8A80", "HALTED": "#F5C451"}
    _macro_color = {"ON": ("#7EE2A8", "#12301F"), "CAUTION": ("#F5C451", "#2A2410"), "OFF": ("#FF8A80", "#341818")}
    _mc, _mbg = _macro_color.get(macro_data["state"], ("#E6EDF3", "#1F2632"))
    _chips = [_chip(f"<b>{macro_data['badge']}</b>", _mc, _mbg)]
    _chips.append(_chip(
        f"시장 위험 <b style='color:{_zone_color.get(risk_regime.zone, '#E6EDF3')}'>{risk_regime.zone} "
        f"{'?' if risk_regime.score is None else risk_regime.score}점</b> · 신규 위험 {risk_regime.risk_mult:.0%}"))
    _chips.append(_chip(f"서킷브레이커 <b style='color:{_brk_color.get(risk_breaker.status, '#E6EDF3')}'>{risk_breaker.status}</b>"))
    if risk_equity > 0:
        _chips.append(_chip(f"오픈 리스크 {risk_open_risk / risk_equity:.1%} / 6%"))
    _mm = macro_data["metrics"]
    for _label, _fmt in [("코스피", "{:,.1f}"), ("나스닥", "{:,.1f}"), ("원/달러", "{:,.1f}원"), ("미 국채 10년", "{:.2f}%")]:
        _v = _mm.get(_label, {})
        if _v.get("price"):
            _cc = "#FF6B6B" if _v["chg_pct"] > 0 else ("#6FA8FF" if _v["chg_pct"] < 0 else "#B8C2CE")
            _chips.append(_chip(f"{_label} {_fmt.format(_v['price'])} <span style='color:{_cc}'>{_v['chg_pct']:+.2f}%</span>"))
        else:
            _chips.append(_chip(f"{_label} -", "#8B96A3"))
    st.markdown("<div style='line-height:2'>" + "".join(_chips) + "</div>", unsafe_allow_html=True)
    _cap = f"🌡️ 시장 온도계: {macro_data['desc']}"
    if risk_breaker.reasons:
        _cap += f" | ⛔ 서킷브레이커 사유: {'; '.join(risk_breaker.reasons)}"
    st.caption(_cap)

    col1, col2 = st.columns([2.1, 1], gap="medium")

    with col1:
        st.markdown(
            f"<div style='display:flex;flex-wrap:wrap;align-items:baseline;gap:12px;margin:4px 0 2px'>"
            f"<span style='font-size:24px;font-weight:800'>{display_name}</span>"
            f"<span style='font-size:24px;font-weight:700;color:#FF6B6B'>{fmt_price(current_price)}</span>"
            f"<span style='font-size:14px;color:{'#FF6B6B' if ret_5d >= 0 else '#6FA8FF'}'>최근 5봉 {ret_5d:+.2f}%</span>"
            f"<span style='font-size:14px;color:#8B96A3'>{chart_interval} · 거래량 {vol_ratio_now:.0f}%</span></div>",
            unsafe_allow_html=True
        )
        with st.expander("🛠️ 차트 선 & 보조지표 설정 (클릭해서 켜기/끄기)", expanded=False):
            col_a, col_b, col_c = st.columns(3)
            with col_a:
                show_trade_lines = st.checkbox("🎯 진입/목표/손절선 표시", value=True)
                use_ema = st.checkbox("EMA 20일선", value=True)
                use_ichimoku = st.checkbox("일목균형표 (구름대)", value=True)
            with col_b:
                show_tight_line = st.checkbox("🔥 공격형 칼손절선 표시", value=True)
                use_bb = st.checkbox("볼린저 밴드", value=False)
                use_vwap = st.checkbox("VWAP", value=False)
            with col_c:
                use_rsi = st.checkbox("RSI (하단)", value=True)
                use_macd = st.checkbox("MACD (하단)", value=False)
                use_obv = st.checkbox("OBV (하단)", value=False)
                use_atr = st.checkbox("ATR (하단)", value=False)
                use_stoch = st.checkbox("스토캐스틱 (하단)", value=False)
        
        has_sub_indicator = use_rsi or use_macd or use_obv or use_atr or use_stoch
        num_rows = 3 if has_sub_indicator else 2
        row_heights = [0.65, 0.13, 0.22] if has_sub_indicator else [0.8, 0.2]

        fig = make_subplots(rows=num_rows, cols=1, shared_xaxes=True, vertical_spacing=0.03, row_heights=row_heights)
        fig.add_trace(go.Candlestick(x=df.index, open=df['Open'], high=df['High'], low=df['Low'], close=df['Close'], name='주가'), row=1, col=1)
        
        if use_bb and 'BB_Upper' in df.columns:
            fig.add_trace(go.Scatter(x=df.index, y=df['BB_Upper'], mode='lines', line=dict(color='gray', width=1, dash='dot'), name='볼린저 상단'), row=1, col=1)
            fig.add_trace(go.Scatter(x=df.index, y=df['BB_Lower'], mode='lines', line=dict(color='gray', width=1, dash='dot'), name='볼린저 하단'), row=1, col=1)
        if use_ema and 'EMA_20' in df.columns:
            fig.add_trace(go.Scatter(x=df.index, y=df['EMA_20'], mode='lines', line=dict(color='blue', width=1.5), name='EMA 20'), row=1, col=1)
        if use_vwap and 'VWAP' in df.columns:
            fig.add_trace(go.Scatter(x=df.index, y=df['VWAP'], mode='lines', line=dict(color='orange', width=1.5), name='VWAP'), row=1, col=1)

        if use_ichimoku and 'ISA_9' in df.columns and 'ISB_26' in df.columns:
            fig.add_trace(go.Scatter(x=df.index, y=df['ISA_9'], mode='lines', line=dict(width=0), showlegend=False), row=1, col=1)
            fig.add_trace(go.Scatter(x=df.index, y=df['ISB_26'], mode='lines', fill='tonexty', fillcolor='rgba(0,200,0,0.12)', line=dict(width=0), name='일목 구름대'), row=1, col=1)

        if show_trade_lines:
            fig.add_hrect(y0=current_price, y1=take_profit, fillcolor="green", opacity=0.08, layer="below", line_width=0, row=1, col=1)
            fig.add_hrect(y0=stop_loss, y1=current_price, fillcolor="red", opacity=0.08, layer="below", line_width=0, row=1, col=1)

            fig.add_hline(
                y=take_profit, line_dash="dash", line_color="#16A34A", line_width=2,
                annotation_text=f"🟢 목표가 {fmt_price(take_profit)} (+{reward_pct}%)",
                annotation_position="top left", annotation_font_color="#15803D", row=1, col=1
            )
            fig.add_hline(
                y=current_price, line_dash="dot", line_color="#2563EB", line_width=1.5,
                annotation_text=f"🔵 현재가 {fmt_price(current_price)}",
                annotation_position="top right", annotation_font_color="#1D4ED8", row=1, col=1
            )
            fig.add_hline(
                y=stop_loss, line_dash="dash", line_color="#DC2626", line_width=2,
                annotation_text=f"🔴 손절선 {fmt_price(stop_loss)} (-{risk_pct}%)",
                annotation_position="bottom left", annotation_font_color="#B91C1C", row=1, col=1
            )

        if show_tight_line:
            fig.add_hline(
                y=tight_stop, line_dash="dashdot", line_color="#EA580C", line_width=1.5,
                annotation_text=f"🔥 칼손절 {fmt_price(tight_stop)} (-{tight_risk_pct}%)",
                annotation_position="bottom right", annotation_font_color="#C2410C", row=1, col=1
            )

        active_scen = st.session_state.chart_scenario
        if active_scen == "상승":
            fig.add_hrect(y0=current_price, y1=take_profit, fillcolor="green", opacity=0.14, layer="below", annotation_text="상승 시나리오 구간", annotation_position="top left", row=1, col=1)
        elif active_scen == "하락":
            fig.add_hrect(y0=stop_loss, y1=current_price, fillcolor="red", opacity=0.14, layer="below", annotation_text="하락 시나리오 구간", annotation_position="bottom left", row=1, col=1)
        elif active_scen == "횡보":
            fig.add_hrect(y0=current_price * 0.985, y1=current_price * 1.015, fillcolor="gray", opacity=0.16, layer="below", annotation_text="횡보 박스권", annotation_position="top left", row=1, col=1)

        vol_col = 'Volume' if 'Volume' in df.columns else df.columns[4]
        colors = ['red' if row['Close'] < row['Open'] else 'green' for index, row in df.iterrows()]
        fig.add_trace(go.Bar(x=df.index, y=df[vol_col], marker_color=colors, name='거래량'), row=2, col=1)

        if has_sub_indicator:
            if use_rsi and 'RSI_14' in df.columns: fig.add_trace(go.Scatter(x=df.index, y=df['RSI_14'], mode='lines', line=dict(color='purple', width=1.5), name='RSI'), row=3, col=1)
            if use_macd and 'MACD_12_26_9' in df.columns: fig.add_trace(go.Scatter(x=df.index, y=df['MACD_12_26_9'], mode='lines', line=dict(color='teal', width=1.5), name='MACD'), row=3, col=1)
            if use_obv and 'OBV' in df.columns: fig.add_trace(go.Scatter(x=df.index, y=df['OBV'], mode='lines', line=dict(color='brown', width=1.5), name='OBV'), row=3, col=1)
            if use_atr and 'ATRr_14' in df.columns: fig.add_trace(go.Scatter(x=df.index, y=df['ATRr_14'], mode='lines', line=dict(color='black', width=1.5), name='ATR'), row=3, col=1)
            if use_stoch and 'STOCHk_14_3_3' in df.columns: fig.add_trace(go.Scatter(x=df.index, y=df['STOCHk_14_3_3'], mode='lines', line=dict(color='darkgreen', width=1.5), name='Stoch %K'), row=3, col=1)

        fig.update_xaxes(rangebreaks=[dict(bounds=["sat", "mon"])], rangeslider_visible=False)
        fig.update_layout(margin=dict(l=5, r=5, t=10, b=5), height=700 if has_sub_indicator else 600, showlegend=False)
        st.plotly_chart(fig, use_container_width=True)

        st.markdown("**🧭 켜진 보조지표 해설 (차트 읽는 법)**")
        explanations = []

        if use_ema and 'EMA_20' in df.columns and pd.notna(latest['EMA_20']):
            e20 = float(latest['EMA_20'])
            if current_price > e20:
                explanations.append(f"📈 **EMA 20일선 ({fmt_price(e20)}):** 현재 주가가 20일선 **위**에 있습니다. 단기 상승 추세가 살아있으며, 하락 시 20일선이 1차 지지선 역할을 합니다.")
            else:
                explanations.append(f"📉 **EMA 20일선 ({fmt_price(e20)}):** 현재 주가가 20일선 **아래**에 있습니다. 단기 약세 구간이며, 반등 시 20일선이 저항선으로 작용할 수 있습니다.")

        if use_ichimoku and 'ISA_9' in df.columns and 'ISB_26' in df.columns:
            isa_v, isb_v = latest['ISA_9'], latest['ISB_26']
            if pd.notna(isa_v) and pd.notna(isb_v):
                cloud_top, cloud_bot = max(float(isa_v), float(isb_v)), min(float(isa_v), float(isb_v))
                if current_price > cloud_top:
                    explanations.append(f"☁️ **일목균형표 (구름대 상단 {fmt_price(cloud_top)}):** 주가가 구름대 **위**에 안착한 강세 구간입니다. 구름대가 주가를 받쳐주는 든든한 방석(지지선) 역할을 합니다.")
                elif current_price < cloud_bot:
                    explanations.append(f"☁️ **일목균형표 (구름대 하단 {fmt_price(cloud_bot)}):** 주가가 구름대 **아래**에 있는 약세 구간입니다. 구름대가 매물벽(천장) 역할을 하므로 돌파 전까지는 신중해야 합니다.")
                else:
                    explanations.append(f"☁️ **일목균형표 (구름대 내부):** 주가가 구름대 **안**에서 방향을 탐색 중입니다. 상단({fmt_price(cloud_top)}) 돌파 시 상승, 하단({fmt_price(cloud_bot)}) 이탈 시 하락 신호로 해석합니다.")

        if use_bb and 'BB_Upper' in df.columns and pd.notna(latest['BB_Upper']):
            bb_u, bb_l = float(latest['BB_Upper']), float(latest['BB_Lower'])
            if current_price >= bb_u * 0.99:
                explanations.append(f"🛣️ **볼린저 밴드:** 주가가 상단({fmt_price(bb_u)})에 근접/돌파했습니다. 강한 상승세이지만 단기 과열로 눌림목이 나올 수 있는 자리입니다.")
            elif current_price <= bb_l * 1.01:
                explanations.append(f"🛣️ **볼린저 밴드:** 주가가 하단({fmt_price(bb_l)})에 닿았습니다. 단기 과매도 구간으로 기술적 반등이 나올지 지지 여부를 확인해야 합니다.")
            else:
                explanations.append(f"🛣️ **볼린저 밴드:** 주가가 밴드 중심 영역({fmt_price(bb_l)} ~ {fmt_price(bb_u)}) 안에서 안정적으로 움직이고 있습니다.")

        if use_vwap and 'VWAP' in df.columns and pd.notna(latest['VWAP']):
            vwap_v = float(latest['VWAP'])
            if current_price > vwap_v:
                explanations.append(f"⚖️ **VWAP ({fmt_price(vwap_v)}):** 현재가가 거래량 가중 평균가보다 **높습니다**. 최근 매수한 투자자 대부분이 수익 구간이라 매수 심리가 우세합니다.")
            else:
                explanations.append(f"⚖️ **VWAP ({fmt_price(vwap_v)}):** 현재가가 거래량 가중 평균가보다 **낮습니다**. 평균 매수 단가 아래에 있어 반등 시 본전 매물이 나올 수 있습니다.")

        if use_rsi and 'RSI_14' in df.columns and pd.notna(latest['RSI_14']):
            r = float(latest['RSI_14'])
            if r >= 70:
                explanations.append(f"🌡️ **RSI ({r:.1f}):** **과매수(과열) 구간**입니다. 추격 매수는 위험하며 단기 차익 실현 매물이 나올 수 있습니다.")
            elif r <= 30:
                explanations.append(f"🌡️ **RSI ({r:.1f}):** **과매도(침체) 구간**입니다. 지나치게 많이 빠져 반등이 나올 가능성이 있지만 바닥 확인이 필요합니다.")
            elif r >= 50:
                explanations.append(f"🌡️ **RSI ({r:.1f}):** **매수세 우위(50~70)** 구간입니다. 과열 없이 건강한 상승 탄력을 유지하고 있습니다.")
            else:
                explanations.append(f"🌡️ **RSI ({r:.1f}):** **매도세 우위(30~50)** 구간입니다. 매수 힘이 아직 약하므로 50선 회복 여부를 지켜보세요.")

        if use_macd and 'MACD_12_26_9' in df.columns and pd.notna(latest['MACD_12_26_9']):
            if macd_val > macd_sig:
                explanations.append("🔀 **MACD (골든크로스 상태):** MACD선이 시그널선 위에 있어 중기 상승 모멘텀이 유지되고 있습니다.")
            else:
                explanations.append("🔀 **MACD (데드크로스 상태):** MACD선이 시그널선 아래에 있어 하락 압력이 우세한 구간입니다.")

        if use_obv and 'OBV' in df.columns and len(df) >= 5:
            obv_now, obv_5ago = float(df['OBV'].iloc[-1]), float(df['OBV'].iloc[-5])
            if obv_now > obv_5ago:
                explanations.append("💰 **OBV (자금 유입):** 최근 5개 봉 동안 OBV가 상승 중입니다. 거래량을 동반한 매수 자금이 꾸준히 들어오고 있습니다.")
            else:
                explanations.append("💰 **OBV (자금 이탈):** 최근 5개 봉 동안 OBV가 하락 중입니다. 거래량을 동반한 매도세가 우세하므로 주의하세요.")

        if use_atr and 'ATRr_14' in df.columns and pd.notna(latest['ATRr_14']):
            atr_pct = (atr_val / current_price) * 100 if current_price > 0 else 0
            explanations.append(f"⚡ **ATR 변동성 ({fmt_price(atr_val)} / 약 {atr_pct:.1f}%):** 하루 평균 이 정도 폭으로 주가가 흔들립니다. 손절선을 잡을 때 최소 이 폭의 1.5배 이상 여유를 두는 것이 안전합니다.")

        if use_stoch and 'STOCHk_14_3_3' in df.columns and pd.notna(latest['STOCHk_14_3_3']):
            sk = float(latest['STOCHk_14_3_3'])
            if sk >= 80:
                explanations.append(f"📶 **스토캐스틱 ({sk:.1f}):** 단기 과열권(80 이상)입니다. 단기 눌림목 가능성을 염두에 두세요.")
            elif sk <= 20:
                explanations.append(f"📶 **스토캐스틱 ({sk:.1f}):** 단기 침체권(20 이하)입니다. 반등 시그널 발생 여부를 주목하세요.")
            else:
                explanations.append(f"📶 **스토캐스틱 ({sk:.1f}):** 중립 구간(20~80)에서 방향을 잡고 있습니다.")

        if explanations:
            _ex_cols = st.columns(min(3, len(explanations)))
            for _i, _exp in enumerate(explanations):
                _ex_cols[_i % len(_ex_cols)].markdown(
                    f"<div style='padding:10px 12px;margin-bottom:8px;border-radius:10px;background:#161B22;"
                    f"color:#D5DCE4;font-size:13px;line-height:1.55'>{_md_bold(_exp)}</div>",
                    unsafe_allow_html=True)

    with col2:
        style_options = {
            "🔥 공격형 (수익이 손실의 1.2배 이상)": 1.2,
            "⚖️ 균형형 (수익이 손실의 1.5배 이상)": 1.5,
            "🛡️ 안정형 (수익이 손실의 2.0배 이상)": 2.0
        }
        _style_pick = st.radio("내 매매 기준", ["🔥 공격형", "⚖️ 균형형", "🛡️ 안정형"], index=1, horizontal=True,
                               help="공격형 1.2배 · 균형형 1.5배 · 안정형 2.0배: 벌 돈이 잃을 돈의 몇 배 이상이어야 '매수 적합'으로 볼지")
        selected_style = next(k for k in style_options if k.startswith(_style_pick))
        target_rr = style_options[selected_style]

        if actual_rr >= target_rr and (quant_score >= 55 or vcp_data["total"] >= 60):
            if macro_data["state"] == "OFF":
                signal_status = "노란불 (시장 OFF 주의)"
                _verdict, _vcol = "소액만", "#F5C451"
                _vwhy = f"종목 자리({actual_rr}배 / VCP {vcp_data['total']}점)는 좋지만 시장 스위치 OFF라 소액 접근"
            else:
                signal_status = "초록불 (진입 적합)"
                _verdict, _vcol = "매수 적합", "#7EE2A8"
                _vwhy = f"먹을 폭({actual_rr}배)·추세({quant_score}점)·VCP({vcp_data['total']}점) 양호"
        elif actual_rr >= target_rr * 0.75 and (quant_score >= 45 or vcp_data["total"] >= 50):
            signal_status = "노란불 (관망/조건부)"
            _verdict, _vcol = "관망", "#F5C451"
            _vwhy = f"수익 배수({actual_rr}배)나 VCP({vcp_data['total']}점)가 살짝 아쉬움 · 눌림목 대기"
        else:
            signal_status = "빨간불 (매매 부적합)"
            _verdict, _vcol = "회피", "#FF8A80"
            _vwhy = "먹을 폭 대비 잃을 위험이 크거나 추세가 약함 · 추격 매수 주의"

        _why = [
            f"20일선 {'위' if current_price > ema_20 else '아래'} · MACD {'골든' if macd_val > macd_sig else '데드'}크로스",
            f"VCP {vcp_data['total']}점 ({'합격' if vcp_data['total'] >= 60 else '60점 미달'}) · 추세 {quant_score}점",
        ]
        if macro_data["state"] != "ON" or risk_regime.zone in ("ORANGE", "RED"):
            _why.append(f"시장 {macro_data['state']} · 위험 {risk_regime.zone}: 새로 사면 소액·분할")
        _ai_badge = ""
        if "current_analysis" in st.session_state:
            _fd = st.session_state.current_analysis["final_dec"]
            _ai = "VETO" if ("VETO" in _fd or "거부" in _fd) else ("PASS" if ("PASS" in _fd or "통과" in _fd) else "CAUTION")
            _ai_badge = _chip(f"AI 심사 {_ai}", {"VETO": "#FF8A80", "PASS": "#7EE2A8"}.get(_ai, "#F5C451"))
        _ai_html = f"<div style='margin-top:6px'>{_ai_badge}</div>" if _ai_badge else ""
        st.markdown(
            f"<div style='padding:16px 18px;border-radius:12px;background:#171C24;border:1px solid #2E3542;margin-bottom:10px'>"
            f"<div style='display:flex;justify-content:space-between;color:#8B96A3;font-size:13px'>"
            f"<span>오늘의 판정 · {_style_pick.split()[-1]}</span><span>손익비 {actual_rr}배 (기준 {target_rr}배)</span></div>"
            f"<div style='font-size:38px;font-weight:900;line-height:1.2;color:{_vcol};margin:4px 0'>{_verdict}</div>"
            f"<div style='color:#D5DCE4;font-size:14px;margin-bottom:6px'>{_vwhy}</div>"
            f"<ul style='margin:0;padding-left:18px;color:#B8C2CE;font-size:13px'>"
            + "".join(f"<li>{w}</li>" for w in _why) +
            "</ul>" + _ai_html + "</div>",
            unsafe_allow_html=True
        )

        half_profit = current_price + ((take_profit - current_price) * 0.5)
        _row = lambda k, v, c="#E6EDF3", bg="": (
            f"<div style='display:flex;justify-content:space-between;padding:4px 8px;border-radius:6px;{bg}'>"
            f"<span style='color:#B8C2CE'>{k}</span><b style='color:{c}'>{v}</b></div>")
        st.markdown(
            f"<div style='padding:12px 10px;border-radius:12px;background:#161B22;font-size:14px;margin-bottom:10px'>"
            f"<div style='color:#8B96A3;font-size:13px;padding:0 8px 4px'>가격 사다리</div>"
            + _row("🟢 목표가", f"{fmt_price(take_profit)} (+{reward_pct}%)", "#FF6B6B")
            + _row("🎯 빠른 익절 (절반)", fmt_price(half_profit))
            + _row("현재가", fmt_price(current_price), "#E6EDF3", "background:#0E1117;")
            + _row("🔥 칼손절", f"{fmt_price(tight_stop)} (-{tight_risk_pct}%)", "#6FA8FF")
            + _row("🔴 손절선", f"{fmt_price(stop_loss)} (-{risk_pct}%)", "#6FA8FF")
            + f"<div style='border-top:1px solid #262C36;margin:6px 8px 0;padding-top:6px;color:#B8C2CE'>"
              f"100만 원이면 <b style='color:#FF6B6B'>+{sim_gain_man}만</b> / <b style='color:#6FA8FF'>-{sim_loss_man}만</b> "
              f"· 벌 돈이 잃을 돈의 {actual_rr}배</div></div>",
            unsafe_allow_html=True
        )

        r_tab3 = st.container()  # 오른쪽: 반자동 주문 (가격 사다리 바로 아래, 탭 없이 항상 보임)
        _is_kr_view = user_input_ticker.endswith(('.KS', '.KQ'))
        _cell = lambda k, v, c="#E6EDF3": (f"<div><div style='color:#8B96A3;font-size:12px'>{k}</div>"
                                            f"<div style='font-weight:700;color:{c}'>{v}</div></div>")
        _dart_txt = (f"{dart_info.get('count', 0)}건 · 악재 {dart_info.get('bad_count', 0)}") if _is_kr_view else "해당 없음"
        _flow_txt = (krx_flow["summary"][:22] + ("…" if len(krx_flow["summary"]) > 22 else "")) if _is_kr_view else "해당 없음"
        _hist_txt = (f"승률 {hist_stats['win_rate']}% · 평균 {hist_stats['avg_ret']:+.2f}% ({hist_stats['total']}회)"
                     if hist_stats else "데이터 부족")
        st.markdown(
            "<div style='padding:12px 16px;border-radius:12px;background:#161B22;font-size:14px;margin-bottom:10px;"
            "display:grid;grid-template-columns:1fr 1fr;gap:10px'>"
            + _cell("VCP 점수", f"{vcp_data['total']} / 100 {'✅' if vcp_data['total'] >= 60 else '⚠️'}")
            + _cell("추세 점수", f"{quant_score} / 100")
            + _cell("공시 (7일)", _dart_txt, "#FF8A80" if dart_info.get("bad_count", 0) > 0 and _is_kr_view else "#E6EDF3")
            + _cell("수급 (외인·기관)", _flow_txt)
            + "<div style='grid-column:span 2'>" + _cell("과거 1년 비슷한 차트 (5일 뒤)", _hist_txt) + "</div></div>",
            unsafe_allow_html=True
        )

        # 오른쪽 패널이 스크롤해도 화면에 붙어 있게 (차트를 보면서 바로 주문)
        st.markdown("<span id='order-panel-anchor'></span>", unsafe_allow_html=True)
        st.markdown(
            "<style>"
            "div[data-testid='stHorizontalBlock']:has(#order-panel-anchor) > div:last-child {"
            "position: sticky; top: 3.5rem; align-self: flex-start;"
            "max-height: calc(100vh - 4.5rem); overflow-y: auto; padding-right: 4px; }"
            "</style>", unsafe_allow_html=True)

    # 왼쪽 차트 아래 빈 공간: AI 토론과 상세 정보를 탭으로 (판정 계산이 끝난 뒤에 그려야 해서 여기서 다시 col1로 들어감)
    with col1:
        st.markdown("<div style='height:8px'></div>", unsafe_allow_html=True)
        r_tab1, r_tab2 = st.tabs(["📑 상세 · 공시 · 재무 · 행동 규칙", "⚔️ AI 강세 vs 약세 토론"])
        with r_tab1:
            st.markdown(f"**📐 VCP 변동성 수축 점수: {vcp_data['total']}점 / 100점**")
            st.caption(vcp_data["detail"])
            if dart_info["items"]:
                with st.expander(f"📢 최근 7일 DART 공시 원문 ({dart_info['count']}건)", expanded=False):
                    for d_item in dart_info["items"]:
                        st.caption(f"• {d_item}")

            st.markdown("---")
            if hist_stats:
                st.markdown("**📊 과거 1년 비슷한 차트였을 때 (5일 뒤)**")
                st.caption(f"조건: {hist_stats['cond_desc']}")
                h_col1, h_col2, h_col3 = st.columns(3)
                h_col1.metric("발생 횟수", f"{hist_stats['total']}회")
                h_col2.metric("실제 승률", f"{hist_stats['win_rate']}%")
                h_col3.metric("평균 수익", f"{hist_stats['avg_ret']:+.2f}%")
            
            with st.expander(f"🧾 추세 점수 영수증 ({quant_score}점 / 100점)", expanded=False):
                for line in score_receipt:
                    st.caption(f"• {line}")

            with st.expander("📑 재무제표(펀더멘털) 요약", expanded=False):
                for fk, fv in financial_data.items():
                    st.caption(f"• {fk}: {fv}")

            st.markdown("---")
            st.markdown("**🔥 위험을 감수하고 들어가고 싶다면?**")
            half_profit = current_price + ((take_profit - current_price) * 0.5)
            st.markdown(
                f"- **💰 소액 정찰병:** 평소 매수 금액의 **20~30%만** 먼저 들어가세요.\n"
                f"- **✂️ 칼손절선:** **{fmt_price(tight_stop)} (-{tight_risk_pct}%)** 깨지면 미련 없이 바로 나오세요.\n"
                f"- **⏳ 3일 룰:** 사고 나서 **3거래일 안에** 안 오르면 정리하세요.\n"
                f"- **🎯 빠른 익절:** **{fmt_price(half_profit)}** 부근에서 절반 먼저 팔아 원금을 지키세요."
            )

        with r_tab2:
            st.caption("토큰 절감 팩트팩으로 강세 vs 약세 1라운드 맞짱 후, 자동매매 기준 상·하한선과 기대수익률을 깐깐하게 심사합니다.")
            if st.button("⚔️ 강세 vs 약세 토론 & 깐깐 심사 실행", type="primary", use_container_width=True):
                with st.spinner('팩트팩 압축 후 강세·약세 맞짱 및 상·하한선 심사 중...'):
                    try:
                        llm = ChatOpenAI(model="gpt-4o-mini", temperature=0.2)

                        hist_str = f"{hist_stats['win_rate']}%/평균{hist_stats['avg_ret']:+.2f}%({hist_stats['total']}회)" if hist_stats else "없음"
                        dart_items_str = ", ".join(dart_info['items'][:3]) if dart_info['items'] else "없음"
                        news_short_str = "; ".join(news_list[:3])

                        compact_fact = (
                            f"종목={display_name} | 현재가={fmt_price(current_price)} | 신호={signal_status}({selected_style}) | "
                            f"추세={quant_score}점 | VCP={vcp_data['total']}점({vcp_data['detail']}) | "
                            f"RSI={rsi_val:.1f}, MACD={'골든' if macd_val>macd_sig else '데드'}, 20선={'상회' if current_price>ema_20 else '하회'}, 5봉={ret_5d:+.2f}%, 거래량={vol_ratio_now:.0f}% | "
                            f"수급={krx_flow['summary']} | DART={dart_info['summary']}({dart_items_str}) | "
                            f"매크로={macro_data['badge']}({macro_data['desc']}) | "
                            f"상한목표={fmt_price(take_profit)}(+{reward_pct}%) | 하한손절={fmt_price(stop_loss)}(-{risk_pct}%) | 칼손절={fmt_price(tight_stop)}(-{tight_risk_pct}%) | 손익비={actual_rr}배 | "
                            f"과거5일통계={hist_str} | 규칙={market_rules_note} | 뉴스={news_short_str}"
                        )

                        bull_op = (PromptTemplate.from_template(
                            "당신은 '강세(Bull) AI'입니다. 제공된 팩트팩만 근거로 진입 찬성 논거(VCP 수축, 수급 유입, 추세/목표가)를 2~3줄로 날카롭게 제시하세요. 없는 숫자는 금지합니다.\n팩트: {fact}"
                        ) | llm).invoke({"fact": compact_fact}).content

                        bear_op = (PromptTemplate.from_template(
                            "당신은 자동매매 계좌를 지키는 '약세(Bear) 깐깐 반박 AI'입니다. 강세 주장을 반박하고, VCP 60점 미달·수급 약화·악재 공시·매크로 부담·한국장 거래세/손익비 함정을 짚어 2~3줄로 반박하세요.\n팩트: {fact}\n강세주장: {bull}"
                        ) | llm).invoke({"fact": compact_fact, "bull": bull_op}).content

                        judge_prompt = PromptTemplate.from_template(
                            "당신은 자동매매 규칙을 감시하는 '최종 심사 AI'입니다. 낙관론을 배제하고 제공된 팩트팩 숫자를 그대로 인용해 아래 5줄로만 답하세요.\n"
                            "팩트: {fact}\n강세: {bull}\n약세: {bear}\n\n"
                            "0. 판정: [✅ 통과(PASS) / ⚠️ 조건부(CAUTION) / 🚫 거부(VETO)] + 핵심 사유 1줄\n"
                            "1. 기대수익·보유기간: 보수적 기대 수익률과 기다릴 거래일 기준(예: 3~5거래일 내 반응 여부)\n"
                            "2. 상한선(익절가): 구체적 목표 가격 및 분할/전량 익절 기준\n"
                            "3. 하한선(손절가): 기본 손절선 및 공격형 칼손절선 가격\n"
                            "4. 자동매매 중단/무효화: 즉시 진입 보류 또는 청산할 가격·수급·공시 조건"
                        )
                        final_dec = (judge_prompt | llm).invoke({
                            "fact": compact_fact, "bull": bull_op, "bear": bear_op
                        }).content

                        st.session_state.current_analysis = {
                            "bull_op": bull_op, "bear_op": bear_op,
                            "final_dec": final_dec, "price": current_price
                        }
                    except Exception as e:
                        st.error(f"오류: {e}")

            if "current_analysis" in st.session_state:
                res = st.session_state.current_analysis
                if "VETO" in res["final_dec"] or "거부" in res["final_dec"]:
                    st.error("🚫 **자동매매 거부(VETO) 판정!** 아래 반박 및 중단 조건을 확인하세요.")
                elif "PASS" in res["final_dec"] or "통과" in res["final_dec"]:
                    st.success("✅ **자동매매 심사 통과(PASS)** — 기준 조건 충족")
                else:
                    st.warning("⚠️ **자동매매 조건부(CAUTION)** — 보수적 상·하한선 적용 필요")

                sc_col1, sc_col2, sc_col3 = st.columns(3)
                if sc_col1.button("📈 상승 구간 표시"):
                    st.session_state.chart_scenario = "상승"
                    st.rerun()
                if sc_col2.button("⚖️ 횡보 구간 표시"):
                    st.session_state.chart_scenario = "횡보"
                    st.rerun()
                if sc_col3.button("📉 하락 구간 표시"):
                    st.session_state.chart_scenario = "하락"
                    st.rerun()

                with st.expander("🐂 강세(Bull) AI 주장 보기", expanded=True):
                    st.write(res.get("bull_op", "-"))
                with st.expander("🐻 약세(Bear) AI 깐깐 반박 보기", expanded=True):
                    st.write(res.get("bear_op", "-"))

                st.info(res["final_dec"])
                if st.button("💾 이 토론·상하한선 계획서 저장하기"):
                    now_str = datetime.now().strftime("%Y.%m.%d %H:%M:%S")
                    save_history(f"{now_str} {display_name}", res)
                    st.success("저장 성공! 복기 탭에서 확인하세요.")
            else:
                st.caption("버튼을 누르면 강세 vs 약세 토론과 자동매매용 상·하한선/기대수익 판정이 실행됩니다.")

        with r_tab3:
            st.markdown("<div style='font-size:15px;font-weight:700;margin:2px 0'>🛒 반자동 주문 <span style='font-size:12px;color:#8B96A3;font-weight:400'>· 종목당 20% 상한 · 현금 20% 의무</span></div>", unsafe_allow_html=True)
            port = st.session_state.portfolio
            cur_hold = port["holdings"].get(display_name, {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"})

            total_stock_val = sum(
                h["qty"] * (current_price if k == display_name else h["avg_price"])
                for k, h in port["holdings"].items() if h.get("qty", 0) > 0
            )
            total_equity = port["cash"] + total_stock_val
            min_cash_reserve = total_equity * 0.20
            max_single_stock_cap = total_equity * 0.20
            cur_stock_val = cur_hold["qty"] * current_price

            avail_for_cash_rule = max(0.0, port["cash"] - min_cash_reserve)
            avail_for_cap_rule = max(0.0, max_single_stock_cap - cur_stock_val)
            allowed_buy_limit = min(avail_for_cash_rule, avail_for_cap_rule)

            st.caption(
                f"💵 예수금 **{int(port['cash']):,}원** · 이 종목 더 살 수 있는 한도 **{int(allowed_buy_limit):,}원**"
            )

            _order_warn = []
            if macro_data["state"] == "OFF":
                _order_warn.append("시장 스위치 OFF")
            if "current_analysis" in st.session_state and ("VETO" in st.session_state.current_analysis["final_dec"] or "거부" in st.session_state.current_analysis["final_dec"]):
                _order_warn.append("AI 심사 VETO")
            if _order_warn:
                st.caption("⚠️ 주의: " + " · ".join(_order_warn) + " — 신규 매수는 신중히")

            order_mode = st.radio("청산 예약 방식", ["🛡️ 안정형", "🔥 공격형 정찰병"], index=0, horizontal=True,
                                  help=f"안정형: 손절 {fmt_price(stop_loss)} / 목표 {fmt_price(take_profit)}\n\n"
                                       f"공격형 정찰병: 칼손절 {fmt_price(tight_stop)} / 목표 {fmt_price(take_profit)} · 금액의 30%만 매수")

            is_agg = order_mode.startswith("🔥")
            chosen_sl = tight_stop if is_agg else stop_loss
            chosen_tp = take_profit

            invest_budget = st.number_input(
                f"투자 희망 금액 ({currency_symbol})",
                min_value=int(current_price) if current_price >= 1 else 1,
                value=int(max(current_price, 1000000 if currency_symbol == "원" else 1000)),
                step=100000 if currency_symbol == "원" else 100
            )
            effective_budget = invest_budget * 0.3 if is_agg else invest_budget
            capped_budget = min(effective_budget, allowed_buy_limit) if currency_symbol == "원" else effective_budget
            calc_qty = int(capped_budget // current_price) if current_price > 0 else 0
            est_total = calc_qty * current_price

            _lock_note = (f" · ⚖️ 20% 규칙으로 {int(allowed_buy_limit):,}원까지만"
                          if currency_symbol == "원" and effective_budget > allowed_buy_limit else "")
            st.caption(
                f"👉 계산 수량 **{calc_qty}주** (약 {fmt_price(est_total)}"
                f"{' · 정찰병 30%' if is_agg else ''}){_lock_note}"
            )

            ai_veto = "current_analysis" in st.session_state and (
                "VETO" in st.session_state.current_analysis["final_dec"] or "거부" in st.session_state.current_analysis["final_dec"])
            is_kr_stock = safety.is_kr(user_input_ticker)
            if is_kr_stock:
                g_plan, g_gate = safety.plan_buy(
                    port=port, state=risk_state, name=display_name, ticker=user_input_ticker, price=current_price,
                    stop=chosen_sl, daily=risk_daily.get(user_input_ticker), prices=risk_prices,
                    breaker=risk_breaker, regime=risk_regime, now=risk_now, ai_veto=ai_veto,
                    scout_fraction=0.3 if is_agg else 1.0, budget=invest_budget,
                    extra_reviews=["신호등 빨간불 (먹을 폭 대비 위험 큼)"] if signal_status.startswith("빨간불") else None)
                g_icon = {"GO": "🟢", "NO_GO": "🚫", "REVIEW_REQUIRED": "🟠"}[g_gate.decision]
                _g_word = {"GO": "주문 가능", "NO_GO": "주문 막힘", "REVIEW_REQUIRED": "확인 필요"}[g_gate.decision]
                _g_col = {"GO": ("#7EE2A8", "#12301F"), "NO_GO": ("#FF8A80", "#341818"), "REVIEW_REQUIRED": ("#F5C451", "#2A2410")}[g_gate.decision]
                _g_first = (g_gate.blocks or g_gate.reviews or [""])[0]
                st.markdown(
                    f"<div style='padding:6px 10px;border-radius:8px;background:{_g_col[1]};color:{_g_col[0]};font-size:13px'>"
                    f"<b>안전 게이트 {g_icon} {_g_word}</b> · 권장 {g_plan.qty}주"
                    + (f" · {_g_first}" if _g_first else "") + "</div>", unsafe_allow_html=True)
                with st.expander(f"게이트 상세 (막힘 {len(g_gate.blocks)} · 확인 {len(g_gate.reviews)})", expanded=False):
                    st.caption(
                        f"사이저 권장 **{g_plan.qty}주** (거래당 계좌 0.5% 위험 · 수량 결정: {g_plan.binding}"
                        + (f" · {', '.join(g_plan.notes)}" if g_plan.notes else "") + ") | "
                        f"손절 {fmt_price(g_plan.stop)} · 칼손절 {fmt_price(g_plan.hard_stop)} · "
                        f"1차 목표(2R, 절반 매도) {fmt_price(g_plan.target1)}")
                    for b in g_gate.blocks:
                        st.markdown(f"🚫 {b}")
                    for r_ in g_gate.reviews:
                        st.markdown(f"🟠 검토 필요: {r_}")
                review_ok = False
                if g_gate.decision == "REVIEW_REQUIRED":
                    review_ok = st.checkbox("위 내용을 확인했고 직접 판단해 진행합니다", key="gate_review_ok")

            o_col1, o_col2 = st.columns(2)
            if is_kr_stock and o_col1.button("🔴 매수 + 자동 청산 예약", type="primary", use_container_width=True):
                allowed = g_gate.decision == "GO" or (g_gate.decision == "REVIEW_REQUIRED" and review_ok)
                safety.log_signal(risk_now, user_input_ticker, current_price,
                                  float(risk_daily[user_input_ticker]["PIVOT"].iloc[-1]) if risk_daily.get(user_input_ticker) is not None else 0.0,
                                  g_plan, g_gate, risk_regime, risk_breaker, allowed and g_plan.qty > 0, account=_acct)
                if not allowed:
                    st.error("주문 전 게이트에서 막혔습니다. 위 사유를 확인하세요.")
                else:
                    err = safety.execute_buy(port=port, state=risk_state, name=display_name, ticker=user_input_ticker,
                                             plan=g_plan, mode="공격형(칼손절)" if is_agg else "안정형(기본)",
                                             now=risk_now, fmt=fmt_price, daily=risk_daily.get(user_input_ticker))
                    if err:
                        st.error(err)
                    else:
                        st.success(f"{g_plan.qty}주 매수 & 손절·칼손절·2R·트레일링 자동 청산 예약 완료!")
                        time.sleep(0.5); st.rerun()
            if (not is_kr_stock) and o_col1.button("🔴 매수 + 익절/손절 예약", type="primary", use_container_width=True):
                if calc_qty <= 0:
                    st.error("한 종목 최대 비중(20%) 또는 최소 현금(20%) 제한에 도달해 추가 매수할 수 없습니다.")
                elif port["cash"] >= est_total:
                    port["cash"] -= est_total
                    new_qty = cur_hold["qty"] + calc_qty
                    new_avg = ((cur_hold["qty"] * cur_hold["avg_price"]) + est_total) / new_qty
                    port["holdings"][display_name] = {
                        "qty": new_qty, "avg_price": new_avg,
                        "tp": chosen_tp, "sl": chosen_sl,
                        "mode": "공격형(칼손절)" if is_agg else "안정형(기본)"
                    }
                    port["history"].append({
                        "시간": datetime.now().strftime("%m/%d %H:%M"),
                        "종목": display_name,
                        "구분": "🔴 반자동 매수",
                        "수량": calc_qty,
                        "체결가": fmt_price(current_price),
                        "손익": f"목표 {fmt_price(chosen_tp)} / 손절 {fmt_price(chosen_sl)}"
                    })
                    notify_buy(display_name, user_input_ticker, calc_qty, current_price, chosen_sl, chosen_tp, fmt_price, how="반자동 매수")
                    st.success(f"{calc_qty}주 매수 & 자동 익절/손절 예약 완료!")
                    time.sleep(0.5); st.rerun()
                else:
                    st.error("모의 예수금이 부족합니다.")

            if o_col2.button("🔵 전량 매도", use_container_width=True):
                if cur_hold["qty"] > 0 and is_kr_stock:
                    pnl = safety.execute_sell(port=port, state=risk_state, name=display_name, qty=cur_hold["qty"],
                                              price=current_price, reason="수동 전량 매도", now=risk_now,
                                              fmt=fmt_price, kind="🔵 수동 전량 매도")
                    st.success(f"전량 매도 완료! (손익: {pnl:+,.0f}원, 수수료·세금 반영)")
                    time.sleep(0.5); st.rerun()
                elif cur_hold["qty"] > 0:
                    proceeds = cur_hold["qty"] * current_price
                    pnl = (current_price - cur_hold["avg_price"]) * cur_hold["qty"]
                    port["cash"] += proceeds
                    port["history"].append({
                        "시간": datetime.now().strftime("%m/%d %H:%M"),
                        "종목": display_name,
                        "구분": "🔵 수동 전량 매도",
                        "수량": cur_hold["qty"],
                        "체결가": fmt_price(current_price),
                        "손익": f"{pnl:+,.0f} {currency_symbol}"
                    })
                    notify_sell(display_name, user_input_ticker, cur_hold["qty"], current_price, pnl,
                                (current_price / cur_hold["avg_price"] - 1) * 100 if cur_hold["avg_price"] else 0.0,
                                "수동 전량 매도", fmt_price, closed=True)
                    port["holdings"][display_name] = {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"}
                    st.success(f"전량 매도 완료! (손익: {pnl:+,.0f} {currency_symbol})")
                    time.sleep(0.5); st.rerun()
                else:
                    st.warning("보유 중인 수량이 없습니다.")

            if cur_hold["qty"] > 0:
                eval_pnl = (current_price - cur_hold["avg_price"]) * cur_hold["qty"]
                st.success(
                    f"📦 **현재 감시 중인 예약 포지션 ({cur_hold.get('mode', '-')})**\n\n"
                    f"• 보유: **{cur_hold['qty']}주** (평단 {fmt_price(cur_hold['avg_price'])} | 손익 {eval_pnl:+,.0f} {currency_symbol})\n"
                    f"• 🟢 자동 익절가: **{fmt_price(cur_hold['tp'])}** | 🔴 자동 손절가: **{fmt_price(cur_hold['sl'])}**"
                )

            if port["history"]:
                with st.expander(f"📜 최근 체결 및 자동 청산 기록 ({len(port['history'])}건)", expanded=False):
                    st.dataframe(pd.DataFrame(port["history"][::-1]), use_container_width=True, hide_index=True)

# ------------------------------------------
# [화면 E] 오늘의 스윙·VCP 포착 스캐너
# ------------------------------------------
elif app_mode == "☀️ 오늘의 작전":
    render_today_ops()

elif app_mode == "🎯 오늘의 스윙·VCP 포착 스캐너":
    st.subheader("🎯 오늘의 초록불 · VCP 포착 스캐너 (토큰 0원 · 고속 스캔)")
    st.caption(f"현재 시장 온도계: **{macro_data['badge']}** — 오늘 주도주 중 손익비 초록불 및 VCP(변동성 수축) 60점 이상 후보를 추려냅니다.")

    sc_top1, sc_top2 = st.columns([1.4, 1])
    with sc_top1:
        scan_scope = st.selectbox("1️⃣ 스캔할 종목 그룹 선택", [
            "🔥 오늘 거래대금 상위 50개 (주도주)",
            "🏆 코스피 시가총액 상위 50개 (대형주)",
            "🇺🇸 미국 주요 AI·기술주",
            "⭐ 내 즐겨찾기 종목만"
        ], index=0, help="⭐ 즐겨찾기는 사이드바에서 ☆ 버튼으로 추가해요.")
    with sc_top2:
        scan_style_map = {
            "🔥 공격형 (수익이 손실의 1.2배 이상)": 1.2,
            "⚖️ 균형형 (수익이 손실의 1.5배 이상)": 1.5,
            "🛡️ 안정형 (수익이 손실의 2.0배 이상)": 2.0
        }
        scan_style = st.selectbox("2️⃣ 초록불 기준 선택", list(scan_style_map.keys()), index=1)
        scan_target_rr = scan_style_map[scan_style]

    include_yellow = st.checkbox("🟡 초록불이 적을 때 '노란불(관심)' 종목도 함께 보기", value=True)

    if st.button("🚀 초록불 · VCP 고속 스캔 시작 (약 5~10초 소요 · AI 토큰 0원)", type="primary", use_container_width=True):
        target_dict = get_scan_universe(scan_scope, st.session_state.favorites, popular_stocks)
        tickers = list(target_dict.values())
        code_to_name = {v: k for k, v in target_dict.items()}

        if not tickers:
            st.warning("스캔할 종목이 없습니다. 즐겨찾기나 그룹을 확인해 주세요.")
        else:
            with st.spinner(f"총 {len(tickers)}개 종목의 3개월 치 차트 및 VCP 점수를 일괄 분석 중입니다..."):
                try:
                    try:
                        raw = yf.download(tickers, period="3mo", interval="1d", group_by="ticker", progress=False, threads=True)
                    except Exception:
                        raw = pd.DataFrame()
                    all_analyzed = []
                    filtered_results = []
                    scan_failed = []
                    scan_src = {"yfinance": 0, "FinanceDataReader": 0}
                    fdr_start = (datetime.now() - timedelta(days=130)).strftime("%Y-%m-%d")

                    for code in tickers:
                        try:
                            sub_df = None
                            if raw is not None and not raw.empty:
                                if isinstance(raw.columns, pd.MultiIndex):
                                    if code in raw.columns.get_level_values(0):
                                        sub_df = raw[code].copy()
                                    elif code in raw.columns.get_level_values(1):
                                        sub_df = raw.xs(code, axis=1, level=1).copy()
                                elif len(tickers) == 1:
                                    sub_df = raw.copy()
                            ev = evaluate_trade_signal(sub_df, target_rr=scan_target_rr) if sub_df is not None else None
                            if ev:
                                scan_src["yfinance"] += 1
                            else:
                                # v2.10: 야후가 막히면(주말·차단) 종목마다 FinanceDataReader로 다시 받기
                                try:
                                    fd = fdr.DataReader(_fdr_code(code) or code, fdr_start)
                                    ev = evaluate_trade_signal(fd, target_rr=scan_target_rr)
                                    if ev:
                                        scan_src["FinanceDataReader"] += 1
                                except Exception:
                                    ev = None
                                if not ev and not _fdr_code(code):      # v2.15: 미국 종목은 네이버·stooq까지
                                    try:
                                        fd, _src = us_daily(code, 130, skip=("FinanceDataReader",))
                                        ev = evaluate_trade_signal(fd, target_rr=scan_target_rr)
                                        if ev:
                                            scan_src[_src] = scan_src.get(_src, 0) + 1
                                    except Exception:
                                        ev = None
                            if not ev:
                                scan_failed.append(code_to_name[code])
                                continue

                            is_kr = code.endswith(('.KS', '.KQ'))
                            p_str = f"{int(round(ev['price'])):,}원" if is_kr else f"${ev['price']:,.2f}"
                            sim_g = round(ev['reward_pct'], 1)
                            sim_l = round(ev['risk_pct'], 1)
                            is_green = (ev["signal"] == "🟢 초록불")
                            is_yellow = (ev["signal"] == "🟡 노란불")

                            row_item = {
                                "신호등": ev["signal"],
                                "종목명": code_to_name[code],
                                "현재가": p_str,
                                "VCP 점수": ev["vcp_score"],
                                "100만 원 예상": f"+{sim_g}만 / -{sim_l}만",
                                "수익 배수": f"{ev['rr']}배",
                                "추세 점수": ev["quant_score"],
                                "거래량 비율": f"{ev['vol_ratio']:.0f}%",
                                "_code": code,
                                "_rr": ev["rr"], "_q": ev["quant_score"], "_vcp": ev["vcp_score"],
                                "_sort_sig": 0 if is_green else (1 if is_yellow else 2),
                                "_sort_vcp": ev["vcp_score"],
                                "_sort_score": ev["quant_score"]
                            }
                            all_analyzed.append(row_item)
                            if is_green or (include_yellow and is_yellow):
                                filtered_results.append(row_item)
                        except Exception:
                            continue

                    all_analyzed.sort(key=lambda x: (x["_sort_sig"], -x["_sort_vcp"], -x["_sort_score"]))
                    filtered_results.sort(key=lambda x: (x["_sort_sig"], -x["_sort_vcp"], -x["_sort_score"]))
                    st.session_state.scan_all = all_analyzed
                    st.session_state.scan_results = filtered_results
                    st.session_state.scan_total_req = len(tickers)
                    st.session_state.scan_failed = scan_failed
                    st.session_state.scan_src = scan_src
                    st.session_state.scan_rule = (scan_target_rr, scan_style)
                except Exception as e:
                    st.error(f"스캔 중 오류가 발생했습니다: {e}")

    if "scan_all" in st.session_state:
        all_list = st.session_state.scan_all
        res_list = st.session_state.scan_results
        tot_req = st.session_state.get("scan_total_req", len(all_list))

        green_cnt = sum(1 for r in all_list if r["신호등"] == "🟢 초록불")
        yellow_cnt = sum(1 for r in all_list if r["신호등"] == "🟡 노란불")
        red_cnt = sum(1 for r in all_list if r["신호등"] == "🔴 빨간불")

        _src = st.session_state.get("scan_src", {})
        st.info(f"📡 **스캔 진단:** 총 {tot_req}개 중 **{len(all_list)}개 정상 분석 완료** (🟢 초록불 {green_cnt}개 | 🟡 노란불 {yellow_cnt}개 | 🔴 빨간불 {red_cnt}개)"
                + (" · 시세 출처: " + " / ".join(f"{('야후' if k == 'yfinance' else k)} {v}개" for k, v in _src.items() if v or k in ('yfinance', 'FinanceDataReader')) if _src else ""))

        display_cols = ["신호등", "종목명", "현재가", "VCP 점수", "100만 원 예상", "수익 배수", "추세 점수", "거래량 비율"]

        if res_list:
            st.success(f"🎉 조건에 맞는 총 **{len(res_list)}개** 종목이 포착되었습니다!")
            st.dataframe(pd.DataFrame(res_list)[display_cols], use_container_width=True, hide_index=True)

            st.markdown("#### 🔍 원클릭 수급·DART 공시 & AI 최종 검수로 이동")
            btn_cols = st.columns(4)
            for idx, item in enumerate(res_list[:12]):
                s_name = item["종목명"]
                label = f"{item['신호등'][:1]} {s_name} (VCP {item['VCP 점수']})"
                if btn_cols[idx % 4].button(label, key=f"go_scan_{idx}_{s_name}", use_container_width=True):
                    if s_name in popular_stocks:
                        st.session_state.current_search = s_name
                        st.session_state.app_mode = "📊 실시간 분석 모드"
                        if "current_analysis" in st.session_state:
                            del st.session_state.current_analysis
                        st.rerun()

            st.markdown("---")
            st.markdown("#### 🔮 이 종목들, 지금 들어가면 어떻게 될까?")
            render_batch_section(scan_items_from_state(), "scan_batch")
        else:
            failed = st.session_state.get("scan_failed", [])
            t_rr, t_style = st.session_state.get("scan_rule", (1.5, ""))
            n_ok = len(all_list)
            fail_ratio = len(failed) / tot_req if tot_req else 1.0
            best_v = max(all_list, key=lambda r: r.get("_vcp", r["VCP 점수"])) if all_list else None
            best_q = max(all_list, key=lambda r: r.get("_q", r["추세 점수"])) if all_list else None
            diag = (f"🩺 **진단:** {tot_req}개 종목 확인 / 데이터 실패 **{len(failed)}개**"
                    + (f" / 가장 높은 VCP **{best_v['VCP 점수']}점**({best_v['종목명']}) · 추세 **{best_q['추세 점수']}점**({best_q['종목명']})" if best_v else "")
                    + f" / 기준: 초록불 = 손익비 {t_rr}배 이상 + (추세 55점 또는 VCP 60점), 노란불 = 손익비 {round(t_rr * 0.75, 2)}배 이상 + (추세 45점 또는 VCP 50점)")
            if n_ok == 0 or fail_ratio >= 0.5:
                st.error(diag)
                st.error("⚠️ **프로그램(데이터) 쪽 문제예요.** 시세를 못 받은 종목이 절반이 넘어요. 장 상태와는 상관없어요. "
                         "① 사이드바 '🔄 실시간 시세 즉시 업데이트'를 누르고 다시 스캔 ② 그래도 같으면 터미널에서 "
                         "`pip install -U yfinance finance-datareader` 후 다시 실행해 보세요."
                         + (f" (실패 예: {', '.join(failed[:5])})" if failed else ""))
            else:
                st.warning(diag)
                st.info(f"📉 **데이터는 정상이에요 ({n_ok}개 분석 완료). 기준을 넘는 종목이 없는 거예요.** "
                        f"지금 시장 온도계가 **{macro_data['badge']}**라서, 많은 종목이 20일선 아래·MACD 하락 상태일 가능성이 커요. "
                        f"장이 약할 때는 '아무것도 안 걸리는 게 정상'이고, 그게 바로 쉬어 가라는 신호예요. "
                        f"기준을 낮추려면 위 '2️⃣ 초록불 기준'을 🔥 공격형으로 바꿔 보세요.")
            if all_list:
                def _gap(r):
                    rr_v, q_v, v_v = r.get("_rr", 0), r.get("_q", r["추세 점수"]), r.get("_vcp", r["VCP 점수"])
                    return min(rr_v / t_rr, 1.0) * 50 + min(max(q_v / 55, v_v / 60), 1.0) * 50
                near = sorted(all_list, key=_gap, reverse=True)[:5]
                near_rows = []
                for r in near:
                    rr_v, q_v, v_v = r.get("_rr", 0), r.get("_q", r["추세 점수"]), r.get("_vcp", r["VCP 점수"])
                    lack = []
                    if rr_v < t_rr:
                        lack.append(f"손익비 {rr_v}배 (기준 {t_rr}배)")
                    if q_v < 55 and v_v < 60:
                        lack.append(f"추세 {q_v}점·VCP {v_v}점 (기준 55점 또는 60점)")
                    near_rows.append({"신호등": r["신호등"], "종목명": r["종목명"], "초록불 근접도": f"{_gap(r):.0f}%",
                                      "부족한 점": " / ".join(lack) or "-", "현재가": r["현재가"], "VCP 점수": r["VCP 점수"],
                                      "추세 점수": r["추세 점수"], "수익 배수": r["수익 배수"]})
                st.markdown("**🔎 초록불에 가장 가까운 후보 5개**")
                st.dataframe(pd.DataFrame(near_rows), use_container_width=True, hide_index=True)

# ------------------------------------------
# [화면 F] 종목 뉴스 검색실
# ------------------------------------------
elif app_mode == "📰 종목 뉴스 검색실":
    st.subheader("📰 실시간 종목 & 키워드 뉴스 검색실")
    st.caption("원하는 종목명이나 테마 키워드를 입력하면 최신 구글 뉴스 기사를 링크와 함께 모아봅니다.")

    default_kw = display_name.split()[0]
    n_col1, n_col2 = st.columns([4, 1])
    with n_col1:
        news_query = st.text_input("검색할 종목명 또는 키워드 입력 (예: 삼성전자, HBM, 엔비디아 실적)", value=default_kw)
    with n_col2:
        st.write("")
        st.write("")
        search_clicked = st.button("🔍 뉴스 검색", type="primary", use_container_width=True)

    if news_query:
        with st.spinner(f"'{news_query}' 관련 최신 뉴스를 수집 중입니다..."):
            detailed_news = fetch_detailed_news(f"{news_query} 주가", max_items=15)
        
        if detailed_news:
            st.success(f"총 {len(detailed_news)}건의 최신 기사를 찾았습니다. 제목을 클릭하면 원문으로 이동합니다.")
            for item in detailed_news:
                st.markdown(f"#### [{item['title']}]({item['link']})")
                st.caption(f"🗞️ {item['source']}  |  🕒 {item['pub_date']}")
                st.markdown("---")
        else:
            st.warning(f"'{news_query}'에 대한 최신 뉴스를 찾지 못했습니다. 다른 키워드로 검색해 보세요.")

# ------------------------------------------
# [화면 B] 초보자 보조지표 공부방
# ------------------------------------------
elif app_mode == "📚 주식 초보 보조지표 공부방":
    st.subheader(f"📚 주식 초보를 위한 {display_name} 보조지표 공부방")
    st.write("어려운 차트 지표, 여기서 쉽게 배우고 직접 눈으로 확인하세요!")
    
    study_col1, study_col2 = st.columns([1.2, 1])
    
    with study_col1:
        target_indicator = st.selectbox("어떤 보조지표를 공부하시겠어요?", [
            "RSI (과열/침체)", "볼린저 밴드 (변동성)", "MACD (추세 방향)", 
            "OBV (세력 자금 흐름)", "일목균형표 (구름대 - 프로 지표)", "ATR (변동폭 - 프로 지표)",
            "스토캐스틱 (단기 과열/침체)"
        ])
        
        fig_study = make_subplots(rows=2, cols=1, shared_xaxes=True, row_heights=[0.7, 0.3])
        fig_study.add_trace(go.Candlestick(x=df.index, open=df['Open'], high=df['High'], low=df['Low'], close=df['Close'], name='주가'), row=1, col=1)
        
        if target_indicator == "볼린저 밴드 (변동성)":
            fig_study.add_trace(go.Scatter(x=df.index, y=df['BB_Upper'], mode='lines', line=dict(color='red', dash='dot'), name='상단(저항)'), row=1, col=1)
            fig_study.add_trace(go.Scatter(x=df.index, y=df['BB_Lower'], mode='lines', line=dict(color='blue', dash='dot'), name='하단(지지)'), row=1, col=1)
            fig_study.add_trace(go.Scatter(x=df.index, y=df['BB_Middle'], mode='lines', line=dict(color='gray'), name='중심선'), row=1, col=1)
        elif target_indicator == "일목균형표 (구름대 - 프로 지표)":
            if 'ISA_9' in df.columns and 'ISB_26' in df.columns:
                fig_study.add_trace(go.Scatter(x=df.index, y=df['ISA_9'], mode='lines', line=dict(width=0), showlegend=False), row=1, col=1)
                fig_study.add_trace(go.Scatter(x=df.index, y=df['ISB_26'], mode='lines', fill='tonexty', fillcolor='rgba(0,200,0,0.15)', line=dict(width=0), name='구름대'), row=1, col=1)
        elif target_indicator == "RSI (과열/침체)":
            fig_study.add_trace(go.Scatter(x=df.index, y=df['RSI_14'], mode='lines', line=dict(color='purple'), name='RSI'), row=2, col=1)
            fig_study.add_hline(y=70, line_dash="dash", line_color="red", row=2, col=1)
            fig_study.add_hline(y=30, line_dash="dash", line_color="blue", row=2, col=1)
        elif target_indicator == "MACD (추세 방향)":
            fig_study.add_trace(go.Scatter(x=df.index, y=df['MACD_12_26_9'], mode='lines', line=dict(color='teal'), name='MACD'), row=2, col=1)
            fig_study.add_trace(go.Scatter(x=df.index, y=df['MACDs_12_26_9'], mode='lines', line=dict(color='orange'), name='시그널'), row=2, col=1)
        elif target_indicator == "OBV (세력 자금 흐름)":
            fig_study.add_trace(go.Scatter(x=df.index, y=df['OBV'], mode='lines', line=dict(color='brown'), name='OBV'), row=2, col=1)
        elif target_indicator == "ATR (변동폭 - 프로 지표)":
            if 'ATRr_14' in df.columns:
                fig_study.add_trace(go.Scatter(x=df.index, y=df['ATRr_14'], mode='lines', line=dict(color='black'), name='ATR'), row=2, col=1)
        elif target_indicator == "스토캐스틱 (단기 과열/침체)":
            if 'STOCHk_14_3_3' in df.columns:
                fig_study.add_trace(go.Scatter(x=df.index, y=df['STOCHk_14_3_3'], mode='lines', line=dict(color='darkgreen'), name='Stoch %K'), row=2, col=1)
                fig_study.add_hline(y=80, line_dash="dash", line_color="red", row=2, col=1)
                fig_study.add_hline(y=20, line_dash="dash", line_color="blue", row=2, col=1)
            
        fig_study.update_layout(margin=dict(l=10, r=10, t=10, b=10), height=550, xaxis_rangeslider_visible=False)
        st.plotly_chart(fig_study, use_container_width=True)

    with study_col2:
        st.markdown("### 📖 지표 완벽 가이드")
        if target_indicator == "RSI (과열/침체)":
            st.info("**RSI (상대강도지수)란?**\n현재 주식이 너무 많이 올랐는지(과매수), 너무 많이 떨어졌는지(과매도)를 보여주는 온도계입니다.")
            st.success("🟢 **매수 시점:** RSI가 **30 밑**으로 떨어졌다가 다시 올라올 때")
            st.error("🔴 **매도 시점:** RSI가 **70 위**로 올라갔을 때")
        elif target_indicator == "일목균형표 (구름대 - 프로 지표)":
            st.info("**일목균형표란?**\n차트에 '구름대'를 그려 현재 추세와 미래의 지지/저항을 한눈에 보여주는 강력 지표입니다.")
            st.success("🟢 **매수 관점:** 주가가 **구름대 위**를 뚫고 올라갔을 때. 든든한 방석(지지선) 역할을 합니다.")
            st.error("🔴 **매도 관점:** 주가가 **구름대 아래**로 파고들면 하락 추세입니다. 뚫기 힘든 천장(저항선)이 됩니다.")
        elif target_indicator == "ATR (변동폭 - 프로 지표)":
            st.info("**ATR (Average True Range)란?**\n하루 동안 주가가 위아래로 얼마나 미친 듯이 움직이는지(변동성)를 보여줍니다.")
            st.success("💡 **활용법:** ATR 수치가 높으면 널뛰기를 한다는 뜻이므로, 손절선을 넉넉하게 잡아야 흔들기에 당하지 않습니다.")
        elif target_indicator == "볼린저 밴드 (변동성)":
            st.info("**볼린저 밴드란?**\n주가의 95%는 상단 선과 하단 선 안에서 움직인다는 통계를 이용한 고속도로입니다.")
            st.success("🟢 **매수 시점:** 캔들이 **하단 선**을 찍고 지지받을 때")
            st.error("🔴 **매도 시점:** 캔들이 **상단 선**에 닿거나 뚫을 때")
        elif target_indicator == "MACD (추세 방향)":
            st.info("**MACD란?**\n단기 이평선과 장기 이평선의 차이를 계산해, 주가의 '추세'가 꺾이는 타이밍을 잡습니다.")
            st.success("🟢 **골든 크로스:** MACD선이 시그널선을 **아래에서 위로** 뚫을 때")
            st.error("🔴 **데드 크로스:** MACD선이 시그널선을 **위에서 아래로** 뚫을 때")
        elif target_indicator == "OBV (세력 자금 흐름)":
            st.info("**OBV란?**\n주가가 오를 때의 거래량은 더하고 내릴 때는 빼서 누적한 선입니다. 세력의 매집을 포착합니다.")
            st.success("🟢 **긍정적 신호:** 주가는 떨어지는데 **OBV 선은 버티거나 오를 때** (매집 중)")
        elif target_indicator == "스토캐스틱 (단기 과열/침체)":
            st.info("**스토캐스틱이란?**\n최근 N일간의 최고가와 최저가 범위 중 현재 주가가 어느 위치에 있는지 백분율로 나타냅니다.")
            st.success("🟢 **매수 시점:** **20 이하** 침체권에서 고개를 들 때")
            st.error("🔴 **매도 시점:** **80 이상** 과열권에서 꺾일 때")

# ------------------------------------------
# [화면 C] 과거 시나리오 복기 및 비교
# ------------------------------------------
elif app_mode == "🗓️ 과거 시나리오 복기 및 비교":
    st.subheader("🗓️ 과거 시나리오 복기 및 다중 시점 비교")
    history_data = load_history()
    
    if not history_data:
        st.write("⚠️ 아직 저장된 스냅샷이 없습니다. '실시간 분석 모드'에서 강세 vs 약세 토론 후 저장해 주세요.")
    elif len(history_data) == 1:
        only_key = list(history_data.keys())[0]
        past = history_data[only_key]
        diff_pct = ((current_price - past['price']) / past['price']) * 100 if past['price'] > 0 else 0
        st.info("💡 현재 저장된 기록이 1개입니다. 2개 이상 저장하면 두 시점 간 입체 비교도 활성화됩니다.")
        c_m1, c_m2 = st.columns(2)
        c_m1.metric(f"저장 당시 주가 ({only_key})", f"{past['price']:,} {currency_symbol}")
        c_m2.metric("현재 주가", f"{current_price:,} {currency_symbol}", f"{diff_pct:+.2f}%")
        st.text_area("저장된 계획서", past['final_dec'], height=220, disabled=True)
    else:
        st.markdown("### 🔍 과거 시나리오 입체 비교 분석")
        comp_col1, comp_col2 = st.columns(2)
        
        with comp_col1:
            rec1 = st.selectbox("비교 시점 1 선택", list(history_data.keys())[::-1], key="rec1")
            past1 = history_data[rec1]
            st.metric("저장 당시 주가 (시점 1)", f"{past1['price']:,} {currency_symbol}")
            st.text_area("시점 1: AI 최종 의견 및 조건", past1['final_dec'], height=250, disabled=True)
            
        with comp_col2:
            rec2 = st.selectbox("비교 시점 2 선택", list(history_data.keys())[::-1], index=1, key="rec2")
            past2 = history_data[rec2]
            diff = past2['price'] - past1['price']
            diff_pct = (diff / past1['price']) * 100 if past1['price'] > 0 else 0
            st.metric("저장 당시 주가 (시점 2)", f"{past2['price']:,} {currency_symbol}", f"{diff_pct:.2f}% (시점 1 대비)")
            st.text_area("시점 2: AI 최종 의견 및 조건", past2['final_dec'], height=250, disabled=True)

        if st.button("🤖 두 시점 간의 변화 입체 분석하기", type="primary"):
            with st.spinner("분석 중입니다..."):
                try:
                    llm = ChatOpenAI(model="gpt-4o-mini", temperature=0.2)
                    compare_prompt = PromptTemplate.from_template(
                        "사후 검증 AI입니다. 동일 종목에 대한 두 시점의 분석 기록을 비교하세요.\n"
                        "종목명: {name}\n[시점 1] 주가: {price1} / AI 의견: {dec1}\n[시점 2] 주가: {price2} / AI 의견: {dec2}\n\n"
                        "주가와 전략 판단이 어떻게 변했는지 논리 변화 위주로 3줄 요약."
                    )
                    compare_result = (compare_prompt | llm).invoke({
                        "name": display_name, "price1": past1['price'], "dec1": past1['final_dec'],
                        "price2": past2['price'], "dec2": past2['final_dec']
                    }).content
                    st.info(compare_result)
                except Exception as e:
                    st.error(f"오류: {e}")

# ------------------------------------------
# [화면 D] v2.6 🧪 전략 검증실 = 과거 검증(백테스트) + 실전 모의투자(전진 테스트)
# ------------------------------------------
elif app_mode == "🧪 전략 검증실":
    st.subheader(f"🧪 전략 검증실 · {display_name}")
    st.caption("규칙을 과거 차트로 먼저 시험해 보고(과거 검증), 통과한 규칙만 모의 계좌로 지금 시장에서 굴려 봅니다(실전 모의투자).")
    bt_tab, fut_tab, paper_tab = st.tabs(["📈 과거 검증 (백테스트)", "🔮 미래 시나리오", "💰 실전 모의투자 (보유·수익 현황)"])

    with bt_tab:
        def _card(title, big, sub, color="#E6EDF3"):
            return (f"<div style='padding:14px 16px;border-radius:12px;background:#161B22;height:100%'>"
                    f"<div style='color:#8B96A3;font-size:13px'>{title}</div>"
                    f"<div style='font-size:24px;font-weight:800;color:{color};margin:2px 0'>{big}</div>"
                    f"<div style='color:#B8C2CE;font-size:13px;line-height:1.5'>{sub}</div></div>")

        def _step(num, text):
            st.markdown(f"<div style='font-size:16px;font-weight:700;margin:10px 0 4px'>"
                        f"<span style='display:inline-block;width:26px;height:26px;border-radius:13px;background:#F5C451;color:#111;"
                        f"text-align:center;line-height:26px;margin-right:8px'>{num}</span>{text}</div>", unsafe_allow_html=True)

        st.caption("내가 정한 매매 규칙을 지난 몇 년 차트에 그대로 적용해 보는 곳이에요. 클릭 세 번이면 돼요.")
        s1, s2 = st.columns([1, 2], gap="large")
        with s1:
            _step(1, "종목")
            st.markdown(f"<div style='padding:12px 14px;border-radius:10px;background:#161B22'>"
                        f"<b style='font-size:18px'>{display_name}</b><br>"
                        f"<span style='color:#8B96A3;font-size:13px'>다른 종목은 왼쪽 '종목명 검색'에서 바꿔요</span></div>",
                        unsafe_allow_html=True)
            bt_years = st.radio("기간", [1, 3, 5], index=1, horizontal=True, format_func=lambda y: f"최근 {y}년", key="bt_years")
        with s2:
            _step(2, "투자 스타일")
            bt_strategy = st.radio(
                "스타일", list(BT_PRESETS.keys()), horizontal=True, key="bt_strategy", label_visibility="collapsed")
            if bt_strategy.startswith("⚡"):
                st.caption("⚡ **단타**: 최근 20일 고점을 거래량과 함께 뚫는 날 사요. 2배 수익 구간에서 절반 팔고, 3일 안에 안 오르거나 손절선에 닿으면 바로 정리해요. 며칠~몇 주 보유.")
            else:
                st.caption("🌳 **장기**: 상승 추세 종목이 20일선 위로 올라설 때 사서, 50일선 아래로 무너질 때까지 들고 가요. 몇 주~몇 달 보유.")

        preset = BT_PRESETS[bt_strategy]
        bt_cfg = {"strategy": bt_strategy}
        with st.expander("⚙️ 고급 설정 (몰라도 돼요: 조건 켜고 끄기 · 투자 비중 · 기준 점수)", expanded=False):
            a1, a2, a3, a4 = st.columns(4)
            bt_cfg["weight"] = a1.slider("1회 투자 비중 (%)", 10, 100, 100, step=10, key="bt_weight",
                                         help="계좌의 몇 %를 한 번에 넣을지. 100%면 '그냥 보유'와 바로 비교하기 쉬워요. 실전 안전장치는 종목당 20%") / 100
            bt_cfg["vcp_min"] = a2.slider("VCP 최소 점수", 0, 100, 50, step=5, key="bt_vcp")
            bt_cfg["vol_mult"] = a3.slider("거래량 배수", 1.0, 3.0, 1.5, step=0.1, key="bt_vol")
            bt_cfg["cash"] = a4.number_input("시작 자금", min_value=1_000_000, value=int(C.START_CASH), step=1_000_000, key="bt_cash")
            g1, g2 = st.columns(2)
            with g1:
                for key in ["market", "stock", "timing"]:
                    bt_cfg[key] = st.checkbox(BT_STEP_LABELS[key], value=preset[key], key=f"bt_{key}_{bt_strategy}")
                st.checkbox(BT_STEP_LABELS["reject"], value=False, disabled=True, key="bt_reject",
                            help="날짜별 과거 공시·수급 기록이 없어 과거 검증에서는 끕니다. 실시간 분석에서는 적용돼요.")
            with g2:
                for key in ["stop", "half", "trail", "three"]:
                    bt_cfg[key] = st.checkbox(BT_STEP_LABELS[key], value=preset[key], key=f"bt_{key}_{bt_strategy}")
            do_cmp = st.button("🔬 조건을 하나씩 끄고 결과 비교하기", use_container_width=True,
                               help="어떤 조건이 결과를 좋게/나쁘게 만드는지 표로 보여줘요.")
            st.caption("비용 반영: 수수료 0.015%(사고팔 때 각각) · 매도세 0.20%(한국) · 체결 미끄러짐 0.1%. 신호는 그날 종가로 보고 다음 날 시가에 사요.")

        _step(3, "돌려 보기")
        do_run = st.button(f"▶️ {display_name} · 최근 {bt_years}년 · {bt_strategy.split(' (')[0]} 시뮬레이션 시작", type="primary", use_container_width=True)

        if do_run or do_cmp:
            bt_is_kr = safety.is_kr(user_input_ticker)
            bt_index_sym = "^KS11" if user_input_ticker.endswith(".KS") else ("^KQ11" if user_input_ticker.endswith(".KQ") else "^IXIC")
            start_date = (pd.Timestamp(datetime.now().date()) - pd.DateOffset(years=bt_years)).normalize()
            with st.spinner("과거 시세를 받아 규칙대로 사고팔아 보는 중... (처음엔 30초 정도 걸려요)"):
                try:
                    bt_raw, bt_src = bt_load_daily(user_input_ticker, bt_years)
                    bt_d = bt_prepare(bt_raw, start_date)
                    try:
                        bt_idx, _ = bt_load_daily(bt_index_sym, bt_years)
                        bt_mkt = bt_market_flags(bt_idx, start_date)
                    except Exception:
                        bt_mkt = {}
                    res = run_backtest(bt_d, bt_mkt, start_date, bt_cfg, bt_is_kr)
                    cmp_rows = []
                    if do_cmp and res:
                        def _row(name, r):
                            return {"설정": name, "총수익률(%)": round(r["total_ret"], 1), "승률(%)": round(r["win_rate"], 1),
                                    "최악 낙폭(%)": round(r["mdd"], 1), "거래 수": r["n"]}
                        cmp_rows.append(_row("지금 설정 그대로", res))
                        for key in ["market", "stock", "timing", "stop", "half", "trail", "three"]:
                            if bt_cfg[key]:
                                r2 = run_backtest(bt_d, bt_mkt, start_date, {**bt_cfg, key: False}, bt_is_kr)
                                if r2:
                                    cmp_rows.append(_row(f"{BT_STEP_LABELS[key].split(':')[0]} 끔", r2))
                        r3 = run_backtest(bt_d, bt_mkt, start_date, {**bt_cfg, "market": False, "stock": False, "timing": False}, bt_is_kr)
                        if r3:
                            cmp_rows.append(_row("①②③ 모두 끔 (아무 때나 매수)", r3))
                    st.session_state.bt_result = {
                        "res": res, "cmp": cmp_rows, "src": bt_src, "name": display_name, "years": bt_years,
                        "strategy": bt_strategy, "cfg": dict(bt_cfg), "no_mkt": bt_cfg["market"] and not bt_mkt,
                        "price": bt_d.loc[bt_d.index >= start_date, "Close"], "outlook": bt_similar_outlook(bt_d)}
                except Exception as e:
                    st.session_state.bt_result = None
                    st.error(f"과거 시세를 불러오지 못했어요: {e}")

        bt_out = st.session_state.get("bt_result")
        if bt_out and bt_out.get("res") and bt_out["name"] == display_name:
            res, cfg_used = bt_out["res"], bt_out["cfg"]
            start_cash = float(cfg_used["cash"])
            story, learn, warn = bt_story(res, cfg_used, bt_out["years"])
            st.markdown("---")
            st.markdown(f"### 📋 결과: {bt_out['name']} · 최근 {bt_out['years']}년 · {bt_out['strategy']}")
            if bt_out.get("no_mkt"):
                st.caption("ℹ️ 지수 데이터를 못 받아 ① 시장 필터는 이번에 빠졌어요.")
            st.markdown(f"<div style='padding:18px 20px;border-radius:12px;background:#171C24;border:1px solid #2E3542;"
                        f"font-size:17px;line-height:1.7'>{story}</div>", unsafe_allow_html=True)

            better = res["total_ret"] >= res["hold_ret"]
            k1, k2, k3, k4 = st.columns(4)
            k1.markdown(_card("💰 최종 금액", _won(res["equity"].iloc[-1]),
                              f"그냥 보유했다면 {_won(res['hold'].iloc[-1])}<br>"
                              f"<span style='color:{'#7EE2A8' if better else '#FF8A80'}'>보유보다 {abs(res['total_ret'] - res['hold_ret']):.1f}%p "
                              f"{'좋았어요' if better else '나빴어요'}</span>",
                              "#FF6B6B" if res["total_ret"] >= 0 else "#6FA8FF"), unsafe_allow_html=True)
            wins = round(res["win_rate"] / 10) if res["n"] else 0
            k2.markdown(_card("🎯 이긴 비율 (승률)", f"{res['win_rate']:.0f}%",
                              f"10번 사면 약 {wins}번은 수익으로 끝났어요<br>이길 때 평균 {res['avg_win']:+.1f}% · 질 때 {res['avg_loss']:+.1f}%"),
                        unsafe_allow_html=True)
            k3.markdown(_card("📉 가장 많이 빠졌을 때 (MDD)", f"{res['mdd']:.1f}%",
                              f"{_won(start_cash)}이 한때 {_won(start_cash * (1 + res['mdd'] / 100))}까지 줄었어요<br>"
                              f"그냥 보유는 {res['hold_mdd']:.1f}%까지 빠졌어요",
                              "#7EE2A8" if res["mdd"] > res["hold_mdd"] else "#FF8A80"), unsafe_allow_html=True)
            k4.markdown(_card("🔁 매매 횟수", f"{res['n']}번",
                              f"{bt_out['years']}년 중 {res['exposure']:.0f}%의 날만 주식을 들고 있었고<br>나머지는 현금으로 기다렸어요"),
                        unsafe_allow_html=True)

            st.markdown("#### 📈 내 돈이 어떻게 변했나 (시작 = 0%)")
            eq_pct = (res["equity"] / start_cash - 1) * 100
            hold_pct = (res["hold"] / start_cash - 1) * 100
            fig_bt = go.Figure()
            fig_bt.add_trace(go.Scatter(x=hold_pct.index, y=hold_pct, mode="lines", name="그냥 사서 보유",
                                        line=dict(color="#7C8796", width=1.5, dash="dot")))
            fig_bt.add_trace(go.Scatter(x=eq_pct.index, y=eq_pct, mode="lines", name="내 규칙대로",
                                        line=dict(color="#F5C451", width=3)))
            fig_bt.add_hline(y=0, line_color="#3A4250", line_width=1)
            fig_bt.update_layout(height=380, margin=dict(l=5, r=5, t=10, b=5), yaxis_ticksuffix="%",
                                 legend=dict(orientation="h", y=1.08, x=0), hovermode="x unified")
            st.plotly_chart(fig_bt, use_container_width=True)

            lc, wc = st.columns(2)
            lc.markdown("<div style='font-size:16px;font-weight:700;margin-bottom:6px'>✅ 이번 결과로 알 수 있는 것</div>"
                        + "".join(f"<div style='padding:10px 12px;margin-bottom:8px;border-radius:10px;background:#12301F;color:#D5F5E3;font-size:14px;line-height:1.6'>{x}</div>" for x in learn),
                        unsafe_allow_html=True)
            wc.markdown("<div style='font-size:16px;font-weight:700;margin-bottom:6px'>⚠️ 조심할 점</div>"
                        + "".join(f"<div style='padding:10px 12px;margin-bottom:8px;border-radius:10px;background:#2A2410;color:#F7E7B4;font-size:14px;line-height:1.6'>{x}</div>" for x in warn),
                        unsafe_allow_html=True)

            ol = bt_out.get("outlook")
            st.markdown("#### 🔮 지금과 비슷했던 과거 이후, 한 달(20거래일) 동안의 흐름")
            if ol:
                state_txt = (f"지금 {bt_out['name']}은(는) 50일선 {'위' if ol['above50'] else '아래'}, RSI {ol['rsi']:.0f}, "
                             f"최근 20일 {ol['ret20']:+.1f}%예요. 과거에 이와 비슷했던 날이 <b>{ol['n']}번</b> 있었어요"
                             + (" (조건을 조금 넓혀서 찾음)" if ol["loose"] else "") + ".")
                o1, o2 = st.columns([1, 1.4], gap="large")
                with o1:
                    st.markdown(
                        f"<div style='font-size:14px;line-height:1.7;color:#D5DCE4'>{state_txt}<br><br>"
                        f"그 뒤 한 달 동안:<br>"
                        f"• <b>오른 경우 {ol['up_prob']:.0f}%</b> / 내린 경우 {100 - ol['up_prob']:.0f}%<br>"
                        f"• 보통(중간값) <b>{ol['median']:+.1f}%</b><br>"
                        f"• 10번 중 8번은 <b>{ol['p10']:+.1f}% ~ {ol['p90']:+.1f}%</b> 사이<br><br>"
                        f"<span style='color:#8B96A3;font-size:13px'>그래프의 띠가 넓을수록 결과가 들쭉날쭉했다는 뜻이에요. "
                        f"예언이 아니라 '과거에 이런 모양이었다'는 참고 자료예요."
                        + (f" 표본이 {ol['n']}번뿐이라 쉽게 바뀔 수 있어요." if ol["n"] < 20 else "") + "</span></div>",
                        unsafe_allow_html=True)
                with o2:
                    xs = list(range(ol["horizon"] + 1))
                    fig_ol = go.Figure()
                    fig_ol.add_trace(go.Scatter(x=xs, y=ol["band_hi"], mode="lines", line=dict(width=0), showlegend=False, hoverinfo="skip"))
                    fig_ol.add_trace(go.Scatter(x=xs, y=ol["band_lo"], mode="lines", line=dict(width=0), fill="tonexty",
                                                fillcolor="rgba(245,196,81,0.18)", name="10번 중 8번이 들어간 범위"))
                    fig_ol.add_trace(go.Scatter(x=xs, y=ol["band_mid"], mode="lines", line=dict(color="#F5C451", width=2.5), name="보통(중간값)"))
                    fig_ol.add_hline(y=0, line_color="#3A4250", line_width=1)
                    fig_ol.update_layout(height=300, margin=dict(l=5, r=5, t=10, b=5), yaxis_ticksuffix="%",
                                         xaxis_title="오늘부터 며칠 뒤 (거래일)", legend=dict(orientation="h", y=1.12, x=0))
                    st.plotly_chart(fig_ol, use_container_width=True)
            else:
                st.caption("지금과 비슷했던 과거 날이 5번이 안 돼서 흐름을 보여주기 어려워요. 기간을 5년으로 늘려 보세요.")

            if bt_out.get("cmp"):
                st.markdown("#### 🔬 조건을 하나씩 껐을 때")
                st.caption("어떤 조건을 끄면 수익이 늘고 낙폭도 커지는지 보세요. 수익만 보지 말고 '최악 낙폭'을 같이 봐야 해요.")
                st.dataframe(pd.DataFrame(bt_out["cmp"]), use_container_width=True, hide_index=True)

            with st.expander(f"📜 매매 기록 {res['n']}건 · 언제 사고팔았는지 차트로 보기", expanded=False):
                fig_tr = go.Figure()
                fig_tr.add_trace(go.Scatter(x=bt_out["price"].index, y=bt_out["price"], mode="lines", line=dict(color="#9BA7B4", width=1.2), name="종가"))
                if res["buys"]:
                    fig_tr.add_trace(go.Scatter(x=[b[0] for b in res["buys"]], y=[b[1] for b in res["buys"]], mode="markers",
                                                marker=dict(symbol="triangle-up", size=11, color="#E0484A"), name="매수"))
                if res["sells"]:
                    fig_tr.add_trace(go.Scatter(x=[s_[0] for s_ in res["sells"]], y=[s_[1] for s_ in res["sells"]], mode="markers",
                                                text=[s_[2] for s_ in res["sells"]], marker=dict(symbol="triangle-down", size=11, color="#2F6BDB"), name="매도"))
                fig_tr.update_layout(height=320, margin=dict(l=5, r=5, t=10, b=5), legend=dict(orientation="h", y=1.1, x=0))
                st.plotly_chart(fig_tr, use_container_width=True)
                if res["n"]:
                    st.dataframe(res["trades"], use_container_width=True, hide_index=True)
                st.caption(f"데이터 출처: {bt_out['src']}")

    with fut_tab:
        st.caption("과거 차트의 실제 움직임 조각들을 무작위로 이어 붙여 '있을 법한 미래'를 수백 개 만들고, 그 위에 우리 매매 규칙을 적용해 봐요.")
        f1, f2, f3 = st.columns([1.2, 1, 1.3], gap="large")
        with f1:
            _step(1, "스타일")
            fut_style = st.radio("스타일", list(BT_PRESETS.keys()), horizontal=True, key="fut_style", label_visibility="collapsed")
        with f2:
            _step(2, "얼마나 먼 미래까지")
            fut_h = st.radio("기간", [63, 126], horizontal=True, key="fut_h", label_visibility="collapsed",
                             format_func=lambda h: "3개월" if h == 63 else "6개월")
        with f3:
            _step(3, "어떤 과거로 섞을까")
            fut_sim = st.radio("섞는 방식", ["최근 5년 전체", "지금과 비슷한 국면만"], horizontal=True, key="fut_sim",
                               label_visibility="collapsed",
                               help="'비슷한 국면만'은 지금처럼 50일선 위/아래·장기 추세가 같았던 시기의 움직임만 섞어요.")
        if st.button(f"🔮 {display_name} 가상 미래 300개 만들고 규칙 적용하기", type="primary", use_container_width=True):
            fpre = BT_PRESETS[fut_style]
            fcfg = {"strategy": fut_style, "weight": 1.0, "cash": float(C.START_CASH),
                    "vcp_min": st.session_state.get("bt_vcp", 50), "vol_mult": st.session_state.get("bt_vol", 1.5)}
            for key in ["market", "stock", "timing", "stop", "half", "trail", "three"]:
                fcfg[key] = st.session_state.get(f"bt_{key}_{fut_style}", fpre[key])
            idx_sym = "^KS11" if user_input_ticker.endswith(".KS") else ("^KQ11" if user_input_ticker.endswith(".KQ") else "^IXIC")
            with st.spinner("과거 5년 움직임을 섞어 가상 미래를 만드는 중... (20~40초)"):
                try:
                    f_raw, _ = bt_load_daily(user_input_ticker, 5)
                    try:
                        f_idx, _ = bt_load_daily(idx_sym, 5)
                    except Exception:
                        f_idx = None
                    sc = run_future_scenarios(f_raw, f_idx, fut_h, fut_sim != "최근 5년 전체", fcfg, safety.is_kr(user_input_ticker))
                    st.session_state.fut_result = {"sc": sc, "name": display_name, "style": fut_style, "sim_req": fut_sim}
                except Exception as e:
                    st.session_state.fut_result = None
                    st.error(f"시세를 불러오지 못했어요: {e}")

        fr = st.session_state.get("fut_result")
        if fr and fr.get("name") == display_name:
            sc = fr["sc"]
            if not sc:
                st.warning("과거 데이터가 부족해서 가상 미래를 만들지 못했어요.")
            else:
                st.markdown("---")
                st.markdown(f"<div style='padding:18px 20px;border-radius:12px;background:#171C24;border:1px solid #2E3542;"
                            f"font-size:17px;line-height:1.7'>{scenario_story(sc, fr['style'].split(' (')[0])}</div>",
                            unsafe_allow_html=True)
                if fr["sim_req"] != "최근 5년 전체" and not sc["similar"]:
                    st.caption("ℹ️ 지금과 비슷한 국면이 과거에 많지 않아 5년 전체 움직임으로 섞었어요.")
                if not sc["has_idx"]:
                    st.caption("ℹ️ 지수 데이터를 못 받아 ① 시장 필터는 빼고 계산했어요.")

                st.markdown("#### 🌫️ 앞으로 주가가 갈 수 있는 길들")
                xs = sc["dates"]
                base_px = sc["last_close"]
                fig_f = go.Figure()
                fig_f.add_trace(go.Scatter(x=sc["hist"].index, y=sc["hist"], mode="lines", line=dict(color="#E6EDF3", width=2), name="지금까지 (실제)"))
                fig_f.add_trace(go.Scatter(x=xs, y=base_px * (1 + sc["band_hi"] / 100), mode="lines", line=dict(width=0), showlegend=False, hoverinfo="skip"))
                fig_f.add_trace(go.Scatter(x=xs, y=base_px * (1 + sc["band_lo"] / 100),
                                           mode="lines", line=dict(width=0), fill="tonexty", fillcolor="rgba(245,196,81,0.16)", name="100번 중 80번이 들어간 범위"))
                for k, pth in enumerate(sc["samples"]):
                    fig_f.add_trace(go.Scatter(x=xs, y=base_px * (1 + pth / 100), mode="lines", line=dict(color="#7C8796", width=1),
                                               opacity=0.55, name="가상 미래 예시" if k == 0 else None, showlegend=(k == 0)))
                fig_f.add_trace(go.Scatter(x=xs, y=base_px * (1 + sc["band_mid"] / 100), mode="lines", line=dict(color="#F5C451", width=3), name="보통(중간값)"))
                fig_f.update_layout(height=400, margin=dict(l=5, r=5, t=10, b=5), legend=dict(orientation="h", y=1.1, x=0), hovermode="x unified")
                st.plotly_chart(fig_f, use_container_width=True)

                r, h = sc["rule"], sc["hold"]
                st.markdown(f"#### ⚖️ 규칙대로 vs 그냥 보유 (가상 미래 {sc['n']}개 결과)")
                cA, cB = st.columns(2)
                for colx, title, dd, extra in [(cA, f"📏 {fr['style'].split(' (')[0]} 규칙대로", r, f"평균 {r['trades']:.1f}번 매매"),
                                               (cB, "🧺 그냥 사서 보유", h, "중간에 팔지 않음")]:
                    colx.markdown(
                        f"<div style='padding:16px 18px;border-radius:12px;background:#161B22'>"
                        f"<div style='font-size:16px;font-weight:700;margin-bottom:8px'>{title}</div>"
                        f"<div style='display:grid;grid-template-columns:1fr 1fr;gap:10px;font-size:14px'>"
                        f"<div><div style='color:#8B96A3;font-size:12px'>100번 중 이익</div><b style='font-size:22px'>{dd['win']:.0f}번</b></div>"
                        f"<div><div style='color:#8B96A3;font-size:12px'>보통 결과</div><b style='font-size:22px;color:{'#FF6B6B' if dd['med'] >= 0 else '#6FA8FF'}'>{dd['med']:+.1f}%</b></div>"
                        f"<div><div style='color:#8B96A3;font-size:12px'>나쁜 경우 (하위 10%)</div><b style='color:#6FA8FF'>{dd['p10']:+.1f}%</b></div>"
                        f"<div><div style='color:#8B96A3;font-size:12px'>좋은 경우 (상위 10%)</div><b style='color:#FF6B6B'>{dd['p90']:+.1f}%</b></div>"
                        f"<div><div style='color:#8B96A3;font-size:12px'>중간에 가장 많이 빠진 폭 (보통)</div><b>{dd['mdd']:.1f}%</b></div>"
                        f"<div><div style='color:#8B96A3;font-size:12px'>매매</div><b>{extra}</b></div></div></div>",
                        unsafe_allow_html=True)
                if r.get("bought") is not None:
                    _bw = (f"산 경우만 보면 이긴 비율 <b>{r['b_win']:.0f}%</b> · 보통 <b>{r['b_med']:+.1f}%</b> · 나쁜 경우 <b>{r['b_p10']:+.1f}%</b>"
                           if r.get("b_win") is not None else "한 번도 사지 않았어요")
                    st.markdown(f"<div style='padding:10px 14px;border-radius:10px;background:#1B2230;font-size:14px;margin-top:6px'>"
                                f"🔎 <b>'100번 중 이익'을 나눠 보면</b> — 규칙이 산 미래 <b>{r['bought']:.0f}개</b> / 안 산 미래 {100 - r['bought']:.0f}개는 <b>0% (현금 보유)</b>. "
                                f"{_bw}</div>", unsafe_allow_html=True)

                fig_d = go.Figure()
                fig_d.add_trace(go.Histogram(x=h["all"], name="그냥 보유", marker_color="#7C8796", opacity=0.6, nbinsx=40))
                fig_d.add_trace(go.Histogram(x=r["all"], name="규칙대로", marker_color="#F5C451", opacity=0.75, nbinsx=40))
                fig_d.add_vline(x=0, line_color="#E6EDF3", line_width=1)
                fig_d.update_layout(barmode="overlay", height=280, margin=dict(l=5, r=5, t=10, b=5), xaxis_ticksuffix="%",
                                    xaxis_title="가상 미래 끝에서의 수익률 (왼쪽 = 손해, 오른쪽 = 이익)", yaxis_title="가상 미래 수",
                                    legend=dict(orientation="h", y=1.12, x=0))
                st.plotly_chart(fig_d, use_container_width=True)
                st.caption("막대가 0% 선 오른쪽에 많을수록 이익인 미래가 많다는 뜻이에요. 노란 막대가 좁게 모여 있으면 결과가 안정적인 거예요.")

                st.warning("⚠️ **이건 예측이 아니에요.** 과거 5년의 실제 움직임 조각을 섞어 만든 '가정'이에요. "
                           "실적 발표·금리·전쟁처럼 과거에 없던 일은 들어 있지 않고, 과거보다 더 크게 빠질 수도 있어요. "
                           "'이 규칙이 여러 상황에서 대체로 어떻게 행동하는지' 감을 잡는 용도로만 쓰세요.")

        st.markdown("---")
        st.markdown("#### 📥 스캐너 결과 불러와서 한꺼번에 보기")
        st.caption("'🎯 스윙·VCP 스캐너'에서 걸러진 종목 전부에 같은 계산을 돌려 한 줄 표로 비교해요.")
        render_batch_section(scan_items_from_state(), "lab_batch")

    with paper_tab:
        port = st.session_state.portfolio
        show_risk_banner()
        st.caption("과거 검증을 통과한 규칙을 **지금 시장에서** 가짜 돈으로 굴려 보는 곳이에요. 주문은 '📊 실시간 분석 모드' 오른쪽 패널에서 해요.")

        pv_prices = dict(risk_prices)
        if display_name not in pv_prices:
            pv_prices[display_name] = current_price
        pv_rows, pv_value, pv_cost = [], 0.0, 0.0
        for h_name, h in port["holdings"].items():
            if h.get("qty", 0) <= 0:
                continue
            px = pv_prices.get(h_name)
            px_ok = px is not None
            px = float(px) if px_ok else float(h["avg_price"])
            val, cost = h["qty"] * px, h["qty"] * h["avg_price"]
            pv_value += val
            pv_cost += cost
            pv_rows.append({"종목": h_name, "수량": h["qty"], "평단": round(h["avg_price"], 2),
                            "현재가": round(px, 2) if px_ok else "시세 없음(평단 표시)",
                            "평가손익": round(val - cost), "수익률(%)": round((px / h["avg_price"] - 1) * 100, 2) if h["avg_price"] else 0.0,
                            "손절가": round(h.get("sl", 0), 2), "목표가": round(h.get("tp", 0), 2), "방식": h.get("mode", "-")})
        pv_equity = port["cash"] + pv_value
        pv_start = float(port.get("start_cash", C.START_CASH))

        today_key = datetime.now().strftime("%Y-%m-%d")
        eq_log = port.setdefault("equity_log", {})
        if eq_log.get(today_key) != round(pv_equity):
            eq_log[today_key] = round(pv_equity)
            safety.save_portfolio(port)

        p1, p2, p3, p4 = st.columns(4)
        p1.metric("총자산", f"{int(pv_equity):,}원", f"{(pv_equity / pv_start - 1) * 100:+.2f}% (시작 {int(pv_start):,}원)")
        p2.metric("현금", f"{int(port['cash']):,}원", f"비중 {port['cash'] / pv_equity * 100:.0f}%" if pv_equity else None, delta_color="off")
        p3.metric("보유 평가손익", f"{int(pv_value - pv_cost):+,}원")
        p4.metric("보유 종목 수", f"{len(pv_rows)}개")

        if len(eq_log) >= 2:
            eq_s = pd.Series(eq_log).sort_index()
            eq_s.index = pd.to_datetime(eq_s.index)
            fig_eq = go.Figure(go.Scatter(x=eq_s.index, y=eq_s.values, mode="lines+markers", line=dict(color="#F5C451")))
            fig_eq.update_layout(height=260, margin=dict(l=5, r=5, t=10, b=5))
            st.markdown("**📈 내 모의 계좌 자산 변화** (이 화면을 연 날마다 기록)")
            st.plotly_chart(fig_eq, use_container_width=True)
        else:
            st.caption("📈 자산 변화 그래프는 이 화면을 다른 날에도 열면 날짜별로 쌓여서 그려져요.")

        st.markdown("**📦 보유 종목**")
        if pv_rows:
            st.dataframe(pd.DataFrame(pv_rows), use_container_width=True, hide_index=True)
        else:
            st.caption("보유 종목이 없어요. 실시간 분석 화면 오른쪽 '🛒 반자동 주문'에서 매수해 보세요.")

        with st.expander(f"✋ {display_name} 수량 지정 수동 주문 · AI 간편 브리핑", expanded=False):
            holdings = port['holdings'].get(display_name, {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"})
            if st.button("🤖 AI 간편 매매 브리핑 받기"):
                with st.spinner("분석 중..."):
                    try:
                        llm = ChatOpenAI(model="gpt-4o-mini", temperature=0.3)
                        brief = (PromptTemplate.from_template("현재 주가, 매크로 시장 상태, VCP 점수, 수급, 공시를 바탕으로 모의 매수/매도 관점을 3줄 요약. 데이터: {data}") | llm).invoke({"data": market_data}).content
                        st.info(brief)
                    except Exception:
                        st.error("AI 오류")
            order_qty = st.number_input("주문 수량 (주)", min_value=1, value=1, step=1)
            total_price = order_qty * current_price
            st.write(f"**예상 체결 금액:** {total_price:,.2f} {currency_symbol}")
            btn_col1, btn_col2 = st.columns(2)
            tr_kr = safety.is_kr(user_input_ticker)
            if tr_kr:
                tr_plan, tr_gate = safety.plan_buy(
                    port=port, state=risk_state, name=display_name, ticker=user_input_ticker, price=current_price,
                    stop=stop_loss, daily=risk_daily.get(user_input_ticker), prices=risk_prices,
                    breaker=risk_breaker, regime=risk_regime, now=risk_now)
                st.caption(f"🛡️ 게이트 {tr_gate.decision} · 사이저 한도 {tr_plan.qty}주 ({tr_plan.binding}) · 손절 {fmt_price(tr_plan.stop)}")
                for b in tr_gate.blocks + tr_gate.reviews:
                    st.caption(f"• {b}")
            if tr_kr and btn_col1.button("🔴 매수", type="primary", key="tr_buy_kr"):
                if tr_gate.decision != "GO":
                    st.error(f"주문 전 게이트 {tr_gate.decision}: 매수할 수 없습니다. (검토가 필요한 경우 실시간 분석 → 반자동 주문에서 진행)")
                else:
                    tr_plan.qty = min(order_qty, tr_plan.qty)
                    err = safety.execute_buy(port=port, state=risk_state, name=display_name, ticker=user_input_ticker,
                                             plan=tr_plan, mode="수동 주문", now=risk_now, fmt=fmt_price,
                                             daily=risk_daily.get(user_input_ticker))
                    if err: st.error(err)
                    else:
                        st.success(f"{tr_plan.qty}주 매수 완료!")
                        time.sleep(0.5); st.rerun()
            if (not tr_kr) and btn_col1.button("🔴 매수", type="primary"):
                if port['cash'] >= total_price:
                    port['cash'] -= total_price
                    new_qty = holdings['qty'] + order_qty
                    new_avg = ((holdings['qty'] * holdings['avg_price']) + total_price) / new_qty
                    port['holdings'][display_name] = {"qty": new_qty, "avg_price": new_avg, "tp": take_profit, "sl": stop_loss, "mode": "수동 주문"}
                    safety.save_portfolio(port)
                    st.success(f"{order_qty}주 매수 완료!")
                    time.sleep(0.5); st.rerun()
                else: st.error("예수금 부족.")
            if btn_col2.button("🔵 매도"):
                if tr_kr and holdings['qty'] >= order_qty:
                    pnl = safety.execute_sell(port=port, state=risk_state, name=display_name, qty=order_qty,
                                              price=current_price, reason="수동 매도", now=risk_now, fmt=fmt_price)
                    st.success(f"{order_qty}주 매도 완료! (손익 {pnl:+,.0f}원)")
                    time.sleep(0.5); st.rerun()
                elif holdings['qty'] >= order_qty:
                    port['cash'] += total_price
                    port['holdings'][display_name]['qty'] -= order_qty
                    if port['holdings'][display_name]['qty'] == 0:
                        port['holdings'][display_name] = {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"}
                    safety.save_portfolio(port)
                    st.success(f"{order_qty}주 매도 완료!")
                    time.sleep(0.5); st.rerun()
                else: st.error("수량 부족.")

        if port["history"]:
            st.markdown("**📜 전체 체결 및 자동 청산 기록**")
            st.dataframe(pd.DataFrame(port["history"][::-1]), use_container_width=True, hide_index=True)

# ------------------------------------------
# [화면 8] v2.4 리스크 관리실
# ------------------------------------------
elif app_mode == "🔄 보유 vs 갈아타기":
    render_swap_page()

elif app_mode == "⚙️ 내 매매기준":
    render_my_rules_page()

elif app_mode == "🛡️ 리스크 관리실":
    st.subheader("🛡️ 리스크 관리실 (서킷브레이커 · 시장 위험 · 보유 종목 청산 계획)")
    show_risk_banner()
    k1, k2, k3, k4 = st.columns(4)
    k1.metric("총자산(평가)", f"{risk_equity:,.0f}원")
    k2.metric("예수금", f"{port_ref['cash']:,.0f}원", f"현금 비중 {port_ref['cash'] / risk_equity:.0%}" if risk_equity else None)
    k3.metric("총 오픈 리스크", f"{risk_open_risk / risk_equity:.2%}" if risk_equity else "-", "상한 6%", delta_color="off")
    k4.metric("연속 손실", f"{risk_breaker.metrics.get('losing_streak', 0)}회", "2회면 24시간 휴식", delta_color="off")

    st.markdown("#### ⛔ 서킷브레이커")
    lim = {"day": ("오늘", safety.C.DAILY_LOSS_LIMIT), "week": ("이번 주", safety.C.WEEKLY_LOSS_LIMIT),
           "month": ("이번 달", safety.C.MONTHLY_LOSS_LIMIT)}
    b_cols = st.columns(3)
    for i, (k, (lbl, lmt)) in enumerate(lim.items()):
        snap = risk_state.snapshots.get(k)
        chg = risk_breaker.metrics.get(k)
        b_cols[i].metric(f"{lbl} 손익 (한도 {lmt:.0%})", f"{chg:+.2%}" if chg is not None else "-",
                         f"기준 {snap[1]:,.0f}원" if snap else None, delta_color="off")
    if risk_state.cooldown_until:
        st.caption(f"연속 손실 쿨다운: {risk_state.cooldown_until[:16]} 까지")
    if risk_state.reentry_block:
        st.caption("손절 후 재진입 금지: " + ", ".join(f"{t} (~{d[:10]})" for t, d in risk_state.reentry_block.items()))

    st.markdown("#### 🌡️ 시장 위험 점수 (KOSPI 분배일 · 이동평균)")
    st.write(f"**{risk_regime.zone}** · {'?' if risk_regime.score is None else risk_regime.score}점 / 100 · 신규 매수 위험 {risk_regime.risk_mult:.0%}")
    for r_ in risk_regime.reasons:
        st.caption(f"• {r_}")
    st.caption("0~25 GREEN(정상) · 26~45 YELLOW(위험 75%) · 46~65 ORANGE(위험 50% + 검토) · 66~ RED(신규 매수 중단 + 보유 청산)")

    st.markdown("#### 📦 보유 종목 청산 계획")
    rows = []
    for n, h in port_ref["holdings"].items():
        if h.get("qty", 0) <= 0:
            continue
        p = h.get("plan") or {}
        px = risk_prices.get(n, h["avg_price"])
        rows.append({"종목": n, "수량": h["qty"], "평단": f"{h['avg_price']:,.0f}", "현재가": f"{px:,.0f}",
                     "수익률": f"{px / h['avg_price'] - 1:+.1%}" if h["avg_price"] else "-",
                     "손절선": f"{h.get('sl', 0):,.0f}", "칼손절": f"{p.get('hard_stop', 0):,.0f}",
                     "1차목표(2R)": f"{h.get('tp', 0):,.0f}", "1차 완료": "✅" if p.get("t1_done") else "",
                     "보유일": p.get("bars_held", "-"),
                     "관리": "안전장치" if safety.is_kr(h.get("ticker")) else "기존 익절/손절"})
    if rows:
        st.dataframe(pd.DataFrame(rows), use_container_width=True, hide_index=True)
    else:
        st.caption("보유 종목이 없습니다.")
    st.caption("청산 순서: 칼손절(장중 -8%) → 손절(종가) → 시장 RED → 1차 목표 2R 절반 매도 + 손절선 본전 → 3거래일 미반응 정리 → 데드크로스. 1차 목표 후에는 최고 종가 - 2.5×ATR 트레일링.")

    st.markdown("#### 📒 청산 기록 · 신호 사후 채점")
    if risk_state.closed_trades:
        st.dataframe(pd.DataFrame(risk_state.closed_trades[::-1]), use_container_width=True, hide_index=True)
    if st.button("📊 지난 매수 신호 채점 (signal postmortem)"):
        import csv as _csv
        if safety.signals_file(_acct).exists():
            sig_rows = list(_csv.DictReader(safety.signals_file(_acct).open(encoding="utf-8")))
            frames_pm = {t: load_risk_daily(t) for t in {r["ticker"] for r in sig_rows}}
            graded = safety.journal.postmortem({t: f for t, f in frames_pm.items() if f is not None}, path=safety.signals_file(_acct))
            if graded:
                st.dataframe(pd.DataFrame(graded), use_container_width=True, hide_index=True)
            else:
                st.info("아직 채점할 만큼 시간이 지난 신호가 없습니다 (5거래일 필요).")
        else:
            st.info("아직 기록된 매수 신호가 없습니다. 반자동 주문 탭에서 매수 버튼을 누르면 GO/NO_GO 모두 기록됩니다.")

    # v2.18 🌙 지난 마감 리포트 (엔진이 장 마감 뒤 만든 것)
    st.markdown("#### 🌙 지난 마감 리포트")
    try:
        import close_report as _cr
        _reps = [r for r in _cr.list_reports(safety.account_dir(_acct)) if r.get("trades") is not None]
    except Exception as _e:
        _cr, _reps = None, []
        st.caption(f"close_report.py 파일을 app.py 옆에 두세요 ({type(_e).__name__})")
    if _cr and not _reps:
        st.info("아직 마감 리포트가 없어요. 자동매매 엔진이 장 마감 뒤(현지 오후 2시 40분쯤) 만들어서 디스코드로도 보내요.")
    elif _reps:
        _dates = [r["date"] for r in _reps][::-1]
        _pick = st.selectbox("어느 날 리포트를 볼까요?", _dates,
                             format_func=lambda d: f"{d} ({next(r['weekday'] for r in _reps if r['date'] == d)})")
        _r = next(r for r in _reps if r["date"] == _pick)
        _img = _cr.reports_dir(safety.account_dir(_acct)) / (_r.get("image") or "none.png")
        rc1, rc2 = st.columns([1, 1.25])
        if _img.exists():
            rc1.image(str(_img), use_container_width=True)
        with rc2:
            m1, m2, m3 = st.columns(3)
            m1.metric("오늘 손익", f"{_r['day_pnl']:+,}원", f"{_r['day_pct']:+.2f}%", delta_color="inverse")
            m2.metric("누적 수익률", f"{_r['cum_pct']:+.2f}%")
            m3.metric("코스피 대비", "-" if _r.get("vs_kospi_day") is None else f"{_r['vs_kospi_day']:+.2f}%p",
                      "-" if _r.get("kospi_day_pct") is None else f"코스피 {_r['kospi_day_pct']:+.2f}%", delta_color="off")
            _ai = _r.get("ai") or {}
            if _ai and not _ai.get("error"):
                st.markdown("**🧠 AI 복기**" + (f" — {_ai.get('one_line')}" if _ai.get("one_line") else ""))
                st.markdown("\n".join([f"- 👍 {x}" for x in _ai.get("good", [])] + [f"- ⚠️ {x}" for x in _ai.get("mistakes", [])]
                                       + [f"- 📌 {x}" for x in _ai.get("tomorrow", [])]))
            elif _ai.get("error"):
                st.caption(_ai["error"])
            else:
                st.caption("AI 복기는 .env 에 OPENAI_API_KEY 가 있을 때만 나와요.")
            st.markdown(f"**📒 그날 매매 {len(_r['trades'])}건**")
            if _r["trades"]:
                st.dataframe(pd.DataFrame(_r["trades"]), use_container_width=True, hide_index=True)
            if _r["holdings"]:
                st.markdown("**📦 마감 때 보유 종목**")
                st.dataframe(pd.DataFrame([{"종목": h["name"], "수량": h["qty"], "평단": f"{h['avg']:,.0f}",
                                            "종가": f"{h['price']:,.0f}", "수익률": f"{h['pct']:+.1f}%",
                                            "손절선": f"{h['stop']:,.0f}"} for h in _r["holdings"]]),
                             use_container_width=True, hide_index=True)
            if st.button("📤 이 리포트 디스코드로 다시 보내기", key="resend_close_report"):
                _ok, _msg = _cr.send_discord(_r, _img if _img.exists() else None, discord_url())
                st.toast(("✅ " if _ok else "⚠️ ") + _msg)
        if len(_reps) >= 2:
            st.caption("내 계좌 vs 코스피 누적 수익률(%) — 첫 리포트 날부터")
            st.line_chart(pd.DataFrame({"내 계좌": [r.get("my_since_pct") for r in _reps],
                                        "코스피": [r.get("kospi_cum_pct") for r in _reps]},
                                       index=[r["date"] for r in _reps]))

    # v2.22 🔭 샀다면 어땠을까 (엔진이 장 마감 뒤 기록 · shadow.py)
    st.markdown("#### 🔭 샀다면 어땠을까 (안 산 종목 가상 기록)")
    try:
        import shadow as _sh
        _st = _sh.load(safety.account_dir(_acct))
    except Exception as _e:
        _sh, _st = None, []
        st.caption(f"shadow.py 파일을 app.py 옆에 두세요 ({type(_e).__name__})")
    if _sh and not _st:
        st.info("아직 기록이 없어요. 엔진이 장 마감 뒤(현지 오후 2시 40분쯤) 아침 후보와 스캐너 돌파 종목을 '샀다고 치고' 기록해요.")
    elif _st:
        _sm = _sh.summary(_st)
        s1, s2, s3, s4 = st.columns(4)
        s1.metric("💰 놓친 수익", f"+{_sm['missed_gain_krw']:,}원", f"{_sm['wins']}종목", delta_color="off")
        s2.metric("🛡️ 피한 손실", f"{_sm['avoided_loss_krw']:,}원", f"{_sm['losses']}종목", delta_color="off")
        s3.metric("합계 (100만 원씩 샀다면)", f"{_sm['net_krw']:+,}원",
                  f"승률 {_sm['win_rate']}%" if _sm["win_rate"] is not None else None, delta_color="off")
        s4.metric("진입 조건 안 맞음", f"{_sm['no_entry']}종목", f"보유 중 {_sm['open']}개", delta_color="off")
        st.caption("합계가 계속 +이면 기준이 너무 깐깐한 것, −이면 안 사길 잘한 것이에요. 1~2주 모아서 판단해요. "
                   "(청산은 엔진 규칙을 일봉으로 흉내 낸 값이라 실제와 조금 다를 수 있어요)")
        _rows = [{"날짜": t["date"], "종목": t["name"], "어디서": t["source"],
                  "샀다면 가격": f"{t['entry']:,.0f}" if t.get("entry") else "-",
                  "결과": (f"{t['pct']:+.1f}%" if t.get("pct") is not None else "-") if t.get("entry") else "진입 안 함",
                  "상태": ("✅ 실제 매수" if t.get("real") else "") + (t.get("exit_reason") or t.get("note") or ""),
                  "보유일": t.get("days", "-")} for t in sorted(_st, key=lambda t: t["date"], reverse=True)]
        st.dataframe(pd.DataFrame(_rows), use_container_width=True, hide_index=True)

    with st.expander("⚙️ 모의 계좌 초기화"):
        st.caption(f"'{_acct}' 모의 계좌와 안전장치 기록(app_data/accounts/{_acct}/)을 처음 상태로 되돌립니다.")
        if st.checkbox("정말 초기화합니다", key="reset_confirm") and st.button("초기화"):
            st.session_state.portfolio = safety.reset_account(_acct)
            st.rerun()

# ------------------------------------------
# [화면 7] 실시간 주주총회 Q&A 챗봇
# ------------------------------------------
st.markdown("---")
st.markdown("### 💬 무엇이든 물어보세요 (실시간 주주총회 챗봇)")

user_q = st.chat_input("방금 분석한 결과나 VCP·수급·공시에 대해 질문해 보세요...")
if user_q:
    st.chat_message("user").write(user_q)
    with st.spinner("답변을 준비 중입니다..."):
        try:
            llm = ChatOpenAI(model="gpt-4o-mini", temperature=0.3)
            current_context = market_data if 'market_data' in locals() else "스캐너 모드 실행 중" 
            qa_prompt = PromptTemplate.from_template("투자 비서입니다. 없는 숫자는 지어내지 말고 제공된 팩트 데이터만 근거로 답하세요. 사용자 질문: '{question}'\n팩트 데이터: {data}")
            answer = (qa_prompt | llm).invoke({"question": user_q, "data": current_context}).content
            st.chat_message("assistant").write(answer)
        except Exception:
            st.error("오류 발생.")
