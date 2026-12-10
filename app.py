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

st.markdown("### 🏛️ AI 투자 의사결정 워크스테이션 [PRO v2.3]")

if 'portfolio' not in st.session_state:
    st.session_state.portfolio = {
        "cash": 10000000,
        "holdings": {},
        "history": []
    }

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
            hist = yf.Ticker(sym).history(period="2mo", interval="1d").dropna(subset=['Close'])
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
US_AI_TECH_STOCKS = {
    "엔비디아 (NVDA)": "NVDA", "애플 (AAPL)": "AAPL", "마이크로소프트 (MSFT)": "MSFT",
    "테슬라 (TSLA)": "TSLA", "AMD (AMD)": "AMD", "브로드컴 (AVGO)": "AVGO",
    "버티브 홀딩스 (VRT)": "VRT", "이튼 (ETN)": "ETN", "슈퍼마이크로 (SMCI)": "SMCI",
    "팔란티어 (PLTR)": "PLTR", "메타 (META)": "META", "알파벳 (GOOGL)": "GOOGL",
    "아마존 (AMZN)": "AMZN", "아리스타 네트웍스 (ANET)": "ANET",
    "크라우드스트라이크 (CRWD)": "CRWD", "팔로알토 (PANW)": "PANW"
}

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
    stock_dict.update(US_AI_TECH_STOCKS)
    stock_dict["목록에 없는 종목 직접 입력..."] = "CUSTOM"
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
        return {name: all_stocks_dict[name] for name in favorites_list if name in all_stocks_dict and all_stocks_dict[name] != "CUSTOM"}

popular_stocks = get_all_stocks()

# ==========================================
# 4. 사이드바 (메뉴, 즐겨찾기, 종목 검색)
# ==========================================
MENU_LIST = [
    "📊 실시간 분석 모드", 
    "🎯 오늘의 스윙·VCP 포착 스캐너",
    "📰 종목 뉴스 검색실",
    "🗓️ 과거 시나리오 복기 및 비교", 
    "💰 모의투자 트레이딩룸",
    "📚 주식 초보 보조지표 공부방"
]

if 'app_mode' not in st.session_state:
    st.session_state.app_mode = "📊 실시간 분석 모드"
if 'favorites' not in st.session_state:
    st.session_state.favorites = ["삼성전자", "엔비디아 (NVDA)", "테슬라 (TSLA)"]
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

st.sidebar.header("⭐ 내 즐겨찾기 관리")
st.session_state.favorites = st.sidebar.multiselect(
    "즐겨찾기 목록 편집", 
    options=list(popular_stocks.keys()), 
    default=st.session_state.favorites
)

fav_cols = st.sidebar.columns(3)
for i, fav in enumerate(st.session_state.favorites):
    if fav_cols[i % 3].button(fav.split()[0], key=f"fav_{fav}"): 
        st.session_state.current_search = fav
        st.session_state.chart_scenario = "기본"
        if "current_analysis" in st.session_state:
            del st.session_state.current_analysis
        st.rerun()

st.sidebar.markdown("---")

st.sidebar.header("🔍 종목 및 차트 설정")
current_index = list(popular_stocks.keys()).index(st.session_state.current_search) if st.session_state.current_search in popular_stocks else 0
selected_name = st.sidebar.selectbox("종목명 검색", list(popular_stocks.keys()), index=current_index)

if selected_name != st.session_state.current_search:
    st.session_state.current_search = selected_name
    st.session_state.chart_scenario = "기본"
    if "current_analysis" in st.session_state:
        del st.session_state.current_analysis
    st.rerun()

if popular_stocks[selected_name] == "CUSTOM":
    user_input_ticker = st.sidebar.text_input("종목 코드 직접 입력 (예: 005930.KS, TSLA)", value="")
    display_name = user_input_ticker if user_input_ticker else "알 수 없음"
else:
    user_input_ticker = popular_stocks[selected_name]
    display_name = selected_name

currency_symbol = "원" if user_input_ticker.endswith(('.KS', '.KQ')) else "$"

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
@st.cache_data(ttl=60)
def load_stable_data(symbol, period, interval, name_for_news):
    if not symbol: return None, [], {}
    
    try:
        ticker = yf.Ticker(symbol)
        df = ticker.history(period=period, interval=interval)
        
        if df.empty or len(df) < 10:
            df = ticker.history(period="6mo", interval="1d")
            
        df = df.dropna(subset=['Close'])
        if df.empty: return None, [], {}
        
        try:
            info = ticker.info
            financials = {
                "PER (주가수익비율)": round(info.get("trailingPE"), 2) if info.get("trailingPE") else "N/A",
                "PBR (주가순자산비율)": round(info.get("priceToBook"), 2) if info.get("priceToBook") else "N/A",
                "ROE (자기자본이익률)": f"{round(info.get('returnOnEquity', 0) * 100, 2)}%" if info.get("returnOnEquity") else "N/A"
            }
        except Exception:
            financials = {"PER": "조회 불가", "PBR": "조회 불가", "ROE": "조회 불가"}

        df = add_technical_indicators(df)
        news_titles = fetch_realtime_news(name_for_news)
        return df, news_titles, financials
    except Exception:
        return None, [], {}

@st.cache_data(ttl=3600)
def get_historical_hit_rate(symbol):
    if not symbol: return None
    try:
        df_1y = yf.Ticker(symbol).history(period="1y", interval="1d")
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
    st.warning(f"⚠️ '{display_name}' 데이터를 불러올 수 없습니다. 시장이 닫혀있거나 종목 코드를 확인하세요.")
    st.stop()

latest = df.iloc[-1]
current_price = round(float(latest['Close']), 2)
fmt_price = lambda p: f"{int(round(p)):,}원" if currency_symbol == "원" else f"${p:,.2f}"

auto_exit_msg = None
port_ref = st.session_state.portfolio
if display_name in port_ref["holdings"]:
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
    "매크로_지표": macro_data["metrics"],
    "최신뉴스": news_list,
    "재무제표(펀더멘털)": financial_data
}

# ==========================================
# 6. 메인 화면 분기
# ==========================================
if app_mode == "📊 실시간 분석 모드":
    if auto_exit_msg:
        if auto_exit_msg[0] == "success": st.success(auto_exit_msg[1])
        else: st.error(auto_exit_msg[1])

    m_c1, m_c2, m_c3, m_c4, m_c5 = st.columns([1.4, 1, 1, 1, 1])
    with m_c1:
        if macro_data["state"] == "ON":
            st.success(f"**{macro_data['badge']}**")
        elif macro_data["state"] == "CAUTION":
            st.warning(f"**{macro_data['badge']}**")
        else:
            st.error(f"**{macro_data['badge']}**")
    
    m_metrics = macro_data["metrics"]
    with m_c2:
        v = m_metrics["코스피"]
        st.metric("🇰🇷 코스피", f"{v['price']:,.1f}" if v['price'] else "-", f"{v['chg_pct']:+.2f}%")
    with m_c3:
        v = m_metrics["나스닥"]
        st.metric("🇺🇸 나스닥", f"{v['price']:,.1f}" if v['price'] else "-", f"{v['chg_pct']:+.2f}%")
    with m_c4:
        v = m_metrics["원/달러"]
        st.metric("💵 원/달러 환율", f"{v['price']:,.1f}원" if v['price'] else "-", f"{v['chg_pct']:+.2f}%", delta_color="inverse")
    with m_c5:
        v = m_metrics["미 국채 10년"]
        st.metric("🏦 미 국채 10년", f"{v['price']:.2f}%" if v['price'] else "-", f"{v['chg_pct']:+.2f}%", delta_color="inverse")

    st.caption(f"🌡️ **시장 온도계:** {macro_data['desc']}")

    if user_input_ticker.endswith(('.KS', '.KQ')):
        k_c1, k_c2, k_c3 = st.columns([1.4, 1.3, 1])
        k_c1.info(f"🏦 **수급:** {krx_flow['summary']}")
        if dart_info.get("bad_count", 0) > 0:
            k_c2.error(f"📢 **공시 주의:** {dart_info['summary']}")
        else:
            k_c2.info(f"📢 **DART:** {dart_info['summary']}")
        vcp_badge = "✅ 합격" if vcp_data["total"] >= 60 else "⚠️ 미달"
        k_c3.info(f"📐 **VCP 점수:** {vcp_data['total']}점 / 60점 ({vcp_badge})")

    st.markdown("---")

    col1, col2 = st.columns([1.75, 1])

    with col1:
        st.markdown(
            f"#### 📊 {display_name} ({chart_interval}) &nbsp;&nbsp; "
            f"<span style='font-size:26px; color:#E31C2D; font-weight:bold;'>{fmt_price(current_price)}</span> "
            f"<span style='font-size:14px; color:gray;'>(최근 5봉 {ret_5d:+.2f}% | 거래량 {vol_ratio_now:.0f}% | VCP {vcp_data['total']}점)</span>",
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
        fig.update_layout(margin=dict(l=5, r=5, t=10, b=5), height=660 if has_sub_indicator else 560, showlegend=False)
        st.plotly_chart(fig, use_container_width=True)

        st.markdown("#### 🧭 켜진 보조지표 실시간 해설 (차트 읽는 법)")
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
            for exp in explanations:
                st.info(exp)

    with col2:
        st.markdown("#### 🚦 오늘의 매매 신호등 (코드 타점 + VCP)")

        style_options = {
            "🔥 공격형 (수익이 손실의 1.2배 이상)": 1.2,
            "⚖️ 균형형 (수익이 손실의 1.5배 이상)": 1.5,
            "🛡️ 안정형 (수익이 손실의 2.0배 이상)": 2.0
        }
        selected_style = st.radio("내 매매 기준 선택", list(style_options.keys()), index=1)
        target_rr = style_options[selected_style]

        st.info(
            f"💡 **100만 원 투자 시 계산해 보면?**\n\n"
            f"• 맞추면 약 **+{sim_gain_man}만 원** 수익 (목표가 {fmt_price(take_profit)})\n"
            f"• 틀리면 약 **-{sim_loss_man}만 원** 손실 (손절가 {fmt_price(stop_loss)})\n"
            f"👉 **벌 돈이 잃을 돈의 {actual_rr}배** | **VCP 점수 {vcp_data['total']}점**"
        )

        if actual_rr >= target_rr and (quant_score >= 55 or vcp_data["total"] >= 60):
            if macro_data["state"] == "OFF":
                st.warning(f"🟡 **개별 차트는 초록불이지만 시장 스위치 OFF!**\n\n종목 자리({actual_rr}배 / VCP {vcp_data['total']}점)는 좋지만 거시 환경이 나빠 소액 접근을 권장합니다.")
                signal_status = "노란불 (시장 OFF 주의)"
            else:
                st.success(f"🟢 **초록불: 진입하기 좋은 자리**\n\n손실 대비 먹을 폭({actual_rr}배)과 추세({quant_score}점)·VCP({vcp_data['total']}점)가 양호합니다.")
                signal_status = "초록불 (진입 적합)"
        elif actual_rr >= target_rr * 0.75 and (quant_score >= 45 or vcp_data["total"] >= 50):
            st.warning(f"🟡 **노란불: 조금 더 지켜보기**\n\n수익 배수({actual_rr}배)나 VCP({vcp_data['total']}점)가 살짝 아쉽습니다. 눌림목을 기다려 보세요.")
            signal_status = "노란불 (관망/조건부)"
        else:
            st.error(f"🔴 **빨간불: 지금은 추격 매수 주의**\n\n먹을 폭 대비 잃을 위험이 크거나 추세가 약합니다.")
            signal_status = "빨간불 (매매 부적합)"

        r_tab1, r_tab2, r_tab3 = st.tabs(["📊 통계·VCP·팁", "⚔️ 강세vs약세", "🛒 반자동 주문"])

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
            st.markdown("**🛒 반자동 주문 (종목당 20% 상한 · 현금 20% 의무 보유 적용)**")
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
                f"💵 예수금: **{int(port['cash']):,}원** (의무 현금 20%: {int(min_cash_reserve):,}원) | "
                f"🛡️ 이 종목 추가 매수 가능 한도(20% 상한): **{int(allowed_buy_limit):,}원**"
            )

            if macro_data["state"] == "OFF":
                st.error("⚠️ 현재 **매크로 스위치 OFF** 상태입니다. 신규 매수 시 주의하세요.")
            if "current_analysis" in st.session_state and ("VETO" in st.session_state.current_analysis["final_dec"] or "거부" in st.session_state.current_analysis["final_dec"]):
                st.error("🚫 **자동매매 거부(VETO)**가 발동된 종목입니다. 신중히 결정하세요.")

            order_mode = st.radio("청산 예약 방식 선택", [
                f"🛡️ 안정형 (손절 {fmt_price(stop_loss)} / 목표 {fmt_price(take_profit)})",
                f"🔥 공격형 정찰병 (칼손절 {fmt_price(tight_stop)} / 목표 {fmt_price(take_profit)})"
            ], index=0)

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

            if currency_symbol == "원" and effective_budget > allowed_buy_limit:
                st.warning(f"⚖️ **자금관리 잠금 작동:** 한 종목 20% 상한 및 현금 20% 의무 보유 규칙에 따라 매수 금액이 **{int(allowed_buy_limit):,}원({calc_qty}주)**으로 자동 제한됩니다.")

            st.caption(
                f"👉 최종 계산 수량: **{calc_qty}주** (예상 금액 {fmt_price(est_total)}"
                f"{' · 공격형 30% 정찰병 적용' if is_agg else ''})"
            )

            o_col1, o_col2 = st.columns(2)
            if o_col1.button("🔴 반자동 매수 + 익절/손절 예약", type="primary", use_container_width=True):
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
                    st.success(f"{calc_qty}주 매수 & 자동 익절/손절 예약 완료!")
                    time.sleep(0.5); st.rerun()
                else:
                    st.error("모의 예수금이 부족합니다.")

            if o_col2.button("🔵 보유 전량 즉시 매도", use_container_width=True):
                if cur_hold["qty"] > 0:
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
        ], index=0)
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
                    raw = yf.download(tickers, period="3mo", interval="1d", group_by="ticker", progress=False, threads=True)
                    all_analyzed = []
                    filtered_results = []

                    for code in tickers:
                        try:
                            if isinstance(raw.columns, pd.MultiIndex):
                                if code in raw.columns.get_level_values(0):
                                    sub_df = raw[code].copy()
                                elif code in raw.columns.get_level_values(1):
                                    sub_df = raw.xs(code, axis=1, level=1).copy()
                                else:
                                    continue
                            else:
                                sub_df = raw.copy()

                            ev = evaluate_trade_signal(sub_df, target_rr=scan_target_rr)
                            if not ev:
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
                except Exception as e:
                    st.error(f"스캔 중 오류가 발생했습니다: {e}")

    if "scan_all" in st.session_state:
        all_list = st.session_state.scan_all
        res_list = st.session_state.scan_results
        tot_req = st.session_state.get("scan_total_req", len(all_list))

        green_cnt = sum(1 for r in all_list if r["신호등"] == "🟢 초록불")
        yellow_cnt = sum(1 for r in all_list if r["신호등"] == "🟡 노란불")
        red_cnt = sum(1 for r in all_list if r["신호등"] == "🔴 빨간불")

        st.info(f"📡 **스캔 진단:** 총 {tot_req}개 중 **{len(all_list)}개 정상 분석 완료** (🟢 초록불 {green_cnt}개 | 🟡 노란불 {yellow_cnt}개 | 🔴 빨간불 {red_cnt}개)")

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
        else:
            st.warning("현재 기준에 맞는 초록불/노란불 종목이 없습니다. 아래 전체 분석 상위 10개 종목의 상태를 확인해 보세요.")
            if all_list:
                st.dataframe(pd.DataFrame(all_list[:10])[display_cols], use_container_width=True, hide_index=True)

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
# [화면 D] 모의투자 트레이딩룸
# ------------------------------------------
elif app_mode == "💰 모의투자 트레이딩룸":
    st.subheader(f"💰 {display_name} 모의투자 트레이딩룸")
    
    port = st.session_state.portfolio
    col_w1, col_w2, col_w3 = st.columns(3)
    col_w1.metric("💵 가용 예수금", f"{int(port['cash']):,} 원")
    
    holdings = port['holdings'].get(display_name, {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"})
    col_w2.metric("📦 현재 보유 수량", f"{holdings['qty']} 주")
    
    eval_profit = (current_price - holdings['avg_price']) * holdings['qty'] if holdings['qty'] > 0 else 0
    col_w3.metric("📈 평가 손익", f"{eval_profit:,.2f} {currency_symbol}")

    if holdings['qty'] > 0 and holdings.get('tp', 0) > 0:
        st.info(f"🎯 **예약된 자동 청산 규칙 ({holdings.get('mode', '-')})**: 익절가 **{fmt_price(holdings['tp'])}** | 손절가 **{fmt_price(holdings['sl'])}**")
    
    st.markdown("---")
    c1, c2 = st.columns([1.5, 1])
    
    with c1:
        st.markdown("### 🛠️ 트레이딩룸 보조지표 차트")
        col_a, col_b = st.columns(2)
        with col_a:
            trade_ema = st.checkbox("EMA 20일선", value=True, key="t_ema")
            trade_bb = st.checkbox("볼린저 밴드", value=False, key="t_bb")
        with col_b:
            trade_rsi = st.checkbox("RSI", value=True, key="t_rsi")
            trade_macd = st.checkbox("MACD", value=False, key="t_macd")
            
        has_sub = trade_rsi or trade_macd
        fig_trade = make_subplots(rows=2 if has_sub else 1, cols=1, shared_xaxes=True, row_heights=[0.7, 0.3] if has_sub else [1.0])
        
        fig_trade.add_trace(go.Candlestick(x=df.index, open=df['Open'], high=df['High'], low=df['Low'], close=df['Close']), row=1, col=1)
        if trade_ema and 'EMA_20' in df.columns: fig_trade.add_trace(go.Scatter(x=df.index, y=df['EMA_20'], mode='lines', line=dict(color='blue')), row=1, col=1)
        if trade_bb and 'BB_Upper' in df.columns:
            fig_trade.add_trace(go.Scatter(x=df.index, y=df['BB_Upper'], mode='lines', line=dict(color='gray', dash='dot')), row=1, col=1)
            fig_trade.add_trace(go.Scatter(x=df.index, y=df['BB_Lower'], mode='lines', line=dict(color='gray', dash='dot')), row=1, col=1)
            
        if has_sub:
            if trade_rsi and 'RSI_14' in df.columns: fig_trade.add_trace(go.Scatter(x=df.index, y=df['RSI_14'], mode='lines', line=dict(color='purple')), row=2, col=1)
            if trade_macd and 'MACD_12_26_9' in df.columns: fig_trade.add_trace(go.Scatter(x=df.index, y=df['MACD_12_26_9'], mode='lines', line=dict(color='teal')), row=2, col=1)
            
        fig_trade.update_xaxes(rangebreaks=[dict(bounds=["sat", "mon"])], rangeslider_visible=False)
        fig_trade.update_layout(margin=dict(l=10, r=10, t=10, b=10), height=450, showlegend=False)
        st.plotly_chart(fig_trade, use_container_width=True)

    with c2:
        st.markdown("### 📝 간편 AI 매매 브리핑")
        if st.button("🤖 조언 받기"):
            with st.spinner("분석 중..."):
                try:
                    llm = ChatOpenAI(model="gpt-4o-mini", temperature=0.3)
                    brief = (PromptTemplate.from_template("현재 주가, 매크로 시장 상태, VCP 점수, 수급, 공시를 바탕으로 모의 매수/매도 관점을 3줄 요약. 데이터: {data}") | llm).invoke({"data": market_data}).content
                    st.info(brief)
                except Exception:
                    st.error("AI 오류")

        st.markdown("### 🛒 모의 주문 패널")
        order_qty = st.number_input("주문 수량 (주)", min_value=1, value=1, step=1)
        total_price = order_qty * current_price
        st.write(f"**예상 체결 금액:** {total_price:,.2f} {currency_symbol}")
        
        btn_col1, btn_col2 = st.columns(2)
        if btn_col1.button("🔴 매수", type="primary"):
            if port['cash'] >= total_price:
                port['cash'] -= total_price
                new_qty = holdings['qty'] + order_qty
                new_avg = ((holdings['qty'] * holdings['avg_price']) + total_price) / new_qty
                port['holdings'][display_name] = {"qty": new_qty, "avg_price": new_avg, "tp": take_profit, "sl": stop_loss, "mode": "트레이딩룸 기본"}
                st.success(f"{order_qty}주 매수 완료!")
                time.sleep(0.5); st.rerun()
            else: st.error("예수금 부족.")
            
        if btn_col2.button("🔵 매도"):
            if holdings['qty'] >= order_qty:
                port['cash'] += total_price
                port['holdings'][display_name]['qty'] -= order_qty
                if port['holdings'][display_name]['qty'] == 0:
                    port['holdings'][display_name] = {"qty": 0, "avg_price": 0, "tp": 0, "sl": 0, "mode": "-"}
                st.success(f"{order_qty}주 매도 완료!")
                time.sleep(0.5); st.rerun()
            else: st.error("수량 부족.")

    if port["history"]:
        st.markdown("---")
        st.markdown("### 📜 전체 모의투자 체결 및 자동 청산 기록")
        st.dataframe(pd.DataFrame(port["history"][::-1]), use_container_width=True, hide_index=True)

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