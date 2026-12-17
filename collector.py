#!/usr/bin/env python3
"""초특가 카페 핫딜 — 공개 핫딜 소스 수집기.

* 표준 라이브러리만 쓴다(pip 설치 필요 없음).
* 공개 HTTP 정상 요청만 한다. 로그인·캡차·프록시 우회는 하지 않는다.
* 가격·상품명은 공개 소스가 알려 준 값을 그대로 쓰고, 링크는 남의 추천 태그를 떼고
  이 서비스의 쿠팡 파트너스 태그만 붙여 다시 만든다.
* 한 소스가 죽어도 나머지는 계속 수집한다(소스별 결과를 stats 에 남긴다).

출력: docs/deals.json
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import html as htmllib
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from email.utils import parsedate_to_datetime
from pathlib import Path
from zoneinfo import ZoneInfo

# ------------------------------------------------------------------ 설정
AFF_TAG = "AF0903137"          # 쿠팡 파트너스 추적 태그(공개 서비스에 필요한 값)
KEEP_MINUTES = 180             # 발견 후 3시간이 지난 딜은 목록에서 내린다
SOURCE_MAX_AGE_H = 12          # 사이트가 가격을 확인한 시각이 이보다 오래된 딜은 뺀다(4시간으로 조이면 핫딜뷰 글이 통째로 빠짐)
MAX_DEALS = 120                # 페이지에 싣는 최대 건수
KST = ZoneInfo("Asia/Seoul")
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")
HEADERS = {"User-Agent": UA, "Accept": "*/*", "Accept-Language": "ko-KR,ko;q=0.9"}
TIMEOUT = 15
PRODUCT_RE = re.compile(r"/products/(\d+)")
IMAGE_MAP = {}                  # 상품ID → 썸네일 주소(다른 소스의 사진 없는 딜을 채우는 데 쓴다)

COUPANG_HINTS = ("coupang.com", "coupa.ng", "link.coupang.com", "marginpan.com", "link.zrm.kr")
NAVER_HINTS = ("naver.me", "smartstore.naver.com", "brand.naver.com",
               "shopping.naver.com", "msearch.shopping.naver.com")
# 상품·이벤트 페이지로 그대로 열어 줘도 되는 네이버 주소(검색 결과 페이지는 제외)
NAVER_DEAL_HOSTS = ("smartstore.naver.com", "brand.naver.com", "shopping.naver.com",
                    "m.shopping.naver.com", "shoppinglive.naver.com", "plusdeal.naver.com",
                    "gift.naver.com", "m.gift.naver.com", "search.shopping.naver.com")

FOOD_RE = re.compile(
    r'라면|신라면|진라면|불닭|짜파게티|너구리|안성탕면|비빔면|컵라면|우동|쌀국수|국수|냉면|파스타|떡볶이|'
    r'과자|스낵|초콜릿|젤리|비스킷|쿠키|빵|케이크|도넛|한과|마카롱|호빵|오트밀|'
    r'커피|원두|아메리카노|라떼|콜드브루|캡슐커피|티백|녹차|홍차|콤부차|식혜|'
    r'생수|탄산수|콜라(?!겐)|사이다|주스|음료|이온음료|우유|두유|요거트|치즈|버터|'
    r'만두|치킨|너겟|돈까스|소시지|햄|스팸|참치|고등어|연어|새우|오징어|김치(?!통)|햇반|즉석밥|국밥|찌개|카레|밀키트|닭가슴살|'
    r'견과|아몬드|호두|캐슈넛|시리얼|그래놀라|미역|다시마|고추장|된장|간장|참기름|식용유|올리브유|설탕|소금|'
    r'사과|감귤|노지귤|천혜향|레드향|한라봉|오렌지|딸기|바나나|토마토|고구마|감자|양파|배추|대파|마늘|버섯|'
    r'소고기|한우|돼지고기|삼겹살|목살|오리고기|닭고기|계란|달걀|아이스크림|꿀|잼'
)


# ------------------------------------------------------------------ 공통 도구
def fetch(url, referer=None, timeout=TIMEOUT, limit=3_000_000):
    hdrs = dict(HEADERS)
    if referer:
        hdrs["Referer"] = referer
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read(limit + 1)
        enc = (resp.headers.get("Content-Encoding") or "").lower()
    if enc == "gzip":
        raw = gzip.decompress(raw)
    if len(raw) > limit:
        raise ValueError("응답이 너무 큼(> %d bytes)" % limit)
    return raw.decode("utf-8", errors="replace")


def coupang_aff(pid):
    return "https://link.coupang.com/re/AFFSDP?lptag=%s&pageKey=%s" % (AFF_TAG, pid)


def clean_pid(raw_url):
    """쿠팡 상품 URL·단축링크에서 productId 만 뽑는다."""
    if not raw_url:
        return None
    m = PRODUCT_RE.search(str(raw_url))
    return m.group(1) if m else None


def resolve_short(url, timeout=8):
    """단축 링크의 302 Location 만 읽는다(리다이렉트는 따라가지 않음)."""
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *a, **kw):
            return None

    opener = urllib.request.build_opener(NoRedirect)
    req = urllib.request.Request(url, headers=HEADERS)
    try:
        with opener.open(req, timeout=timeout) as resp:
            return resp.headers.get("Location") or ""
    except urllib.error.HTTPError as err:
        if err.code in (301, 302, 303, 307, 308):
            return err.headers.get("Location") or ""
        raise


def _num(text):
    if text is None:
        return None
    s = str(text)
    m = re.search(r'([\d,]{2,})\s*원', s)
    if m:
        try:
            v = int(m.group(1).replace(",", ""))
            if v >= 100:
                return v
        except ValueError:
            pass
    m = re.search(r'/\s*([\d.]+)\s*만', s) or re.search(r'([\d.]+)\s*만\s*원', s)
    if m:
        try:
            v = int(float(m.group(1)) * 10000)
            if v >= 1000:
                return v
        except ValueError:
            pass
    return None


def _int(v):
    try:
        return int(float(str(v).replace(",", "").replace("원", "").strip()))
    except (TypeError, ValueError):
        return None


def clean_name(subj):
    """카페 글 제목에서 [ㅋㅍ]·(역대급/34만)·끝의 '8,870원' 같은 꼬리표를 걷어 낸다."""
    s = htmllib.unescape(subj or "").strip()
    s = re.sub(r'<[^>]+>', ' ', s)
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r'^\s*\[[^\]]{1,30}\]\s*', '', s).strip()
        s = re.sub(r'^\s*\((?:역대급|대박급|대박딜|초특가|핫딜|타임|체감가)[^)]{0,20}\)\s*', '', s).strip()
    s = re.sub(r'\s*\((?:체감가\s*)?[\d,]+\s*원[^)]*\)\s*$', '', s)
    s = re.sub(r'\s*\([^)]{0,14}원[^)]{0,6}\)\s*$', '', s)
    s = re.sub(r'\s*[\d,]+\s*원\s*(?:무료|무배|유배|적립[^\s]*)?\s*$', '', s)
    s = re.sub(r'\s*(\d+\s*(?:ml|g|kg|L|개|매|팩|입)당\s*[\d,]+\s*원)\s*$', '', s)
    return re.sub(r'\s+', ' ', s).strip()


def unwrap_naver(u):
    """naver.me·app.shopping 브리지처럼 겹겹이 싸인 링크에서 실제 주소를 꺼낸다."""
    for _ in range(4):
        if "smartstore.naver.com" in u or "brand.naver.com" in u:
            return u
        if "/bridge" in u or "app.shopping.naver.com" in u or "brandconnect" in u:
            qs = urllib.parse.parse_qs(urllib.parse.urlsplit(u).query)
            cand = (qs.get("url") or qs.get("dst") or [None])[0]
            if cand:
                inner = cand
                for _ in range(3):
                    newer = urllib.parse.unquote(inner)
                    if newer == inner:
                        break
                    inner = newer
                m = re.search(r'https?://[^\s"&]+', inner)
                if m:
                    u = m.group(0)
                    continue
        break
    return u


def _naver_search(name):
    return "https://msearch.shopping.naver.com/search/all?query=%s" % urllib.parse.quote((name or "")[:40])


def _is_naver_deal_page(u):
    """상품·이벤트 페이지면 True. 검색 결과·브릿지 주소는 False."""
    try:
        parts = urllib.parse.urlsplit(u)
    except Exception:
        return False
    host = parts.netloc.lower()
    if not any(host == h or host.endswith("." + h) for h in NAVER_DEAL_HOSTS):
        return False
    if "/search/" in parts.path or "query=" in (parts.query or ""):
        return False                      # 상품명 검색 결과는 금액이 엉뚱해진다
    return True


def naver_link(url, name):
    """네이버 링크: 단축·브릿지를 벗고 상품·이벤트 주소를 그대로 준다.

    주소를 확인할 수 없을 때만 상품명 검색으로 돌려준다.
    """
    if not url:
        return _naver_search(name)
    cur = unwrap_naver(url)
    for _ in range(4):
        if _is_naver_deal_page(cur):
            break
        try:
            loc = resolve_short(cur)
        except Exception:
            loc = None
        if not loc:
            break
        cur = unwrap_naver(loc if loc.startswith("http") else urllib.parse.urljoin(cur, loc))
    if _is_naver_deal_page(cur):
        p = urllib.parse.urlsplit(cur)
        q = [(k, v) for k, v in urllib.parse.parse_qsl(p.query)
             if not k.startswith(("NaPm", "nt_", "utm_", "fbclid"))]
        return urllib.parse.urlunsplit((p.scheme or "https", p.netloc, p.path,
                                        urllib.parse.urlencode(q), ""))
    return _naver_search(name)


CAT_MAP = {
    "food": "🍜 식품", "식품": "🍜 식품", "음식": "🍜 식품", "신선식품": "🍜 식품", "가공식품": "🍜 식품", "음료": "🍜 식품",
    "digital": "💻 전자제품", "가전": "💻 전자제품", "디지털": "💻 전자제품", "전자": "💻 전자제품", "컴퓨터": "💻 전자제품", "가전/디지털": "💻 전자제품", "디지털/가전": "💻 전자제품",
    "phone": "📱 핸드폰", "휴대폰": "📱 핸드폰", "스마트폰": "📱 핸드폰",
    "office": "📎 문구·사무", "문구": "📎 문구·사무", "사무": "📎 문구·사무", "도서": "📎 문구·사무",
    "beauty": "💄 뷰티", "뷰티": "💄 뷰티", "화장품": "💄 뷰티", "화장품/미용": "💄 뷰티",
    "fashion": "👕 패션", "패션": "👕 패션", "의류": "👕 패션", "패션의류": "👕 패션", "패션잡화": "👕 패션",
    "kitchen": "🍳 주방", "주방": "🍳 주방", "주방용품": "🍳 주방",
    "household": "🧴 생활용품", "생활": "🧴 생활용품", "생활용품": "🧴 생활용품", "생활/건강": "🧴 생활용품",
    "interior": "🛋️ 인테리어", "가구": "🛋️ 인테리어", "인테리어": "🛋️ 인테리어", "가구/인테리어": "🛋️ 인테리어", "홈인테리어": "🛋️ 인테리어",
    "pet": "🐾 반려동물", "반려동물": "🐾 반려동물", "펫": "🐾 반려동물",
    "auto": "🚗 자동차", "자동차": "🚗 자동차", "자동차용품": "🚗 자동차",
    "baby": "🍼 육아", "출산": "🍼 육아", "유아": "🍼 육아", "출산/유아동": "🍼 육아",
    "sports": "⛺ 스포츠·레저", "스포츠": "⛺ 스포츠·레저", "레저": "⛺ 스포츠·레저", "스포츠/레저": "⛺ 스포츠·레저",
}


def norm_cat(raw):
    if not raw:
        return None
    s = str(raw).strip().lower()
    if s in CAT_MAP:
        return CAT_MAP[s]
    for k, v in CAT_MAP.items():
        if k in s:
            return v
    return None


def make_deal(*, mall, pid, name, sale, orig=None, pct=None, img=None, source,
              posted_at=None, url=None, note="", cafe=True, cat=None, mall_label=None):
    """수집 항목 하나를 카드용 dict 로 정리한다. 조건에 안 맞으면 None."""
    if not pid or not name:
        return None
    name = clean_name(name) if cafe else re.sub(r'\s+', ' ', htmllib.unescape(str(name))).strip()
    if len(name) < 6:
        return None
    sale = _int(sale)
    orig = _int(orig)
    if sale is None or sale <= 0:
        return None
    if orig and orig <= sale:
        orig = None
        pct = None
    pct = _int(pct)
    if pct is None and orig:
        pct = int(round((orig - sale) * 100 / orig))
    if pct is not None and orig:
        calc = int(round((orig - sale) * 100 / orig))
        if abs(calc - pct) > 15:
            pct = calc                    # 사이트 표기 할인율이 정가·판매가와 어긏나면 계산값을 쓴다
    if pct is not None and (pct < 0 or pct > 99):
        pct = None
    # 사이트 소스는 70% 이상만, 카페·커뮤니티가 사람이 올린 특가는 그대로 싣는다.
    if not cafe and (pct is None or pct < 70):
        return None
    if mall == "coupang":
        url = coupang_aff(pid)
    else:
        url = url or naver_link(None, name)
    if img:
        img = htmllib.unescape(img)
        if img.startswith("//"):
            img = "https:" + img
        if not img.startswith("http"):
            img = None
    return {
        "id": "%s_%s" % (mall[0], pid),
        "mall": mall,
        "mallLabel": mall_label,
        "name": name,
        "sale": sale,
        "orig": orig,
        "pct": pct,
        "url": url,
        "img": img,
        "source": source,
        "postedAt": int(posted_at) if posted_at else None,
        "note": note,
        "cat": cat,
        "food": bool(FOOD_RE.search(name)) or (cat == "🍜 식품"),
    }


# ------------------------------------------------------------------ JS 리터럴 파서
KEY_RE = re.compile(r"[A-Za-z_$][\w$]*")
NUM_RE = re.compile(r"-?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?")


def parse_js_literal(text, start):
    n = len(text)

    def skip_ws(i):
        while i < n:
            c = text[i]
            if c in " \t\r\n\ufeff":
                i += 1
            elif text.startswith("//", i):
                j = text.find("\n", i)
                i = n if j < 0 else j + 1
            elif text.startswith("/*", i):
                j = text.find("*/", i + 2)
                if j < 0:
                    raise ValueError("unterminated comment")
                i = j + 2
            else:
                break
        return i

    def parse_string(i):
        q = text[i]
        i += 1
        out = []
        while i < n:
            c = text[i]
            if c == "\\":
                if i + 1 >= n:
                    break
                e = text[i + 1]
                if e == "u":
                    out.append(chr(int(text[i + 2:i + 6], 16)))
                    i += 6
                else:
                    out.append({"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f",
                                "/": "/", "\\": "\\", '"': '"', "'": "'"}.get(e, e))
                    i += 2
            elif c == q:
                return "".join(out), i + 1
            else:
                out.append(c)
                i += 1
        raise ValueError("unterminated string")

    def parse_value(i):
        i = skip_ws(i)
        if i >= n:
            raise ValueError("unexpected end")
        c = text[i]
        if c == "{":
            obj = {}
            i = skip_ws(i + 1)
            if i < n and text[i] == "}":
                return obj, i + 1
            while True:
                i = skip_ws(i)
                if i >= n:
                    raise ValueError("unexpected end in object")
                if text[i] in "\"'":
                    key, i = parse_string(i)
                else:
                    m = KEY_RE.match(text, i)
                    if not m:
                        raise ValueError("bad key near %r" % text[i:i + 20])
                    key, i = m.group(0), m.end()
                i = skip_ws(i)
                if i >= n or text[i] != ":":
                    raise ValueError("expected colon near %r" % text[i:i + 20])
                val, i = parse_value(i + 1)
                obj[key] = val
                i = skip_ws(i)
                if i < n and text[i] == ",":
                    i = skip_ws(i + 1)
                    if i < n and text[i] == "}":
                        return obj, i + 1
                    continue
                if i < n and text[i] == "}":
                    return obj, i + 1
                raise ValueError("expected , or } near %r" % text[i:i + 20])
        if c == "[":
            arr = []
            i = skip_ws(i + 1)
            if i < n and text[i] == "]":
                return arr, i + 1
            while True:
                val, i = parse_value(i)
                arr.append(val)
                i = skip_ws(i)
                if i < n and text[i] == ",":
                    i = skip_ws(i + 1)
                    if i < n and text[i] == "]":
                        return arr, i + 1
                    continue
                if i < n and text[i] == "]":
                    return arr, i + 1
                raise ValueError("expected , or ] near %r" % text[i:i + 20])
        if c in "\"'":
            return parse_string(i)
        m = NUM_RE.match(text, i)
        if m:
            raw = m.group(0)
            return (float(raw) if any(ch in raw for ch in ".eE") else int(raw)), m.end()
        for word, val in (("true", True), ("false", False), ("null", None), ("undefined", None)):
            if text.startswith(word, i):
                return val, i + len(word)
        raise ValueError("unexpected token near %r" % text[i:i + 20])

    return parse_value(start)


def extract_var(text, name):
    m = re.search(r"window\.%s\s*=\s*" % re.escape(name), text)
    if not m:
        return None
    value, _ = parse_js_literal(text, m.end())
    return value


def rsc_text(html_body):
    chunks = []
    for m in re.finditer(r'self\.__next_f\.push\(\[1,("(?:[^"\\]|\\.)*")\]\)', html_body, re.S):
        try:
            chunks.append(json.loads(m.group(1)))
        except ValueError:
            pass
    return "".join(chunks)


def json_arrays(text, key):
    out = []
    for m in re.finditer(r'"%s":\[' % key, text):
        i = m.end() - 1
        depth, j = 0, i
        while j < len(text):
            if text[j] == "[":
                depth += 1
            elif text[j] == "]":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        try:
            out.append(json.loads(text[i:j + 1]))
        except ValueError:
            pass
    return out


def parse_iso(s):
    try:
        return int(datetime.fromisoformat(str(s).replace("Z", "+00:00")).timestamp())
    except Exception:
        return None


def recent_date(value, now, days=1):
    """'YYYY-MM-DD' 가 KST 기준 오늘 또는 그 전날(days=1)인지.

    날짜만 알려 주는 소스는 시각을 모르므로, 하루 전 것까지 '24시간 안'으로 본다.
    """
    m = re.match(r'\s*(\d{4})-(\d{2})-(\d{2})', str(value or ""))
    if not m:
        return False
    try:
        d = datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)), tzinfo=KST).date()
    except ValueError:
        return False
    today = datetime.fromtimestamp(now, KST).date()
    return d >= today - timedelta(days=days)


def parse_rfc822(s):
    try:
        return int(parsedate_to_datetime(s).timestamp())
    except Exception:
        return None


def ago_ts(text, now):
    m = re.search(r'(\d+)\s*(분|시간|일)\s*전', text or "")
    if not m:
        return None
    n, unit = int(m.group(1)), m.group(2)
    return int(now - n * (60 if unit == "분" else 3600 if unit == "시간" else 86400))


# ------------------------------------------------------------------ 1) 오늘역대가
def src_yeokdaega(now):
    body = fetch("https://yeokdaega.pages.dev/data/deals.js")
    deals = extract_var(body, "DEALS") or []
    if not isinstance(deals, list):
        raise ValueError("window.DEALS 를 읽지 못함(형식 변경?)")
    items = []
    skipped_old = 0
    for d in deals:
        if not isinstance(d, dict) or d.get("platform") != "coupang":
            continue
        pid = clean_pid(d.get("link"))
        if not pid:
            continue
        sale, orig, pct = _int(d.get("sale")), _int(d.get("orig")), _int(d.get("pct"))
        if not sale or not orig:
            continue
        # 이 사이트는 지난 날짜에 올린 딜을 계속 싣고 있다. 가격을 마지막으로 확인한 날짜가
        # 오늘(또는 하루 전)인 것만 '지금 험딜'로 본다 — 오래된 금액이 오르내리는 것을 막는다.
        price_dates = [h.get("date") for h in (d.get("priceHistory") or []) if isinstance(h, dict) and h.get("date")]
        note_date = re.match(r'\s*(\d{4}-\d{2}-\d{2})', str(d.get("note") or ""))
        stamps = list(price_dates) + ([note_date.group(1)] if note_date else [])
        if not stamps or not recent_date(max(stamps), now, days=0):
            skipped_old += 1
            continue
        pts = [_int(h.get("price")) for h in (d.get("priceHistory") or []) if isinstance(h, dict)]
        pts = [p for p in pts if p]
        if pts and sale > min(pts):
            continue                      # 지금이 최저가가 아니면 뺀다
        if len(pts) >= 2 and min(pts) == max(pts) == sale:
            continue                      # 여러 날 가격이 그대로인 상시 할인
        img = d.get("img") or d.get("image") or ""
        if img and not str(img).startswith("http"):
            img = "https://yeokdaega.pages.dev/" + str(img).lstrip("/")
        if img:
            IMAGE_MAP[str(pid)] = img
        items.append(make_deal(mall="coupang", pid=pid, name=d.get("name"), sale=sale,
                               orig=orig, pct=pct, img=img, source="오늘역대가",
                               posted_at=parse_iso(str(max(stamps)) + "T00:00:00+09:00"),
                               cafe=False))
    if not items:
        raise ValueError("오늘 확인된 70%%↑ 딜 없음(오래된 딜 %d건 제외)" % skipped_old)
    return [x for x in items if x]


# ------------------------------------------------------------------ 2) 핫딜뷰(RSS)
def src_hotdealview(now):
    body = fetch("https://hotdealview.com/rss.xml")
    blocks = re.findall(r"<item>(.*?)</item>", body, re.S)
    if not blocks:
        raise ValueError("<item> 없음(피드 형식 변경?)")

    def tag(block, name):
        mm = re.search(r"<%s[^>]*>(.*?)</%s>" % (name, name), block, re.S)
        return mm.group(1).strip() if mm else ""

    items = []
    for b in blocks:
        link = tag(b, "link")
        desc = tag(b, "description")
        title = re.sub(r"<!\[CDATA\[|\]\]>", "", tag(b, "title")).strip()
        slug = re.search(r"live-coupang-(\d+)", link)
        if not slug:
            continue
        ts = parse_rfc822(tag(b, "pubDate"))
        if not ts or now - ts > SOURCE_MAX_AGE_H * 3600:
            continue                      # 오래된 글의 금액은 지금과 다를 수 있다
        pct = re.search(r"할인율\s*(\d+)%", desc)
        price = re.search(r"현재가\s*([\d,]+)원", desc)
        per = re.search(r"1개당\s*([\d,]+)원", desc)
        media = re.search(r'<media:content[^>]+url="([^"]+)"', b)
        img_url = html.unescape(media.group(1)).strip() if media else None
        sale_val = _int(price.group(1)) if price else None
        per_val = _int(per.group(1)) if per else None
        unit_hint = ""
        if sale_val and per_val and per_val > 0 and sale_val >= per_val * 2:
            est_qty = round(sale_val / per_val)
            if est_qty >= 2 and not re.search(r"\d+\s*(개|팩|입|병|포|세트|박스|통|롤|매|봉|캔|g|kg|ml|L)\b", title, re.I):
                unit_hint = f" · 약 {est_qty}개(개당 {per_val:,}원)"
        elif not re.search(r"\d+\s*(개|팩|입|병|포|세트|박스|통|롤|매|봉|캔|g|kg|ml|L)\b", title, re.I):
            unit_hint = " · 수량·옵션 미표기(쿠팡 확인)"
        items.append(make_deal(mall="coupang", pid=slug.group(1), name=title,
                               sale=sale_val,
                               pct=pct.group(1) if pct else None,
                               img=img_url,
                               source="핫딜뷰", posted_at=ts,
                               cat=norm_cat(tag(b, "category")),
                               note="핫딜뷰 표기 할인율" + unit_hint, cafe=False))
    return [x for x in items if x]


# ------------------------------------------------------------------ 3) 핫딜 특가(골드박스)
def src_kimgoon(now):
    body = fetch("https://hotdeal.kimgoon.kr/")
    text = rsc_text(body)
    if not text:
        raise ValueError("Next.js RSC 데이터 없음")
    prods = {}
    for arr in json_arrays(text, "products"):
        for p in arr:
            if isinstance(p, dict) and p.get("discountRate") is not None and p.get("externalId"):
                prods[str(p["externalId"])] = p
    items = []
    for pid, p in prods.items():
        if not pid.isdigit():
            continue
        items.append(make_deal(mall="coupang", pid=pid, name=p.get("title"),
                               sale=p.get("salePrice"), orig=p.get("originalPrice"),
                               pct=p.get("discountRate"), source="핫딜 특가(골드박스)",
                               note="골드박스 편성", cafe=False))
    return [x for x in items if x]


# ------------------------------------------------------------------ 4) 핫딜몬
def src_hotdealmon(now):
    body = fetch("https://hotdealmon.com/")
    text = rsc_text(body)
    if not text:
        raise ValueError("Next.js RSC 데이터 없음")
    found = {}
    for arr in json_arrays(text, "deals"):
        for d in arr:
            if isinstance(d, dict) and str(d.get("slug", "")).startswith("p"):
                found[d["slug"]] = d
    items = []
    for slug, d in found.items():
        pid = slug[1:]
        if not pid.isdigit():
            continue
        checked = parse_iso(d.get("checked_at"))
        if not checked or now - checked > SOURCE_MAX_AGE_H * 3600:
            continue                      # 확인한 지 오래된 가격은 지금과 다를 수 있다
        img = d.get("image") or d.get("img") or ""
        if img:
            IMAGE_MAP[str(pid)] = img
        items.append(make_deal(mall="coupang", pid=pid,
                               name=d.get("name") or d.get("title"),
                               sale=d.get("sale_price"), orig=d.get("origin_price"),
                               pct=d.get("discount_rate"), img=img, source="핫딜몬",
                               posted_at=checked,
                               note="사람이 확인한 가격", cafe=False))
    if not items and not found:
        raise ValueError("deals 배열 없음(형식 변경?)")
    return [x for x in items if x]


# ------------------------------------------------------------------ 5) 모아핫딜
def src_taxmoa(now):
    body = fetch("https://deal.taxmoa.com/")
    m = re.search(r"DEALS\s*=\s*\[", body)
    if not m:
        raise ValueError("DEALS 배열 없음")
    depth, i = 0, m.end() - 1
    while i < len(body):
        if body[i] == "[":
            depth += 1
        elif body[i] == "]":
            depth -= 1
            if depth == 0:
                break
        i += 1
    deals = json.loads(body[m.end() - 1:i + 1])
    items, resolved = [], 0
    for d in deals:
        if str(d.get("store")) != "coupang":
            continue
        link = str(d.get("url") or "")
        pid = clean_pid(link)
        pct = _int(d.get("disc"))
        if not pid and pct and pct >= 70 and resolved < 25 and "coupang.com" in link:
            resolved += 1
            try:
                pid = clean_pid(resolve_short(link))
            except Exception:
                pid = None
        if not pid:
            continue
        items.append(make_deal(mall="coupang", pid=pid, name=d.get("name"), sale=d.get("price"),
                               orig=d.get("orig"), pct=pct, img=d.get("img") or d.get("image"),
                               source="모아핫딜", note="사이트 표기 할인율", cafe=False))
    return [x for x in items if x]


# ------------------------------------------------------------------ 6) 딱딜
def src_ddakdeal(now):
    body = fetch("https://ddakdeal.github.io/")
    rows = re.findall(r'<li><a class="row" href="([^"]+)"[^>]*>(.*?)</a></li>', body, re.S)
    if not rows:
        raise ValueError("상품 행 없음(형식 변경?)")
    items, resolved = [], 0
    for href, inner in rows:
        def field(cls):
            mm = re.search(r'class="%s">([^<]+)<' % cls, inner)
            return mm.group(1).strip() if mm else ""

        pid = None
        if "coupang.com" in href and resolved < 20:
            resolved += 1
            try:
                pid = clean_pid(resolve_short(href))
            except Exception:
                pid = None
        if not pid:
            continue
        rate = re.search(r"(\d{1,3})", field("rate"))
        items.append(make_deal(mall="coupang", pid=pid, name=field("name"),
                               sale=_num(field("price")), orig=_num(field("orig")),
                               pct=rate.group(1) if rate else None, source="딱딜",
                               note="골드박스 50선", cafe=False))
    return [x for x in items if x]


# ------------------------------------------------------------------ 7) 네이버 카페 '핫딜은 못참지'
COOLNOVO = 24651941
COOLNOVO_REF = "https://cafe.naver.com/coolnovo"


def _cafe_articles(clubid, referer, pages=(1, 2), per=50, menus=None):
    out = []
    for page in pages:
        url = ("https://apis.naver.com/cafe-web/cafe2/ArticleListV2dot1.json"
               "?search.clubid=%d&search.page=%d&search.perPage=%d" % (clubid, page, per))
        try:
            data = json.loads(fetch(url, referer=referer))
        except Exception:
            continue
        arts = data.get("message", {}).get("result", {}).get("articleList", []) or []
        for a in arts:
            if menus and a.get("menuId") not in menus:
                continue
            if a.get("blindArticle"):
                continue
            a["_subject"] = htmllib.unescape(a.get("subject") or "").strip()
            if not a["_subject"]:
                continue
            out.append(a)
    return out


def _cafe_body(clubid, referer, aid):
    url = "https://apis.naver.com/cafe-web/cafe-articleapi/v2.1/cafes/%d/articles/%s" % (clubid, aid)
    data = json.loads(fetch(url, referer=referer))
    art = data.get("result", {}).get("article", {})
    body = art.get("contentHtml") or ""
    hrefs = [htmllib.unescape(h) for h in re.findall(r'href="([^"]+)"', body)]
    imgs = [htmllib.unescape(s) for s in re.findall(r'src="([^"]+)"', body)]
    return hrefs, imgs


def _is_naver_product_url(u):
    """스마트스토어·브랜드스토어의 상품 페이지인지(/products/ 포함)."""
    try:
        parts = urllib.parse.urlsplit(u)
    except Exception:
        return False
    host = parts.netloc.lower()
    ok_host = any(host == h or host.endswith("." + h) for h in
                  ("smartstore.naver.com", "brand.naver.com"))
    return ok_host and "/products/" in parts.path


def _pick_naver_product(hrefs, name):
    """한 글에 네이버 링크가 여러 개면 상품 페이지(/products/)를 행사 페이지보다 먼저 고른다."""
    cands = [h for h in hrefs if any(k in h for k in NAVER_HINTS)][:4]
    fallback = None
    for h in cands:
        u = naver_link(h, name)
        if not _is_naver_deal_page(u):
            continue
        if _is_naver_product_url(u):
            return u
        if fallback is None:
            fallback = u
    return fallback


def _pick_link(hrefs, kind):
    hints = COUPANG_HINTS if kind == "coupang" else NAVER_HINTS
    for u in hrefs:
        if any(k in u for k in hints):
            return u
    return None


def _pick_img(imgs):
    for u in imgs:
        if any(k in u for k in ("coupangcdn", "shop-phinf", "shopping-phinf", "pstatic.net")):
            if "dthumb-phinf" in u:
                qs = urllib.parse.parse_qs(urllib.parse.urlsplit(u).query)
                if qs.get("src"):
                    u = urllib.parse.unquote(qs["src"][0]).strip('"')
            return u
    return None


def _coolnovo_items(prefix, kind, source_label, max_age_h, now):
    """[ㅋㅍ] 또는 [네이버] 로 시작하는 최근 글만 골라 상품을 뽑는다."""
    arts = _cafe_articles(COOLNOVO, COOLNOVO_REF, pages=(1, 2), per=50)
    picked = []
    for a in arts:
        if not a["_subject"].startswith(prefix):
            continue
        ts = int(a.get("writeDateTimestamp", 0) // 1000) if a.get("writeDateTimestamp") else None
        if not ts or now - ts > max_age_h * 3600:
            continue
        picked.append((a, ts))
    picked = picked[:40]

    def one(a_ts):
        a, ts = a_ts
        hrefs, imgs = _cafe_body(COOLNOVO, COOLNOVO_REF, a["articleId"])
        link = _pick_link(hrefs, kind)
        name = re.sub(r'^\s*\[[^\]]{1,20}\]\s*', '', a["_subject"])
        price = _num(a["_subject"])
        if kind == "coupang":
            pid = clean_pid(link) if link else None
            if not pid and link:
                try:
                    pid = clean_pid(resolve_short(link))
                except Exception:
                    pid = None
            if not pid:
                return None
            return make_deal(mall="coupang", pid=pid, name=name, sale=price,
                             img=_pick_img(imgs), source=source_label, posted_at=ts,
                             note="카페 특가", cafe=True)
        url = naver_link(link, clean_name(name)) if link else None
        if not url or not _is_naver_deal_page(url):
            return None                      # 상품 주소를 확인할 수 없으면 넣지 않는다
        pid = "cn%d" % a["articleId"]
        return make_deal(mall="naver", pid=pid, name=name, sale=price,
                         img=_pick_img(imgs), source=source_label, posted_at=ts,
                         url=url, note="카페 특가", cafe=True)

    out = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for res in ex.map(lambda x: _safe(one, x), picked):
            if res:
                out.append(res)
    return out


def src_coolnovo_coupang(now):
    return _coolnovo_items("[ㅋㅍ", "coupang", "핫딜은 못참지(네이버카페)", 4, now)


def src_coolnovo_naver(now):
    return _coolnovo_items("[네이버", "naver", "핫딜은 못참지(네이버카페)", 6, now)


def _safe(fn, arg):
    try:
        return fn(arg)
    except Exception:
        return None


# ------------------------------------------------------------------ 8) 아카라이브 핫딜
ARCA_STORES = {"쿠팡": "coupang", "네이버": "naver", "네이버쇼핑": "naver"}


def _arca_rows(page):
    body = fetch("https://arca.live/b/hotdeal?p=%d" % page, referer="https://arca.live/b/hotdeal")
    rows = []
    for chunk in body.split('<div class="vrow hybrid">')[1:]:
        store = re.search(r'class="deal-store">([^<]+)<', chunk)
        aid = re.search(r'class="title hybrid-title" href="/b/hotdeal/(\d+)', chunk)
        title = re.search(r'class="title hybrid-title"[^>]*>(.*?)<span class="info"', chunk, re.S)
        price = re.search(r'class="deal-price">([^<]*)<', chunk)
        when = re.search(r'<time datetime="([^"]+)"', chunk)
        thumb = re.search(r'class="vrow-preview">\s*<img src="([^"]+)"', chunk)
        if not (store and aid):
            continue
        rows.append({
            "store": htmllib.unescape(store.group(1)).strip(),
            "aid": aid.group(1),
            "title": htmllib.unescape(re.sub(r'<[^>]+>', ' ', title.group(1))).strip() if title else "",
            "price": _num(price.group(1)) if price else None,
            "ts": parse_iso(when.group(1)) if when else None,
            "thumb": htmllib.unescape(thumb.group(1)) if thumb else None,
        })
    return rows


def _arca_link(aid):
    body = fetch("https://arca.live/b/hotdeal/%s" % aid, referer="https://arca.live/b/hotdeal")
    for raw in re.findall(r'href="(https?://[^"]+)"', body):
        u = htmllib.unescape(raw)
        if "unsafelink.com/" in u:
            u = u.split("unsafelink.com/", 1)[1]
        if any(k in u for k in COUPANG_HINTS):
            return "coupang", u
        if any(k in u for k in NAVER_HINTS):
            return "naver", u
    return None, None


def src_arca(now, max_age_h=4, pages=(1, 2, 3), limit=20):
    rows = []
    for p in pages:
        try:
            rows.extend(_arca_rows(p))
        except Exception:
            continue
    if not rows:
        raise ValueError("목록을 읽지 못함(형식 변경 또는 차단)")
    picked = [r for r in rows if r["store"] in ARCA_STORES and r["ts"] and now - r["ts"] <= max_age_h * 3600]
    if not picked:
        return []

    def one(r):
        time.sleep(0.8)                    # 429(요청 과다)를 피하려고 천천히 한 건씩
        mall, link = _arca_link(r["aid"])
        if not mall:
            return None
        if mall == "coupang":
            pid = clean_pid(link)
            if not pid:
                try:
                    pid = clean_pid(resolve_short(link))
                except Exception:
                    pid = None
            if not pid:
                return None
            return make_deal(mall="coupang", pid=pid, name=r["title"], sale=r["price"],
                             img=r["thumb"], source="아카라이브 핫딜", posted_at=r["ts"],
                             note="커뮤니티 특가", cafe=True)
        pid = "a%s" % r["aid"]
        return make_deal(mall="naver", pid=pid, name=r["title"], sale=r["price"],
                         img=r["thumb"], source="아카라이브 핫딜", posted_at=r["ts"],
                         url=naver_link(link, clean_name(r["title"])),
                         note="커뮤니티 특가", cafe=True)

    out = []
    for r in picked[:limit * 2]:
        try:
            res = one(r)
        except urllib.error.HTTPError as exc:
            if exc.code == 429:
                break                      # 더 두드리지 않고 여기서 멈춘다
            continue
        except Exception:
            continue
        if res:
            out.append(res)
        if len(out) >= limit:
            break
    return out


# ------------------------------------------------------------------ 9) 네이버 카페(핫딜몬·맘이베베·정가거부)
CAFES = [
    {"key": "hdmonster", "label": "핫딜몬(네이버카페)", "clubid": 30595112,
     "slug": "hdmonster", "menus": {5, 4, 19, 6, 18, 20}},
    {"key": "skybluezw4rh", "label": "맘이베베(네이버카페)", "clubid": 29434212,
     "slug": "skybluezw4rh", "menus": {2, 91}},
    {"key": "wjdrkrjqn", "label": "정가거부(네이버카페)", "clubid": 30786704,
     "slug": "wjdrkrjqn", "menus": {21}},
]
NOTICE_RE = re.compile(r'^\s*(?:\[?\s*공지|📌|필독)')


def src_cafe(cafe, now, max_age_h=4, limit=20):
    referer = "https://cafe.naver.com/%s" % cafe["slug"]
    arts = _cafe_articles(cafe["clubid"], referer, pages=(1, 2), per=50, menus=cafe["menus"])
    if not arts:
        raise ValueError("글 목록을 읽지 못함(비공개 전환 또는 차단)")
    picked = []
    for a in arts:
        if NOTICE_RE.search(a["_subject"]):
            continue
        ts = int(a.get("writeDateTimestamp", 0) // 1000) if a.get("writeDateTimestamp") else None
        if not ts or now - ts > max_age_h * 3600:
            continue
        picked.append((a, ts))
    picked.sort(key=lambda x: -x[1])
    picked = picked[:limit * 2]

    def one(a_ts):
        a, ts = a_ts
        hrefs, imgs = _cafe_body(cafe["clubid"], referer, a["articleId"])
        link = _pick_link(hrefs, "coupang") or _pick_link(hrefs, "naver")
        if not link:
            return None
        mall = "coupang" if any(k in link for k in COUPANG_HINTS) else "naver"
        price = _num(a["_subject"])
        if mall == "coupang":
            pid = clean_pid(link)
            if not pid:
                try:
                    pid = clean_pid(resolve_short(link))
                except Exception:
                    pid = None
            if not pid:
                return None
            return make_deal(mall="coupang", pid=pid, name=a["_subject"], sale=price,
                             img=_pick_img(imgs), source=cafe["label"], posted_at=ts,
                             note="커뮤니티 특가", cafe=True)
        pid = "%s%d" % (cafe["key"][:3], a["articleId"])
        url = _pick_naver_product(hrefs, clean_name(a["_subject"]))
        if not url or not _is_naver_deal_page(url):
            return None
        return make_deal(mall="naver", pid=pid, name=a["_subject"], sale=price,
                         img=_pick_img(imgs), source=cafe["label"], posted_at=ts,
                         url=url,
                         note="커뮤니티 특가", cafe=True)

    out = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for res in ex.map(lambda x: _safe(one, x), picked):
            if res:
                out.append(res)
            if len(out) >= limit:
                break
    return out


# ------------------------------------------------------------------ 10) 꿀타임(역대 최저가)
def _kkul_product(slug):
    body = fetch("https://kkultime.co.kr/p/%s" % slug, referer="https://kkultime.co.kr/hot-deals")
    go = re.search(r'href="(/go/[^"]+)"', body)
    if not go:
        return None, None
    url = "https://kkultime.co.kr" + htmllib.unescape(go.group(1))
    pid = None
    for _ in range(3):
        try:
            loc = resolve_short(url)
        except Exception:
            break
        if not loc:
            break
        pid = clean_pid(loc)
        if pid:
            break
        url = loc if loc.startswith("http") else urllib.parse.urljoin(url, loc)
    img = re.search(r'(https://thumbnail\.coupangcdn\.com/thumbnails/remote/(?:492|1000)x\d+ex/[^"\s]+)', body)
    return pid, (htmllib.unescape(img.group(1)) if img else None)


def src_kkultime(now, max_age_h=4, limit=12):
    body = fetch("https://kkultime.co.kr/feed.xml", referer="https://kkultime.co.kr/hot-deals")
    rows = []
    for blk in re.findall(r"<item>(.*?)</item>", body, re.S):
        title = re.search(r"<title>(.*?)</title>", blk, re.S)
        link = re.search(r"<link>(.*?)</link>", blk, re.S)
        pub = re.search(r"<pubDate>([^<]+)<", blk)
        if not (title and link and pub):
            continue
        slug = htmllib.unescape(link.group(1)).rstrip("/").rsplit("/", 1)[-1]
        ts = parse_rfc822(pub.group(1).strip())
        if not slug or not ts or now - ts > max_age_h * 3600:
            continue
        rows.append({"slug": slug, "title": htmllib.unescape(title.group(1)), "ts": ts})
    if not rows:
        raise ValueError("최근 3시간 새 글 없음")
    rows.sort(key=lambda r: -r["ts"])

    def one(r):
        pid, thumb = _kkul_product(r["slug"])
        if not pid:
            return None
        name = re.sub(r'\s*가\s*격\s*[\d,]+\s*원.*$', '', r["title"]).strip()
        m = re.search(r'가\s*격\s*([\d,]+)\s*원', r["title"])
        return make_deal(mall="coupang", pid=pid, name=name,
                         sale=_int(m.group(1)) if m else None, img=thumb,
                         source="꿀타임(역대최저가)", posted_at=r["ts"],
                         note="역대 최저가", cafe=True)

    out = []
    with ThreadPoolExecutor(max_workers=4) as ex:
        for res in ex.map(lambda x: _safe(one, x), rows[:limit * 2]):
            if res:
                out.append(res)
            if len(out) >= limit:
                break
    return out


# ------------------------------------------------------------------ 11) 핫딜모음(카페·커뮤니티 모음)
def _sumimasen_comm(href):
    table = [("imsanbu", "맘스홀릭 베이비"), ("skybluezw4rh", "맘이베베"), ("coolnovo", "핫딜은 못참지"),
             ("wjdrkrjqn", "정가거부"), ("hdmonster", "핫딜몬"), ("quasarzone", "퀘이사존"),
             ("ppomppu", "뽐뿌"), ("fmkorea", "에펨코리아"), ("ruliweb", "루리웹"),
             ("arca.live", "아카라이브"), ("eomisae", "어미새"), ("clien", "클리앙"),
             ("dealbada", "딜바다")]
    for key, name in table:
        if key in href:
            return name
    return "핫딜모음"


def src_sumimasen(now, max_age_h=4, limit=80):
    out, seen = [], set()
    stores = [
        ("쿠팡", "coupang", None, 25),
        ("네이버", "naver", None, 20),
        ("지마켓", "other", "G마켓", 8),
        ("11번가", "other", "11번가", 8),
        ("SSG", "other", "SSG", 6),
        ("옥션", "other", "옥션", 6),
        ("롯데온", "other", "롯데온", 6),
        ("카카오톡딜", "other", "카카오톡딜", 6),
        ("오늘의집", "other", "오늘의집", 6),
        ("토스", "other", "토스", 5),
        ("무신사", "other", "무신사", 5),
        ("컬리", "other", "컬리", 5),
    ]
    for store_q, mall, m_label, cap in stores:
        u = "https://hotdeal.sumimasen.dev/?store=%s" % urllib.parse.quote(store_q)
        try:
            body = fetch(u, referer="https://hotdeal.sumimasen.dev/")
        except Exception:
            continue
        store_cnt = 0
        for blk in body.split('<article class="deal-row">')[1:]:
            if "종료" in blk[:300]:
                continue
            ts = ago_ts(blk, now)
            if not ts or now - ts > max_age_h * 3600:
                continue
            t_m = re.search(r'class="row-title" href="([^"]+)"[^>]*>(.*?)</a>', blk, re.S)
            if not t_m:
                continue
            href = htmllib.unescape(t_m.group(1))
            title = htmllib.unescape(re.sub(r'<[^>]+>', '', t_m.group(2))).strip()
            if not title or title in seen:
                continue
            p_m = re.search(r'class="price">([^<]+)<', blk)
            img_m = re.search(r'<div class="thumb"><img src="([^"]+)"', blk)
            comm = _sumimasen_comm(href)
            link = href
            aid = re.search(r'arca\.live/b/hotdeal/(\d+)', href)
            if mall == "coupang":
                if not aid:
                    continue                      # 쿠팡 상품ID를 뽑을 수 있는 글만
                m2, l2 = _safe(_arca_link, aid.group(1)) or (None, None)
                if m2 != "coupang":
                    continue
                link = l2
            elif mall == "naver":
                if aid:
                    m2, l2 = _safe(_arca_link, aid.group(1)) or (None, None)
                    if m2 == "naver":
                        link = l2
                if not _is_naver_deal_page(link):
                    continue                      # 상품 주소를 확인할 수 없는 글은 뻩준다
            if mall == "coupang":
                pid = clean_pid(link)
                if not pid:
                    try:
                        pid = clean_pid(resolve_short(link))
                    except Exception:
                        pid = None
                if not pid:
                    continue
                item = make_deal(mall="coupang", pid=pid, name=title,
                                 sale=_num(p_m.group(1)) if p_m else None,
                                 img=htmllib.unescape(img_m.group(1)) if img_m else None,
                                 source="%s(핫딜모음)" % comm, posted_at=ts,
                                 note="커뮤니티 특가", cafe=True)
            elif mall == "naver":
                item = make_deal(mall="naver",
                                 pid="sm" + hashlib.md5(title.encode("utf-8")).hexdigest()[:10],
                                 name=title, sale=_num(p_m.group(1)) if p_m else None,
                                 img=htmllib.unescape(img_m.group(1)) if img_m else None,
                                 source="%s(핫딜모음)" % comm, posted_at=ts,
                                 url=naver_link(link, clean_name(title)),
                                 note="커뮤니티 특가", cafe=True)
            else:
                item = make_deal(mall="other", mall_label=m_label,
                                 pid="sm" + hashlib.md5((m_label + title).encode("utf-8")).hexdigest()[:10],
                                 name=title, sale=_num(p_m.group(1)) if p_m else None,
                                 img=htmllib.unescape(img_m.group(1)) if img_m else None,
                                 source="%s(핫딜모음)" % comm, posted_at=ts,
                                 url=link,
                                 note="커뮤니티 특가", cafe=True)
            if item:
                seen.add(title)
                out.append(item)
                store_cnt += 1
            if store_cnt >= cap or len(out) >= limit:
                break
        if len(out) >= limit:
            break
    return out


# ------------------------------------------------------------------ 실행
SOURCES = [
    ("오늘역대가", src_yeokdaega),
    ("핫딜뷰", src_hotdealview),
    ("핫딜 특가(골드박스)", src_kimgoon),
    ("핫딜몬", src_hotdealmon),
    ("모아핫딜", src_taxmoa),
    ("딱딜", src_ddakdeal),
    ("핫딜은 못참지-쿠팡", src_coolnovo_coupang),
    ("핫딜은 못참지-네이버", src_coolnovo_naver),
    ("아카라이브 핫딜", src_arca),
    ("네이버카페 핫딜몬", lambda now: src_cafe(CAFES[0], now)),
    ("네이버카페 맘이베베", lambda now: src_cafe(CAFES[1], now)),
    ("네이버카페 정가거부", lambda now: src_cafe(CAFES[2], now)),
    ("꿀타임(역대최저가)", src_kkultime),
    ("핫딜모음", src_sumimasen),
]


IMG_RE = re.compile(r'https://search\.pstatic\.net/common/\?src=[^"\'\s\\<>]+')


def naver_image(name):
    """상품명으로 네이버 이미지 검색을 한 번 하고 첫 쓸만한 사진 주소를 가져온다."""
    q = urllib.parse.quote((name or "")[:35])
    body = fetch("https://m.search.naver.com/search.naver?where=m_image&query=" + q,
                 referer="https://m.search.naver.com/", timeout=10, limit=900_000)
    body = body.replace("\\u0026", "&")
    cands = []
    for m in IMG_RE.finditer(body):
        u = htmllib.unescape(m.group(0))
        low = u.lower()
        if any(bad in low for bad in ("blogpfthumb", "logo", "favicon", "profile", "sprite")):
            continue
        cands.append(u)
        if len(cands) >= 40:
            break
    # 쇼핑 상품 사진을 먼저 고르고, 없으면 첫 이미지를 쓴다.
    for u in cands:
        if any(good in u.lower() for good in ("shopping-phinf", "shop-phinf", "coupangcdn")):
            return u
    return cands[0] if cands else None


def pid_of(deal):
    i = str(deal.get("id") or "")
    return i.split("_", 1)[1] if i.startswith("c_") else None


def fill_images(deals, limit=80, workers=6):
    """사진이 없는 딜을 ① 다른 소스의 같은 상품 사진 → ② 네이버 이미지 검색 순서로 채운다."""
    blocked = ("ac.arca.live", "quasarzone.com", "danuri.io", "fmkorea.com", "ppomppu.co.kr", "ruliweb.com")
    for d in deals:
        img = d.get("img") or ""
        if any(h in img for h in blocked):
            d["img"] = None
    missing = [d for d in deals if not d.get("img")]
    if not missing:
        return 0
    filled = 0
    for d in missing:
        pid = pid_of(d)
        if pid and IMAGE_MAP.get(pid):
            d["img"] = IMAGE_MAP[pid]
            filled += 1
    todo = [d for d in missing if not d.get("img")][:limit]
    if not todo:
        return filled
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(_safe, naver_image, d["name"]): d for d in todo}
        for f in as_completed(futs):
            d = futs[f]
            try:
                u = f.result()
            except Exception:
                u = None
            if u:
                d["img"] = u
                filled += 1
    return filled


def resolve_path(path):
    """상대 경로는 이 파일(repo 뿌리) 기준으로 푼다."""
    p = Path(path)
    return p if p.is_absolute() else Path(__file__).resolve().parent / p


def load_prev(path):
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
    except Exception:
        return {}
    out = {}
    for x in data.get("deals", []) or []:
        if isinstance(x, dict) and x.get("id"):
            out[x["id"]] = x
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description="초특가 카페 핫딜 수집기")
    ap.add_argument("--out", default="docs/deals.json")
    ap.add_argument("--keep-minutes", type=int, default=KEEP_MINUTES)
    ap.add_argument("--max", type=int, default=MAX_DEALS)
    args = ap.parse_args(argv)

    now = int(time.time())
    stats, items = [], []
    for name, fn in SOURCES:
        t0 = time.time()
        try:
            got = [x for x in (fn(now) or []) if x]
            stats.append({"name": name, "ok": True, "count": len(got),
                          "secs": round(time.time() - t0, 1)})
            items.extend(got)
            print("  %-22s OK   %3d건  %.1fs" % (name, len(got), time.time() - t0))
        except Exception as exc:            # 소스 하나가 죽어도 전체는 계속
            stats.append({"name": name, "ok": False, "count": 0,
                          "error": "%s: %s" % (type(exc).__name__, str(exc)[:140])})
            print("  %-22s FAIL %s" % (name, "%s: %s" % (type(exc).__name__, str(exc)[:120])))

    prev = load_prev(resolve_path(args.out))
    merged = {}
    naver_seen = set()
    for x in items:
        if x["mall"] == "naver":
            if x["url"] in naver_seen:
                continue                      # 같은 네이버 상품이 여러 소스에 있으면 하나만
            naver_seen.add(x["url"])
        cur = merged.get(x["id"])
        if cur is None:
            merged[x["id"]] = x
        else:                                # 같은 상품이 여러 소스에 있으면 할인 큰 쪽을 남긴다
            if (x.get("pct") or 0, -(x.get("sale") or 0)) > (cur.get("pct") or 0, -(cur.get("sale") or 0)):
                merged[x["id"]] = x
            cur2 = merged[x["id"]]
            if cur2.get("img") is None and cur.get("img"):
                cur2["img"] = cur["img"]

    keep_sec = args.keep_minutes * 60
    deals = []
    for x in merged.values():
        p = prev.get(x["id"])
        # 발견 시각은 '우리가 처음 본 때'다. 글이 더 새로우면 그 게시 시각부터 센다.
        first_seen = int(p["firstSeen"]) if p and p.get("firstSeen") else now
        if x.get("postedAt") and int(x["postedAt"]) > first_seen:
            first_seen = int(x["postedAt"])
        if now - first_seen > keep_sec:
            continue
        x["firstSeen"] = int(first_seen)
        x["isNew"] = p is None
        if not x.get("img") and p and p.get("img"):
            x["img"] = p["img"]          # 지난 회차에 받아 둔 사진을 그대로 쓴다(이미지 검색 요청을 줄인다)
        # 직전 가격·역대 최저가 표시용(이전 회차의 deals.json 을 이어받는다)
        if p:
            prev_sale = _int(p.get("sale"))
            x["prevSale"] = p.get("prevSale") if prev_sale == x["sale"] else prev_sale
            base = _int(p.get("minSale")) or prev_sale or x["sale"]
            x["minSale"] = min(base, x["sale"])
            x["isLow"] = x["sale"] < base
        else:
            x["prevSale"] = None
            x["minSale"] = x["sale"]
            x["isLow"] = False
        deals.append(x)

    deals.sort(key=lambda d: (-(d.get("postedAt") or d.get("firstSeen") or 0), -(d.get("pct") or 0), d.get("sale") or 9_999_999))
    deals = deals[:args.max]

    img_filled = fill_images(deals)
    no_img = sum(1 for d in deals if not d.get("img"))

    stamp = datetime.fromtimestamp(now, KST)
    payload = {
        "generatedAt": stamp.strftime("%Y-%m-%d %H:%M:%S"),
        "generatedTs": now,
        "timezone": "Asia/Seoul",
        "keepMinutes": args.keep_minutes,
        "count": len(deals),
        "sources": stats,
        "deals": deals,
    }
    out = resolve_path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")),
                   encoding="utf-8")

    ok = sum(1 for s in stats if s["ok"])
    cu = sum(1 for d in deals if d["mall"] == "coupang")
    nv = len(deals) - cu
    print("\n%s · %d건 저장 (쿠팡 %d · 네이버 %d) · 사진 %d건 추가(없음 %d) · 소스 정상 %d/%d · %s"
          % (out, len(deals), cu, nv, img_filled, no_img, ok, len(stats), payload["generatedAt"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
