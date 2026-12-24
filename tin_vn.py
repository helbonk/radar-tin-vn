"""Thu thập tin Việt Nam theo 5 mảng, lưu trữ nhiều năm, tách tên riêng để liên kết tin,
tìm tin nóng, và nếu có ANTHROPIC_API_KEY thì nhờ Claude viết ghi chú cho tin nóng.

Chạy:  python tin_vn.py
Xem:   python -m http.server   rồi mở http://localhost:8000  (index.html đọc data/ và ghi_chu/)

data/thang/YYYY-MM.json  mỗi dòng một bài: t tiêu đề, u link, s báo, c mảng (ct/tg/kd/vl/kh),
                         d giờ VN, m mô tả, k chủ đề, e tên riêng (thực thể), n giờ thu thập
data/index.json          danh sách tháng, giờ cập nhật, nguồn lỗi, tên các chủ đề việc làm, mẫu nhận tin khen thưởng
data/nong.json           tin nóng (nhiều báo cùng đưa) và tên đang nóng lên
data/viec.json           việc làm từ xa đang nhận người ở Việt Nam (nguồn: himalayas.app)
ghi_chu/                 ghi chú AI (.md) + ghi_chu/index.json
"""
import gzip, html, json, math, os, re, sys, unicodedata, urllib.request, xml.etree.ElementTree as ET, zlib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path

VN = timezone(timedelta(hours=7))  # Việt Nam không đổi giờ nên khỏi cần tzdata
FMT = "%Y-%m-%d %H:%M"
DATA, NOTES = Path("data"), Path("ghi_chu")
MODEL = "claude-opus-5-6"
MAX_NOTES = 3  # ghi chú AI tối đa mỗi lần chạy, để chặn chi phí
MAX_AGE = 180  # ngày: vài chuyên mục ít bài còn giữ tin từ nhiều năm trước
SECTIONS = {"ct": "Chính trị & Đổi mới", "tg": "Thế giới", "kd": "Kinh doanh", "vl": "Việc làm & Cơ hội", "kh": "Khoa học"}
WEIGHT = {"ct": 2, "vl": 2, "kd": 1, "kh": 1, "tg": 0}  # ưu tiên khi xếp hạng tin nóng

FEEDS = {  # bài có ở nhiều nguồn thì thuộc mảng đứng trước
    "vl": ["https://tuoitre.vn/rss/viec-lam.rss", "https://dantri.com.vn/rss/lao-dong-viec-lam.rss",
           "https://vietnamnet.vn/rss/viec-lam.rss", "https://thanhnien.vn/rss/thoi-su/lao-dong-viec-lam.rss",
           "https://thanhnien.vn/rss/gioi-tre/co-hoi-nghe-nghiep.rss", "https://thanhnien.vn/rss/gioi-tre/khoi-nghiep.rss",
           "https://thanhnien.vn/rss/giao-duc/chon-nghe-chon-truong.rss", "https://www.sggp.org.vn/rss/lao-dong-an-sinh-595.rss",
           "https://hanoimoi.vn/rss/xa-hoi/lao-dong-viec-lam", "https://hanoimoi.vn/rss/xa-hoi/luong-bao-hiem",
           "https://hanoimoi.vn/rss/doanh-nghiep/khoi-nghiep", "https://nguoiquansat.vn/rss/thi-truong/viec-lam",
           "https://cafebiz.vn/rss/nghe-nghiep.rss", "https://cafef.vn/tim-viec-lam.rss"],
    "ct": ["https://vnexpress.net/rss/thoi-su.rss", "https://tuoitre.vn/rss/thoi-su.rss",
           "https://thanhnien.vn/rss/chinh-tri.rss", "https://vietnamnet.vn/rss/chinh-tri.rss"],
    "tg": ["https://vnexpress.net/rss/the-gioi.rss", "https://tuoitre.vn/rss/the-gioi.rss",
           "https://thanhnien.vn/rss/the-gioi.rss", "https://vietnamnet.vn/rss/the-gioi.rss",
           "https://dantri.com.vn/rss/the-gioi.rss"],
    "kd": ["https://vnexpress.net/rss/kinh-doanh.rss", "https://tuoitre.vn/rss/kinh-doanh.rss",
           "https://thanhnien.vn/rss/kinh-te.rss", "https://vietnamnet.vn/rss/kinh-doanh.rss",
           "https://dantri.com.vn/rss/kinh-doanh.rss", "https://cafef.vn/doanh-nghiep.rss",
           "https://cafef.vn/thi-truong-chung-khoan.rss", "https://cafef.vn/tai-chinh-quoc-te.rss",
           "https://congthuong.vn/rss_feed/hoi-nhap-quoc-te", "https://congthuong.vn/rss_feed/thuong-mai",
           "https://baoquocte.vn/rss_feed/kinh-te.rss"],
    "kh": ["https://tuoitre.vn/rss/khoa-hoc.rss", "https://dantri.com.vn/rss/khoa-hoc.rss",
           "https://tiasang.com.vn/rss/khoa-hoc-cong-nghe.rss", "https://www.vietnamplus.vn/rss/khoahoc-213.rss"],
}
# Khoa học trộn với điện thoại, phim ảnh, chuyện làm ăn: như nguồn rộng ở dưới, thêm bài khớp một chủ đề khoa học (vào mảng kh)
KHOA_LAN = ["https://vnexpress.net/rss/khoa-hoc-cong-nghe.rss", "https://vtcnews.vn/rss/khoa-hoc-cong-nghe.rss",
            "https://genk.vn/rss/kham-pha.rss", "https://vov.vn/rss/cong-nghe.rss",
            "https://nongnghiepmoitruong.vn/khoa-hoc---cong-nghe.rss"]
# Nguồn rộng, đủ thứ chuyện: chỉ giữ bài về việc làm (vào mảng vl) hoặc hội nhập kinh tế (vào mảng kd)
WIDE = ["https://vnexpress.net/rss/giao-duc.rss", "https://vnexpress.net/rss/y-kien.rss",
        "https://vnexpress.net/rss/doi-song.rss", "https://tuoitre.vn/rss/giao-duc.rss", "https://tuoitre.vn/rss/nhip-song-tre.rss",
        "https://thanhnien.vn/rss/gioi-tre.rss", "https://thanhnien.vn/rss/thoi-su/dan-sinh.rss", "https://thanhnien.vn/rss/giao-duc.rss",
        "https://thanhnien.vn/rss/cong-nghe.rss", "https://dantri.com.vn/rss/giao-duc.rss", "https://dantri.com.vn/rss/cong-nghe.rss",
        "https://vietnamnet.vn/rss/giao-duc.rss", "https://vietnamnet.vn/rss/doi-song.rss", "https://vietnamnet.vn/rss/tuan-viet-nam.rss",
        "https://tienphong.vn/rss/kinh-te-3.rss", "https://tienphong.vn/rss/gioi-tre-4.rss", "https://nhandan.vn/rss/kinhte-1185.rss",
        "https://www.vietnamplus.vn/rss/kinhte-311.rss", "https://www.vietnamplus.vn/rss/thegioi/asean-356.rss",
        "https://baochinhphu.vn/kinh-te.rss", "https://baochinhphu.vn/xa-hoi.rss", "https://xaydungchinhsach.chinhphu.vn/rss",
        "https://vov.vn/rss/kinh-te.rss", "https://vov.vn/rss/xa-hoi.rss", "https://vtcnews.vn/rss/kinh-te.rss",
        "https://vtcnews.vn/rss/giao-duc.rss", "https://www.sggp.org.vn/rss/kinh-te-89.rss", "https://congthuong.vn/rss_feed/cong-nghiep",
        "https://cafef.vn/vi-mo-dau-tu.rss", "https://cafef.vn/kinh-te-so.rss", "https://cafef.vn/song.rss",
        "https://cafebiz.vn/rss/cau-chuyen-kinh-doanh.rss", "https://cafebiz.vn/rss/startup.rss", "https://soha.vn/rss/kinh-doanh.rss",
        "https://genk.vn/rss/tin-ict.rss", "https://znews.vn/rss/kinh-doanh-tai-chinh.rss", "https://znews.vn/rss/cong-nghe.rss"]

# Chủ đề: tên -> (mảng, từ khóa viết thường, dùng được cú pháp regex)
# shortcut: khớp từ khóa nên vẫn có bài bị gắn nhầm; cần chính xác hơn thì cho AI phân loại
TOT, XAU, LUA_DAO, HOI_NHAP = "Tuyển dụng & thiếu người", "Mất việc & cắt giảm", "Lừa đảo việc làm", "Hội nhập kinh tế & FTA"
NUOC = "(?:nước ngoài|nhật|nhật bản|hàn|hàn quốc|đài loan|đức|úc|singapore|malaysia|phần lan|ba lan|rumani|hungary|canada|israel|new zealand|châu âu)"
XIN_VIEC = "(?:việc làm|tuyển dụng|cộng tác viên|xuất khẩu lao động|làm thêm|xin việc)"
TOPICS = {
    TOT: ("vl", ["tuyển dụng", "ứng tuyển", "(?<!đội )tuyển (?:\\S+ ){0,3}(?:người|lao động|nhân viên|nhân sự|công nhân|kỹ sư)",
                 "(?:nhu cầu|thiếu|thiếu hụt|khan hiếm|khát|săn|cần thêm) (?:nguồn )?(?:nhân lực|lao động|nhân sự|kỹ sư|công nhân)",
                 "cơ hội (?:việc làm|nghề nghiệp)", "(?:ngày hội|phiên giao dịch|sàn giao dịch|hội chợ) việc làm",
                 "(?:tạo|giải quyết|giới thiệu|kết nối) việc làm", "việc làm mới", "nhu cầu tuyển"]),
    XAU: ("vl", ["sa thải", "layoff", "cắt giảm (?:\\S+ ){0,3}(?:nhân sự|lao động|nhân viên|việc làm)", "mất việc(?: làm)?",
                 "(?<!bảo hiểm )(?<!trợ cấp )thất nghiệp", "nợ lương", "chậm lương", "(?:giảm|cắt) lương(?! thực)", "lương giảm", "giảm giờ làm",
                 "khó (?:tìm|xin) việc", "(?:cho|buộc) (?:\\S+ ){0,3}nghỉ việc"]),
    "Lương thưởng & thu nhập": ("vl", ["mức lương(?! hưu)", "tiền lương", "tăng lương(?! thực| hưu)", "lương tối thiểu", "lương cơ sở", "lương thưởng", "thưởng tết",
                                       "thu nhập (?:bình quân|trung bình|của người lao động)", "(?:lương|thu nhập|kiếm).{0,60}triệu(?: đồng)?/tháng", "trả lương(?! hưu)"]),
    "Làm thêm & việc tự do": ("vl", ["làm thêm(?! giờ)", "việc tự do", "lao động tự do", "freelance", "freelancer", "nghề tay trái", "(?<!giả danh )shipper",
                                     "tài xế công nghệ", "xe ôm", "làm việc từ xa", "bán thời gian", "kiếm thêm", "thu nhập thêm", "lao động phi chính thức"]),
    "Hộ kinh doanh & lập nghiệp": ("vl", ["hộ kinh doanh", "khởi nghiệp", "lập nghiệp", "tiểu thương", "buôn bán nhỏ", "(?<!khóa học )làm giàu", "doanh nghiệp siêu nhỏ",
                                          "(?<!doanh )thu (?:tiền|lãi|về) (?:tiền )?t[ỷỉ]", "(?<!doanh )thu (?:\\S+ ){0,3}t[ỷỉ](?: đồng)?(?:/| mỗi )năm"]),
    "Làm việc ở nước ngoài": ("vl", ["xuất khẩu lao động", "làm việc (?:ở|tại) nước ngoài", "(?:lao động|việc làm) ngoài nước",
                                     f"(?:lao động|việc làm) (?:\\S+ ){{0,2}}(?:ở|tại|đi|sang) {NUOC}", f"sang {NUOC} (?:làm việc(?! với)|lao động|làm thuê)",
                                     "thực tập sinh (?:kỹ năng|nhật|tại nhật)", "kỹ năng đặc định", "visa lao động"]),
    "Học nghề & kỹ năng mới": ("vl", ["học nghề", "đào tạo nghề", "trường nghề", "dạy nghề", "giáo dục nghề nghiệp", "chọn nghề", "hướng nghiệp",
                                      "kỹ năng (?:số|nghề|mới|mềm)", "nâng cao (?:tay nghề|kỹ năng (?:nghề|kinh doanh))", "đào tạo lại",
                                      "đào tạo nhân lực (?:công nghệ|bán dẫn|số|trí tuệ|chất lượng)", "nhân lực chất lượng cao",
                                      "sinh viên (?:mới )?ra trường", "thị trường lao động"]),
    "Trợ cấp & quyền lợi lao động": ("vl", ["(?:bảo hiểm|trợ cấp) thất nghiệp", "(?:quyền lợi|hỗ trợ|chăm lo|bảo vệ|chế độ|phúc lợi).{0,40}người lao động",
                                            "người lao động.{0,40}(?:được|quyền|hưởng|hỗ trợ|bảo vệ)", "luật (?:việc làm|lao động)",
                                            "vay vốn (?:\\S+ ){0,3}việc làm", "quỹ quốc gia về việc làm", "lương hưu", "bảo hiểm xã hội", "tai nạn lao động"]),
    LUA_DAO: ("vl", ["việc nhẹ lương cao", "khóa học làm giàu", f"(?:lừa|bẫy|giả danh).{{0,80}}{XIN_VIEC}", f"{XIN_VIEC}.{{0,80}}lừa(?: đảo)?"]),
    HOI_NHAP: ("kd", ["hội nhập (?:kinh tế|quốc tế)", "hiệp định thương mại", "fta", "evfta", "cptpp", "rcep", "khu thương mại tự do",
                      "trung tâm tài chính quốc tế", "chuỗi giá trị toàn cầu", "chuỗi cung ứng toàn cầu"]),
    "Đại hội & nhân sự cấp cao": ("ct", ["đại hội đảng", "đại hội xiv", "bộ chính trị", "ban bí thư", "ban chấp hành trung ương",
                                          "tổng bí thư", "ủy viên bộ chính trị", "bầu giữ chức", "phê chuẩn bổ nhiệm"]),
    "Quốc hội & lập pháp": ("ct", ["quốc hội", "dự luật", "luật sửa đổi", "thông qua luật", "lập pháp", "đại biểu quốc hội", "nghị quyết 66"]),
    "Tinh gọn bộ máy": ("ct", ["tinh gọn", "sắp xếp bộ máy", "sáp nhập tỉnh", "sáp nhập xã", "chính quyền hai cấp",
                                "chính quyền 2 cấp", "đơn vị hành chính", "tinh giản biên chế"]),
    "Kinh tế tư nhân": ("ct", ["kinh tế tư nhân", "nghị quyết 68", "khu vực tư nhân", "doanh nghiệp tư nhân"]),
    "Khoa học công nghệ & chuyển đổi số": ("ct", ["chuyển đổi số", "khoa học công nghệ", "đổi mới sáng tạo", "nghị quyết 57",
                                                   "trí tuệ nhân tạo", "bán dẫn", "chính phủ số"]),
    "Chống tham nhũng, lãng phí": ("ct", ["tham nhũng", "lãng phí", "tiêu cực", "khởi tố", "bắt tạm giam", "truy tố", "xét xử"]),
    "Thể chế & cải cách": ("ct", ["thể chế", "cải cách", "thủ tục hành chính", "phân cấp", "phân quyền", "điểm nghẽn",
                                   "kỷ nguyên vươn mình", "kỷ nguyên mới"]),
    "Hội nhập & đối ngoại": ("ct", ["hội nhập quốc tế", "đối ngoại", "hội đàm", "điện đàm", "đối tác chiến lược",
                                     "thăm chính thức", "thăm cấp nhà nước", "nghị quyết 59"]),
    "Hạ tầng chiến lược": ("ct", ["cao tốc", "đường sắt", "metro", "sân bay long thành", "điện hạt nhân", "vành đai"]),
    "Xung đột & an ninh": ("tg", ["xung đột", "chiến sự", "chiến tranh", "ngừng bắn", "tên lửa(?! đẩy)", "không kích", "đình chiến", "quân đội"]),
    "Thương mại & thuế quan": ("tg", ["thuế quan", "thuế đối ứng", "chiến tranh thương mại", "áp thuế"]),
    "Biển Đông & chủ quyền": ("tg", ["biển đông", "hoàng sa", "trường sa", "chủ quyền"]),
    "Ngoại giao & thượng đỉnh": ("tg", ["thượng đỉnh", "liên hợp quốc", "hội nghị cấp cao", "g20", "g7", "apec", "brics", "đàm phán"]),
    "Bầu cử & chính trường": ("tg", ["bầu cử", "tranh cử", "chính trường", "phe đối lập", "luận tội", "nội các"]),
    "Kinh tế toàn cầu": ("tg", ["kinh tế toàn cầu", "suy thoái", "fed", "ecb", "giá dầu", "chuỗi cung ứng"]),
    "Ngân hàng & lãi suất": ("kd", ["lãi suất", "ngân hàng", "tín dụng", "nợ xấu"]),
    "Tỷ giá & vàng": ("kd", ["tỷ giá", "giá vàng", "vàng miếng", "vàng nhẫn", "đồng usd", "ngoại tệ"]),
    "Chứng khoán": ("kd", ["chứng khoán", "vn-index", "cổ phiếu", "niêm yết", "nâng hạng", "khối ngoại"]),
    "Bất động sản": ("kd", ["bất động sản", "chung cư", "nhà ở xã hội", "giá nhà", "dự án nhà ở"]),
    "FDI & đầu tư": ("kd", ["fdi", "vốn ngoại", "đầu tư nước ngoài", "đầu tư công", "giải ngân", "dòng vốn"]),
    "Xuất nhập khẩu": ("kd", ["xuất khẩu", "nhập khẩu", "thặng dư thương mại", "kim ngạch"]),
    "Doanh nghiệp & thương vụ": ("kd", ["thâu tóm", "m&a", "lợi nhuận", "doanh thu", "phá sản", "ipo", "thương vụ", "lãi ròng", "lỗ ròng"]),
    "Giá cả & năng lượng": ("kd", ["giá xăng", "xăng dầu", "giá điện", "cpi", "lạm phát", "điện gió", "điện mặt trời", "năng lượng tái tạo"]),
    "Tăng trưởng & ngân sách": ("kd", ["gdp", "tăng trưởng kinh tế", "tăng trưởng hai con số", "tăng trưởng 2 con số", "ngân sách"]),
    "Công nghệ & khởi nghiệp": ("kd", ["startup", "khởi nghiệp", "thương mại điện tử", "fintech", "tài sản số", "tiền mã hóa", "bitcoin"]),
    "Vũ trụ & thiên văn": ("kh", ["(?<!đa )(?<!hàng không )vũ trụ(?! (?:marvel|điện ảnh|dc))", "nasa", "starship", "(?<!vì )(?<!tại )(?<!làm )sao (?:hỏa|mộc|thổ(?! nhĩ)|chổi|băng)",
                                  "phóng (?:\\S+ ){0,3}vệ tinh", "vệ tinh (?:nhân tạo|viễn thông|quan sát)", "mặt trăng", "siêu trăng", "phi hành gia", "thiên văn", "kính viễn vọng",
                                  "tiểu hành tinh", "(?:nhật|nguyệt) thực", "hố đen", "thiên hà", "ngân hà", "hệ mặt trời", "chòm sao"]),
    "Y sinh học": ("kh", ["gene?(?! ?(?:z|x|y|alpha|trí tuệ|\\d))", "adn", "dna", "tế bào", "vaccine", "vắc[- ]?xin", "alzheimer", "liệu pháp", "thử nghiệm lâm sàng", "kháng sinh",
                          "vi khuẩn", "não bộ", "lão hóa", "y sinh", "công nghệ sinh học", "(?:điều trị|chẩn đoán|thuốc) (?:\\S+ ){0,3}ung thư", "ghép (?:tạng|tim|gan|thận|phổi)"]),
    "Khí hậu & thiên nhiên": ("kh", ["biến đổi khí hậu", "el ni[nñ]o", "la ni[nñ]a", "băng tan", "động đất", "núi lửa", "trái đất", "loài (?:\\S+ ){0,3}mới", "tuyệt chủng",
                                     "đa dạng sinh học", "động vật hoang dã", "sinh vật (?:biển|lạ|kỳ|cổ|tiền sử|phù du)", "bảo tồn (?:thiên nhiên|động vật|loài|biển)", "san hô"]),
    "Khảo cổ & cổ sinh": ("kh", ["khảo cổ", "khai quật(?! (?:tử thi|thi thể))", "xác ướp", "lăng mộ", "mộ cổ", "pharao[nh]?", "di chỉ", "(?<!nhiên liệu )hóa thạch", "khủng long",
                                 "(?:thời|người|vật|loài|thú) tiền sử"]),
    "Vật lý, vật liệu & năng lượng mới": ("kh", ["lượng tử", "(?:nhà|nguyên lý|định luật) vật lý", "vật lý (?:thiên văn|học)", "(?<!cơ quan )năng lượng nguyên tử(?! quốc tế)", "nhiệt hạch",
                                                 "phóng xạ", "siêu dẫn", "vật liệu (?:mới|bán dẫn|nano|siêu)", "(?:công nghệ|hạt|robot) nano", "hydro(?:gen)?",
                                                 "pin (?:natri|thể rắn|mặt trời|xe điện|lithium)"]),
    "Nghiên cứu & sáng chế": ("kh", ["sáng chế", "(?:nhà|giới) khoa học", "nhà toán học", "nghiên cứu (?:mới|khoa học)", "(?:công trình|kết quả) nghiên cứu", "vinfuture",
                                     "nobel(?! (?:hòa bình|văn học|kinh tế))", "phòng thí nghiệm", "viện hàn lâm(?! khoa học xã hội)", "khoa học (?:cơ bản|giải thích)",
                                     "(?:sự kiện|dấu ấn|phát hiện|đột phá) khoa học"]),
    "Nông nghiệp công nghệ cao": ("kh", ["giống (?:lúa|cây trồng|mới)", "chế phẩm sinh học", "nông nghiệp (?:thông minh|số|chính xác)", "cấy mô", "kháng (?:bệnh|mặn|hạn)",
                                         "(?:trồng|nuôi|nông nghiệp) (?:\\S+ ){0,3}công nghệ cao", "nhà màng", "thủy canh"]),
}
# Ngách nghề: chỉ gắn cho bài đã nói về việc làm, để điểm trên mạng 3D đúng nghĩa là "việc trong ngành này"
NGANH = {
    "Việc CNTT, AI & bán dẫn": ["công nghệ thông tin", "ngành it", "dân it", "nhân sự it", "lập trình(?: viên)?", "phần mềm", "bán dẫn", "trí tuệ nhân tạo",
                                "an ninh mạng", "khoa học dữ liệu", "vi mạch", "kỹ sư công nghệ"],
    "Việc nhà máy & dệt may": ["nhà máy", "công nhân", "khu công nghiệp", "khu chế xuất", "dệt may", "da giày", "may mặc", "linh kiện", "xưởng"],
    "Việc xây dựng & cơ khí": ["(?:ngành|lĩnh vực|công nhân|kỹ sư|nhân lực|công ty) xây dựng", "công trường", "thợ (?:hàn|điện|xây|hồ|mộc|sơn|sửa)", "cơ khí"],
    "Việc vận tải & giao hàng": ["logistics", "kho bãi", "giao hàng", "shipper", "tài xế", "lái xe", "xe ôm", "vận tải", "cảng biển", "hàng hải", "hàng không",
                                 "phi công", "tiếp viên", "thuyền viên"],
    "Việc du lịch & ăn uống": ["du lịch", "khách sạn", "nhà hàng", "đầu bếp", "pha chế", "quán (?:cà phê|cà-phê|ăn|nước)", "hướng dẫn viên", "homestay"],
    "Việc nông nghiệp & thủy sản": ["nông nghiệp", "nông dân", "nông sản", "thủy sản", "chăn nuôi", "trồng trọt", "trang trại", "nuôi (?:tôm|cá|ốc|dê|bò|lợn|heo|gà|ong)",
                                    "hợp tác xã", "vườn"],
    "Việc y tế & chăm sóc": ["điều dưỡng", "y tá", "bác sĩ", "hộ lý", "dược sĩ", "nhân viên y tế", "chăm sóc người (?:già|cao tuổi|bệnh)", "giúp việc"],
    "Việc giáo dục & ngoại ngữ": ["giáo viên", "giảng viên", "gia sư", "nhà giáo", "phiên dịch", "biên dịch", "tiếng (?:nhật|hàn|trung|đức|anh)"],
    "Việc bán hàng & nội dung số": ["bán hàng", "livestream", "tiktok", "tiktoker", "youtuber", "shopee", "thương mại điện tử", "bán lẻ", "marketing",
                                    "sáng tạo nội dung", "thiết kế đồ họa"],
    "Việc tài chính & kế toán": ["kế toán", "kiểm toán viên", "(?:nhân viên|nhân sự|ngành) ngân hàng", "ngành tài chính", "giao dịch viên", "tư vấn bảo hiểm",
                                 "môi giới (?:bất động sản|chứng khoán)"],
    "Việc năng lượng & môi trường": ["năng lượng tái tạo", "điện gió", "điện mặt trời", "điện hạt nhân", "việc làm xanh", "kinh tế xanh", "chuyển đổi xanh",
                                     "tín chỉ carbon", "tái chế"],
    "Việc nhà nước & công chức": ["công chức", "viên chức", "biên chế", "cán bộ (?:xã|phường|cơ sở)"],
}


def any_re(kws):
    return re.compile(rf"(?<!\w)(?:{'|'.join(kws)})(?!\w)")


TOPIC_RE = {n: any_re(kws) for n, (_, kws) in TOPICS.items()}
NGANH_RE = {n: any_re(kws) for n, kws in NGANH.items()}
VIEC = {n for n, (sec, _) in TOPICS.items() if sec == "vl"}
KHOA = {n for n, (sec, _) in TOPICS.items() if sec == "kh"}

# Tên cơ quan viết hoa từng phần ("Bộ Tài chính") nên không tự tách đúng được: khai báo sẵn
PHRASE_LIST = [
    "Quốc hội", "Quốc hội Mỹ", "Chính phủ", "Bộ Chính trị", "Ban Bí thư", "Ban Chấp hành Trung ương",
    "Ủy ban Thường vụ Quốc hội", "Ủy ban Kiểm tra Trung ương", "Mặt trận Tổ quốc", "Ngân hàng Nhà nước",
    "Kiểm toán Nhà nước", "Thanh tra Chính phủ", "Bộ Tài chính", "Bộ Công Thương", "Bộ Ngoại giao", "Bộ Công an",
    "Bộ Quốc phòng", "Bộ Xây dựng", "Bộ Tư pháp", "Bộ Nội vụ", "Bộ Y tế", "Bộ Khoa học và Công nghệ",
    "Bộ Nông nghiệp và Môi trường", "Bộ Giáo dục và Đào tạo", "Tòa án nhân dân tối cao", "Viện Kiểm sát nhân dân tối cao",
    "Liên Hợp Quốc", "Liên hợp quốc", "Liên Hiệp Quốc", "Nhà Trắng", "Điện Kremlin", "Hội đồng Bảo an", "Đại hội XIV",
    "Đại hội Đảng", "Cục Dự trữ Liên bang", "Liên minh châu Âu", "Ngân hàng Trung ương châu Âu"]
PHRASES = re.compile(r"(?<!\w)(%s)(?!\w)" % "|".join(sorted(map(re.escape, PHRASE_LIST), key=len, reverse=True)))
ALIAS = {"Hoa Kỳ": "Mỹ", "Washington": "Mỹ", "Bắc Kinh": "Trung Quốc", "Moscow": "Nga", "Kiev": "Ukraine", "Kyiv": "Ukraine",
         "TP.HCM": "TP HCM", "TPHCM": "TP HCM", "TP Hồ Chí Minh": "TP HCM", "Thành phố Hồ Chí Minh": "TP HCM",
         "Donald Trump": "Trump", "Vladimir Putin": "Putin", "Elon Musk": "Musk", "Volodymyr Zelensky": "Zelensky",
         "Benjamin Netanyahu": "Netanyahu", "Kim Jong-un": "Kim Jong Un", "Liên hợp quốc": "Liên Hợp Quốc",
         "Liên Hiệp Quốc": "Liên Hợp Quốc", "LHQ": "Liên Hợp Quốc", "Liên minh châu Âu": "EU", "Cục Dự trữ Liên bang": "Fed",
         "FED": "Fed", "Âu": "châu Âu", "Châu Âu": "châu Âu", "Á": "châu Á", "Nhật": "Nhật Bản", "Tết Nguyên": "Tết",
         "Ảrập Xêút": "Ả Rập Xê Út", "Ngân hàng Trung ương châu Âu": "ECB", "MTTQ": "Mặt trận Tổ quốc", "HCM": "TP HCM"}
PHRASE_NAMES = {ALIAS.get(p, p) for p in PHRASE_LIST}  # tên cơ quan đã đúng, không tách thêm
DROP = {"Việt Nam", "VN", "Việt", "UBND", "HĐND", "THPT", "CSGT", "BHXH", "BHYT", "TP", "GS", "PGS", "TS", "ThS", "CLB",
        "HLV", "ĐH", "CEO", "PV", "TTXVN", "VnExpress", "Tuổi Trẻ", "Thanh Niên", "Dân trí", "Dân Trí", "CafeF",
        "VietNamNet", "Vietnamnet", "Ảnh", "Video", "Clip", "Infographic", "Đồ họa", "USD", "VND", "Top",
        "Bắc", "Nam", "Tây", "Đông", "Giáng", "DN"}
STOP = set("""và của là có các cho được với trong những một này đã đến từ không người khi về theo tại để như sẽ
đang còn nhiều sau bị ra vào lên trên năm ngày tháng hơn cũng thì lại nên mà nhưng do vì nếu đó đây hay rằng
tới gần qua chỉ rất cùng mới việc""".split())
TOKEN = re.compile(r"\w[\w.\-]*\w|\w|[^\w\s]")
STARTERS = set(".?!:;\"“”‘’'…(–—-|[")  # sau các dấu này là đầu câu/đầu ý


def clean(s):
    s = html.unescape(re.sub(r"<[^>]+>", " ", html.unescape(s or "")))  # vài báo mã hóa HTML hai lần
    return re.sub(r"\s+", " ", s).strip()


def fetch(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (rss-reader)"})
    with urllib.request.urlopen(req, timeout=20) as r:
        b = r.read()
    return gzip.decompress(b) if b[:2] == b"\x1f\x8b" else b  # vài báo luôn gửi gzip dù không được yêu cầu


def parse_feed(url, sec):
    root = ET.fromstring(fetch(url).strip())
    out = []
    for it in root.iter("item"):
        title, link = clean(it.findtext("title")), (it.findtext("link") or "").strip()
        if not title or not re.match(r"https?://", link):  # chỉ nhận link web thật
            continue
        try:
            d = parse_date(it.findtext("pubDate") or "")
        except ValueError:
            continue  # bỏ bài không rõ ngày, tránh dồn tin cũ vào hôm nay
        out.append({"t": title, "u": link, "s": url.split("/")[2].removeprefix("www."), "c": sec,
                    "d": d.strftime(FMT), "m": clean(it.findtext("description"))[:300]})
    return out


def parse_date(s):
    s = re.sub(r"([+-]\d\d)$", r"\g<1>00", s.strip())  # "+07" của CafeBiz: thư viện hiểu thành 7 phút
    try:
        d = parsedate_to_datetime(s)
    except (TypeError, ValueError):
        d = datetime.strptime(s, "%m/%d/%Y %I:%M:%S %p")  # kiểu Tuổi Trẻ: 12/17/2026 11:04:00 PM
    return (d if d.tzinfo else d.replace(tzinfo=VN)).astimezone(VN)


def safe_fetch(job):
    try:
        return parse_feed(job[1], job[0])
    except Exception as e:  # một nguồn hỏng không làm hỏng cả lần chạy
        return f"{type(e).__name__}: {e}"


def words(text):
    out, start = [], True
    for t in TOKEN.findall(text):
        out.append((t, start))
        start = t in STARTERS
    return out


def lang_stats(texts):
    """Đếm chữ viết thường / viết hoa giữa câu và cặp chữ thường, để đoán đâu là tên riêng."""
    low, cap, bi = Counter(), Counter(), Counter()
    for text in texts:
        prev = None
        for t, start in words(text):
            if t[0].isalpha() and t[0].islower():
                low[t] += 1
                if prev:
                    bi[prev, t] += 1
                prev = t
                continue
            if t[0].isupper() and not start:
                cap[t] += 1
            prev = None
    return low, cap, bi


def make_entity(run, run_start, nxt, low, cap, bi):
    if run_start and low[run[0].lower()] >= cap[run[0]]:
        run = run[1:]  # chữ hoa đầu câu theo quy tắc ("Ông", "Giá"), không phải tên riêng
    if not run or (nxt[:1].islower() and bi[run[-1].lower(), nxt] >= 2):
        return None  # "Bộ Tài" + "chính": mảnh của tên cơ quan
    while run and run[0] in DROP:  # "CEO Nvidia" -> "Nvidia"
        run = run[1:]
    while len(run) > 1 and " ".join(run[-2:]) in DROP:  # "IPO Việt Nam" -> "IPO"
        run = run[:-2]
    while run and run[-1] in DROP:
        run = run[:-1]
    if not run:
        return None
    raw = " ".join(run)
    if len(run) == 1 and not ((raw.isupper() and len(raw) > 1) or (cap[raw] >= 3 and cap[raw] >= 5 * low[raw.lower()])):
        return None  # từ đơn: chỉ nhận chữ viết tắt hoặc từ gần như luôn viết hoa (Mỹ, Trump)
    name = ALIAS.get(raw, raw)
    if name in DROP or re.fullmatch(r"[IVXLC]+|\d.*", name):
        return None
    return name


def entities(text, low, cap, bi):
    found = [ALIAS.get(m, m) for m in PHRASES.findall(text)]
    run, run_start = [], False
    for t, start in words(PHRASES.sub(" , ", text)) + [(".", True)]:
        if t[0].isupper():
            if not run:
                run_start = start
            run.append(t)
            continue
        if run:
            e = make_entity(run, run_start, t, low, cap, bi)
            if e:
                found.append(e)
            run = []
    return list(dict.fromkeys(found))


def split_ent(name, counts):
    """ "Mỹ Donald Trump" -> ["Mỹ", "Trump"]: tách khi phần đầu là tên hay đứng riêng."""
    if name in PHRASE_NAMES:
        return [name]
    parts = name.split(" ")
    for i in range(1, len(parts)):
        left, right = " ".join(parts[:i]), " ".join(parts[i:])
        left, right = ALIAS.get(left, left), ALIAS.get(right, right)
        if name in (left, right) or counts[left] < 3:
            continue
        if counts[right] >= 2 or (counts[left] >= 20 and len(parts) - i >= 2):
            return [left] + split_ent(right, counts)
    return [name]


def topic_hits(text, sec=""):
    t = re.sub(r"\bAI\b", "trí tuệ nhân tạo", text).lower()  # đổi trước khi viết thường, kẻo lẫn với "ai" (người nào)
    if re.search("spacex|starship|nasa", t):
        t = t.replace("tên lửa", "tên lửa đẩy")  # phóng tàu vũ trụ, không phải tin chiến sự
    hits =[n for n, rx in TOPIC_RE.items() if rx.search(t)]
    if LUA_DAO in hits and TOT in hits:
        hits.remove(TOT)  # tin cảnh báo lừa tuyển dụng không phải là cơ hội
    if sec == "vl" or VIEC.intersection(hits):
        hits += [n for n, rx in NGANH_RE.items() if rx.search(t)]
    return hits


def bigrams(text):
    """Tiếng Việt viết theo âm tiết, nên cặp 2 âm tiết ~ 1 từ ghép."""
    w = re.findall(r"[^\W\d_]+", text.lower())
    return [f"{a} {b}" for a, b in zip(w, w[1:]) if a not in STOP and b not in STOP]


def overlap(a, b):
    return len(a & b) / max(1, min(len(a), len(b)))


SAME_OWNER = {"cafebiz.vn": "cafef.vn", "soha.vn": "cafef.vn", "genk.vn": "cafef.vn"}  # hay đăng lại bài của nhau: chỉ tính là một báo
# Khen thưởng, lễ nghi, quảng bá: được gửi cho nhiều báo cùng đăng nên trông như tin nóng. Trang web dùng chung mẫu này, nên chỉ viết cú pháp mà JavaScript cũng hiểu
KHEN = re.compile(r"vinh danh|cờ thi đua|bằng khen|nhận giải|đạt giải|giành giải|giải thưởng|vào top \d|top \d+ (?:doanh nghiệp|công ty|thương hiệu|nơi làm việc)"
                  r"|nơi làm việc tốt nhất|vị thế dẫn đầu|khẳng định vị thế|đồng hành cùng|gặp mặt|tiếp (?:các )?đại biểu|tặng quà|dâng hương", re.I)


def hot_stories(arts, now, hours=36):
    """Gom bài cùng sự kiện của nhiều báo; càng nhiều báo đưa càng nóng."""
    since = (now - timedelta(hours=hours)).strftime(FMT)
    recent = [(a, set(bigrams(a["t"])) | set(a["e"])) for a in arts if a["d"] >= since]
    df = Counter(f for _, sig in recent for f in sig)
    common = {f for f, c in df.items() if c > max(5, len(recent) // 50)}  # "bí thư", "giá vàng", "Mỹ"... gom nhầm tin khác nhau
    groups = []
    for a, sig in recent:
        sig -= common
        best = max(groups, key=lambda g: overlap(sig, g["sig"]), default=None)
        if best and overlap(sig, best["sig"]) >= 0.4 and len(sig & best["sig"]) >= 2:
            best["bai"].append(a)
        elif sig:
            groups.append({"sig": sig, "bai": [a]})
    out = []
    for g in groups:
        src = sorted({SAME_OWNER.get(a["s"], a["s"]) for a in g["bai"]})
        if len(src) < 2:
            continue
        sec = Counter(a["c"] for a in g["bai"]).most_common(1)[0][0]
        khen = sec not in ("tg", "kh") and KHEN.search(g["bai"][0]["t"])  # giải Nobel, VinFuture là tin khoa học thật
        out.append({"tieu_de": g["bai"][0]["t"], "diem": 3 * len(src) + len(g["bai"]) + WEIGHT[sec] - (8 if khen else 0), "c": sec,
                    "nguon": src, "e": [e for e, _ in Counter(e for a in g["bai"] for e in a["e"]).most_common(6)],
                    "k": sorted({k for a in g["bai"] for k in a["k"]}),
                    "bai": [{x: a[x] for x in ("t", "u", "s", "d", "c", "m")} for a in g["bai"]]})
    return sorted(out, key=lambda x: -x["diem"])[:12]


def rising(arts, now):
    """Tên/chủ đề được nhắc trong 48 giờ qua nhiều hơn hẳn mức thường ngày của 28 ngày trước."""
    t2, t30 = ((now - timedelta(days=d)).strftime(FMT) for d in (2, 30))
    recent, base = Counter(), Counter()
    for a in arts:
        if a["d"] >= t30:
            (recent if a["d"] >= t2 else base).update(set(a["e"]) | set(a["k"]))
    out = [(n, r, base[n] / 14) for n, r in recent.items() if r >= 4 and r >= 2 * (base[n] / 14 + 1)]
    out.sort(key=lambda x: -x[1] / (x[2] + 1))
    return [{"ten": n, "gan_day": r, "nen": round(b, 1)} for n, r, b in out[:15]]


def related(story, arts, df, k=12):
    """Bài cũ chung tên riêng hiếm với tin nóng: tên càng hiếm, liên kết càng mạnh."""
    own, first = {b["u"] for b in story["bai"]}, min(b["d"] for b in story["bai"])
    ents, n = set(story["e"]), len(arts)
    scored = [(sum(math.log(n / df[e]) for e in ents.intersection(a["e"])), a)
              for a in arts if a["u"] not in own and a["d"] < first]
    top = sorted((x for x in scored if x[0] > 4), key=lambda x: -x[0])[:k]
    return sorted((a for _, a in top), key=lambda a: a["d"])


def slugify(s):
    s = unicodedata.normalize("NFD", s.replace("đ", "d").replace("Đ", "D"))
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    return re.sub(r"[^a-zA-Z0-9]+", "-", s).strip("-").lower()[:60]


NOTE_SYSTEM = ("Bạn là biên tập viên phân tích của một bảng theo dõi tin tức Việt Nam. Chỉ dựa vào các bài báo được "
               "cung cấp, không thêm sự kiện hay số liệu ngoài danh sách. Trích nguồn bằng số trong ngoặc vuông như [2]. "
               "Viết tiếng Việt, gọn, trung lập, dạng Markdown.")


def write_notes(stories, arts, now):
    if not os.environ.get("ANTHROPIC_API_KEY"):
        print("Bỏ qua ghi chú AI: chưa đặt ANTHROPIC_API_KEY")
        return
    import anthropic  # chỉ cần khi có khóa

    client = anthropic.Anthropic()
    idx_path = NOTES / "index.json"
    idx = json.loads(idx_path.read_text("utf-8")) if idx_path.exists() else []
    noted = {u for n in idx for u in n["lien_ket"]}
    df = Counter(e for a in arts for e in set(a["e"]))
    made = 0
    for st in stories:
        if made == MAX_NOTES:
            break
        if any(b["u"] in noted for b in st["bai"]):
            continue  # tin này đã có ghi chú
        rel = related(st, arts, df)
        listing = st["bai"] + rel
        ctx = "\n".join(f"[{i}] ({b['d']}, {b['s']}) {b['t']} — {b.get('m', '')}" for i, b in enumerate(listing, 1))
        prompt = (f"Tin nóng: {st['tieu_de']}\nMảng: {SECTIONS[st['c']]}. {len(st['nguon'])} báo cùng đưa tin trong 36 giờ qua.\n\n"
                  f"Danh sách bài (1–{len(st['bai'])} là bài về tin này; phần sau là bài cũ liên quan qua: "
                  f"{', '.join(st['e']) or 'không có'}):\n{ctx}\n\n"
                  "Viết ghi chú theo đúng khung sau, tổng cộng dưới 300 chữ:\n"
                  "## Tóm tắt\n2–3 câu.\n## Liên kết với diễn biến trước\nNối tin này với các bài cũ ở trên; "
                  "nếu không có bài cũ nào thật sự liên quan thì nói rõ.\n## Tác động\nChính trị – chính sách, kinh tế, "
                  "doanh nghiệp, việc làm và thu nhập: mỗi mặt một ý nếu có cơ sở.\n## Mức ảnh hưởng: x/5\nMột câu giải thích.\n"
                  "## Theo dõi tiếp\n2–3 gạch đầu dòng.")
        try:
            resp = client.beta.messages.create(
                model=MODEL, max_tokens=16000, system=NOTE_SYSTEM,
                messages=[{"role": "user", "content": prompt}],
                output_config={"effort": "medium"},
                betas=["server-side-fallback-2026-07-01"], fallbacks="default")  # bị từ chối thì API tự chạy lại bằng model dự phòng
        except (anthropic.AuthenticationError, anthropic.PermissionDeniedError) as e:
            print(f"Khóa API không dùng được: {e}")
            break
        except anthropic.RateLimitError:
            print("Bị giới hạn tốc độ, để lần chạy sau")
            break
        except anthropic.APIStatusError as e:
            print(f"Lỗi API {e.status_code} với tin: {st['tieu_de']}")
            continue
        except anthropic.APIConnectionError:
            print("Không kết nối được API")
            break
        if resp.stop_reason == "refusal":
            print(f"AI từ chối viết ghi chú: {st['tieu_de']}")
            continue
        text = "".join(b.text for b in resp.content if b.type == "text").strip()
        path = NOTES / now.strftime("%Y-%m") / f"{now:%Y-%m-%d-%H%M}-{slugify(st['tieu_de'])}.md"
        path.parent.mkdir(parents=True, exist_ok=True)
        refs = "\n".join(f"[{i}] {b['t']} — {b['s']}, {b['d']} — {b['u']}" for i, b in enumerate(listing, 1))
        path.write_text(f"# {st['tieu_de']}\n*{now:%d/%m/%Y %H:%M} · độ nóng {st['diem']} · {len(st['nguon'])} báo: "
                        f"{', '.join(st['nguon'])}*\n\n{text}\n\n---\n**Nguồn**\n\n{refs}\n", "utf-8")
        idx.insert(0, {"ngay": now.strftime(FMT), "tieu_de": st["tieu_de"], "file": path.as_posix(), "diem": st["diem"],
                       "c": st["c"], "nut": st["e"], "lien_ket": [b["u"] for b in st["bai"]]})
        made += 1
    if made:
        write_json(idx_path, idx)
    print(f"Đã viết {made} ghi chú AI")


JOBS_API = "https://himalayas.app/jobs/api/search?country=VN&sort=recent"
JOBS_QUERIES = [f"&languages=vi&page={p}" for p in (1, 2, 3)]  # việc cần tiếng Việt
JOBS_QUERIES += [f"&ai_training=hide&exclude_worldwide=true&page={p}" for p in (1, 2, 3)]  # việc ghi rõ nhận người ở Việt Nam
JOBS_QUERIES += [f"&ai_training=hide&seniority=Entry-level&page={p}" for p in (1, 2)]  # việc cho người mới
# Bỏ việc nội dung người lớn, cờ bạc, môi giới forex/CFD và kiểu "tự mở đại lý, ăn chia" không có lương
JOBS_BAD = re.compile(r"18\+|adult|onlyfans|fan chat|casino|betting|gambl|igaming|forex|\bcfds?\b|\bfx\b|commission[- ]only|profit[- ]?sh|your own", re.I)
PER = {"annual": "năm", "monthly": "tháng", "fortnightly": "2 tuần", "weekly": "tuần", "hourly": "giờ"}


def salary(x):
    lo, hi = x["minSalary"], x["maxSalary"]
    if not (lo or hi):
        return ""
    amount = "–".join(f"{v:,.0f}".replace(",", ".") for v in dict.fromkeys((lo, hi)) if v)
    return f"{amount} {x['currency'] or ''}/{PER.get(x['salaryPeriod'], x['salaryPeriod'])}".replace(" /", "/")


def remote_jobs(now, errors):
    """Việc làm từ xa nhận người ở Việt Nam. Điều khoản của Himalayas: ghi nguồn, dẫn link về, bỏ tin hết hạn."""
    out = {}
    for q in JOBS_QUERIES:
        try:
            for x in json.loads(fetch(JOBS_API + q))["jobs"]:
                if (JOBS_BAD.search(f"{x['title']} {x['excerpt']}") or x["expiryDate"] < now.timestamp()
                        or x["employmentType"] in ("Intern", "Volunteer") and not salary(x)  # không ghi lương thì không giúp trang trải
                        or not x["guid"].startswith("https://himalayas.app/")):
                    continue
                d, het = (datetime.fromtimestamp(x[k], VN).strftime("%Y-%m-%d") for k in ("pubDate", "expiryDate"))
                out[x["guid"]] = {"t": clean(x["title"]), "cty": clean(x["companyName"]), "u": x["guid"], "loai": x["employmentType"],
                                  "cap": x["seniority"], "nhom": (x["parentCategories"] or ["Khác"])[0], "luong": salary(x),
                                  "tv": "languages=vi" in q or out.get(x["guid"], {}).get("tv", False), "d": d, "het": het}
        except Exception as e:  # nguồn phụ hỏng thì giữ những gì đã lấy được
            errors.append(f"{JOBS_API}{q}: {type(e).__name__}: {e}")
    return sorted(out.values(), key=lambda x: x["d"], reverse=True)


def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=1), "utf-8")


def save_month(month, arts):
    rows = ",\n".join(json.dumps(a, ensure_ascii=False, separators=(",", ":")) for a in arts)  # mỗi dòng một bài: git lưu gọn
    p = DATA / "thang" / f"{month}.json"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(f"[\n{rows}\n]\n", "utf-8")


def main():
    now = datetime.now(VN)
    archive = {}
    for p in sorted((DATA / "thang").glob("*.json")):
        archive.update((a["u"], a) for a in json.loads(p.read_text("utf-8")))
    rules = zlib.crc32(repr((TOPICS, NGANH)).encode())
    idx_path = DATA / "index.json"
    retag = archive and (not idx_path.exists() or json.loads(idx_path.read_text("utf-8")).get("luat") != rules)
    if retag:  # bộ từ khóa đã đổi: gắn lại chủ đề cho cả kho để tin cũ cũng theo cách phân loại mới
        for a in archive.values():
            a["k"] = topic_hits(f"{a['t']}. {a['m']}", a["c"])
    jobs = [(sec, url) for sec, urls in FEEDS.items() for url in urls] + [("", url) for url in WIDE + KHOA_LAN]
    fresh, errors = {}, []
    oldest = (now - timedelta(days=MAX_AGE)).strftime(FMT)
    with ThreadPoolExecutor(12) as ex:
        for (sec, url), res in zip(jobs, ex.map(safe_fetch, jobs)):
            if isinstance(res, str):
                errors.append(f"{url}: {res}")
                continue
            for a in res:
                if a["u"] in archive or a["u"] in fresh or a["d"] < oldest:
                    continue
                a["k"] = topic_hits(f"{a['t']}. {a['m']}", sec)
                if not sec:  # nguồn rộng: không nói về việc làm, hội nhập hay khoa học thì bỏ
                    a["c"] = ("vl" if VIEC.intersection(a["k"]) else "kd" if HOI_NHAP in a["k"]
                              else "kh" if url in KHOA_LAN and KHOA.intersection(a["k"]) else "")
                if a["c"]:
                    fresh[a["u"]] = a
    if not archive and not fresh:
        sys.exit("Không lấy được bài nào:\n" + "\n".join(errors))

    older = list(archive.values())[-5000:]
    stats = lang_stats(f"{a['t']}. {a['m']}" for a in older + list(fresh.values()))
    raw = {u: entities(f"{a['t']}. {a['m']}", *stats) for u, a in fresh.items()}
    counts = Counter(e for a in older for e in a["e"]) + Counter(e for es in raw.values() for e in es)
    for u, a in fresh.items():
        a["n"] = now.strftime(FMT)  # giờ thu thập: dashboard dùng để biết bài nào mới với người đọc
        a["e"] = list(dict.fromkeys(p for e in raw[u] for p in split_ent(e, counts) if p not in DROP))
    archive.update(fresh)
    arts = sorted(archive.values(), key=lambda a: a["d"])
    months = {}
    for a in arts:
        months.setdefault(a["d"][:7], []).append(a)
    for m in months if retag else {a["d"][:7] for a in fresh.values()}:
        save_month(m, months[m])

    viec = remote_jobs(now, errors)
    if viec:  # lấy hỏng cả thì giữ danh sách lần trước
        write_json(DATA / "viec.json", viec)
    stories = hot_stories(arts, now)
    write_json(idx_path, {"capnhat": now.strftime(FMT), "moi": len(fresh),
                          "thang": {m: len(v) for m, v in sorted(months.items())}, "loi": errors, "luat": rules,
                          "khen": KHEN.pattern, "cung_chu": SAME_OWNER,  # dashboard dùng để chọn tin cho mục Đọc nhanh
                          "viec": {"tot": TOT, "xau": XAU, "lua_dao": LUA_DAO, "nganh": list(NGANH),
                                   "chu_de": [n for n in TOPICS if n in VIEC or n == HOI_NHAP]}})  # dashboard lọc "tin công việc" theo danh sách này
    write_json(DATA / "nong.json", {"capnhat": now.strftime(FMT), "tin": stories, "tang": rising(arts, now)})
    write_notes(stories, arts, now)
    print(f"{len(fresh)} bài mới, tổng {len(arts)} bài, {len(stories)} tin nóng, {len(viec)} việc từ xa, {len(errors)} nguồn lỗi")
    for e in errors:
        print("  lỗi:", e)


if __name__ == "__main__":
    _st = lang_stats(["Ông Trump gặp Putin tại Hà Nội.", "Hôm nay Trump nói với Putin về Ukraine.",
                      "Sau đó Trump và Putin gọi điện.", "Thị trường tài chính sôi động, tài chính công ổn định."])
    assert entities("Ông Trump gặp Putin tại Hà Nội.", *_st) == ["Trump", "Putin", "Hà Nội"]
    assert entities("Theo Bộ Tài chính, giá vàng tăng.", *_st) == ["Bộ Tài chính"]
    assert split_ent("Mỹ Donald Trump", Counter({"Mỹ": 50, "Trump": 9})) == ["Mỹ", "Trump"]
    assert split_ent("Quốc hội Mỹ", Counter({"Quốc hội": 50, "Mỹ": 50})) == ["Quốc hội Mỹ"]
    assert split_ent("Mỹ Tho", Counter({"Mỹ": 50})) == ["Mỹ Tho"]
    assert parse_date("12/17/2026 11:04:00 PM").strftime(FMT) == "2026-12-17 23:04"
    assert parse_date("Tue, 22 Dec 2026 23:33:35 +07").strftime(FMT) == "2026-12-22 23:33"
    assert topic_hits("Giá vàng miếng tăng mạnh") == ["Tỷ giá & vàng"]
    assert topic_hits("Nhà máy tuyển thêm 500 công nhân") == [TOT, "Việc nhà máy & dệt may"]
    assert topic_hits("Nhà máy mới khánh thành") == []  # không nói chuyện việc làm thì không gắn ngách nghề
    assert XAU not in topic_hits("Thủ tục nhận bảo hiểm thất nghiệp") and XAU in topic_hits("Tỷ lệ thất nghiệp tăng")
    assert topic_hits("Cảnh báo lừa đảo tuyển dụng cộng tác viên") == [LUA_DAO]
    assert "Việc CNTT, AI & bán dẫn" in topic_hits("Kỹ sư AI mất việc") and topic_hits("Đội tuyển Việt Nam có 23 người") == []
    assert topic_hits("Thủ tướng sang Nhật Bản làm việc với các tập đoàn") == [] != topic_hits("Sang Đức làm việc không mất phí")
    assert KHOA.isdisjoint(topic_hits("Gen Z hỏi vì sao kim ngạch giảm, Iran làm giàu hạt nhân")) and "Y sinh học" in topic_hits("Tìm ra gen kháng bệnh trên lúa")
    assert topic_hits("SpaceX thu hồi hai tầng tên lửa Starship") == ["Vũ trụ & thiên văn"] and topic_hits("Iran phóng tên lửa") == ["Xung đột & an ninh"]
    assert salary({"minSalary": 1200, "maxSalary": 5000, "currency": "USD", "salaryPeriod": "monthly"}) == "1.200–5.000 USD/tháng"
    assert clean("Nghi&amp;ecirc;n cứu <b>mới</b>") == "Nghiên cứu mới"
    _bai = [{"t": t, "u": t + s, "s": s, "d": "2026-12-22 10:00", "c": "kd", "m": "", "k": [], "e": []}
            for t in ("Tập đoàn ABC đón nhận Cờ thi đua của Chính phủ", "Giá điện bán lẻ sắp giảm hai phần trăm") for s in ("a.vn", "b.vn")]
    assert [x["tieu_de"][:3] for x in hot_stories(_bai, datetime(2026, 12, 22, 12))] == ["Giá", "Tập"]  # tin khen thưởng xếp dưới tin thật
    main()
