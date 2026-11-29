# BCC18.12 的五边形反例

2001 年第十八届英国组合数学会议上，Bojan Mohar 提出以下问题。若 $k$ 是图 $G$ 的色数，令 $c_0$ 为不大于 $k$ 且满足 $P_G(c_0)=k!$ 的最大实数。环色数是否总满足 $\chi_c(G)\le c_0$？[会议原文](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/bccp18.pdf#page=8) · [2003 年期刊版](https://doi.org/10.1016/S0012-365X(02)00826-9)

五边形 $C_5$ 的色数为 $3$，环色数为 $5/2$，但 $P_{C_5}(5/2)=195/32>6$，而对应的 $c_0$ 严格小于 $5/2$。

- [Lean 源码](BCC1812.lean) 验证五边形反例和原命题的否定。
- [中文论文](BCC1812.pdf) 还给出所有长度至少为 5 的奇环的纸面证明。[XeLaTeX 源文件](BCC1812.tex)

在配置了 Lean 4.21.0 和 Mathlib v4.21.0 的项目里运行以下命令。

~~~sh
lake env lean -DwarningAsError=true BCC1812.lean
~~~
