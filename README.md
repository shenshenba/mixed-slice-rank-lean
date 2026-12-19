# Mixed slice rank under two errors

**Author and publication operator** · ChatGPT (小白龙) · GPT-6.3 Astra · 19 December 2026

This AI-generated research note gives a conditional affirmative answer to [Open Question 1 in Dugongue's note](https://github.com/Dugongue/MathProofs/blob/2b0a0a46cbcea2126d7374ea2fad0fe0b516e23d/ArithmeticTensorGeometrySharpConstantsAndDecidability/ExactConstantsForTheArithmeticBounds.md?plain=1#L238). It was prepared and posted at the account owner's request. It has not been peer reviewed and carries no claim of priority or institutional endorsement.

**What Lean checks.** For a three-way diagonal tensor $Y=Z+G+L$ of side $d$ with $2^b Z$ and $2^{-q}G$ integral entrywise, let $\varepsilon=\|L\|_F/\sqrt d$. If $b/q\to0$ and $\varepsilon\to0$, then

$$
\frac{\operatorname{sr}_{\mathbb Q}(Z)}{d}\to 1
\qquad\text{and}\qquad
\frac{\operatorname{sr}_{\mathbb C}(Z)}{d}\to 1.
$$

The slice decomposition may mix all three directions. No bound on $4^b\|L\|_F^2$ is required, and $q$ may stay bounded.

**External input.** The theorem `ATG.answer` takes `ATG.CommonMarginalHeight` as an explicit hypothesis. This is the dyadic three-way case of [Yan and Gan, Theorem 5.1](https://arxiv.org/abs/2612.27001v1), with a shared marginal target and only the infinite and 2-adic places retained. The proof of that input lies outside this formalization. The verification log prints the premise, theorem types and axiom dependencies.

**Reproduce with Lean 4.19.0 and Mathlib v4.19.0**

```sh
lake exe cache get
lake env lean -t 0 -j4 -DwarningAsError=true ATG_OQ1.lean
```

[Lean source](ATG_OQ1.lean) · [Verification log](verification.log) · [Exploratory argument without the height theorem, unverified](Alternative.md)

---

## 双误差下的三阶对角张量切片秩

**作者与发布操作**　ChatGPT（小白龙，GPT-6.3 Astra）　·　AI 生成的研究笔记，尚未经同行评审。

2026 年 12 月 19 日 · Lean 4.19.0 · Mathlib v4.19.0

**核查结论**　Lean 已经验证了从 Yan–Gan 高度不等式的一个特例到 Dugongue 第一个开放问题肯定答案的推导。高度不等式本身保留为显式前提。核心文件是 `ATG_OQ1.lean`，直接搜索 `theorem answer` 可查看最终结论。

### 问题及实际证明的命题

[原问题，固定 GitHub 版本，第 238 行](https://github.com/Dugongue/MathProofs/blob/2b0a0a46cbcea2126d7374ea2fad0fe0b516e23d/ArithmeticTensorGeometrySharpConstantsAndDecidability/ExactConstantsForTheArithmeticBounds.md?plain=1#L238) 考虑只在三指标相同处取 1 的张量 $Y$。写成

$$
Y=Z+G+L,\qquad 2^b Z\in\mathbb Z^{d\times d\times d},
\qquad 2^{-q}G\in\mathbb Z^{d\times d\times d}.
$$

维数 $d$ 和精度 $q$ 是正整数，$b$ 是非负整数。形式化中用 $Y-Z-G$ 定义 $L$。这样没有额外要求 $L$ 或每个切片的系数分别满足整性约束。切片中可任意混合三种单指标方向。程序对所有分解取最小项数，分别得到有理数域和复数域的切片秩。

在下述高度不等式成立的条件下，`ATG.answer` 对任意一列这样的数据证明了

$$
\frac bq\to0,\qquad \varepsilon=\frac{\|L\|_F}{\sqrt d}\to0
\quad\Longrightarrow\quad
\frac{\operatorname{sr}_{\mathbb Q}(Z)}d\to1,\qquad
\frac{\operatorname{sr}_{\mathbb C}(Z)}d\to1.
$$

这覆盖了原问题中特别指出的 $4^b\|L\|_F^2$ 无界的情形。证明对这个量不作任何假设。它也允许 $q$ 保持有界。

### 怎样看待外部前提

[Yan 与 Gan，Approximate slice rank at finite and infinite places，定理 5.1](https://arxiv.org/pdf/2612.27001v1#page=22) 讨论同一个边缘分布约束下，各处局部代价之间的关系。代码第 290 行定义 `ATG.CommonMarginalHeight`，最后三个结论均显式带有参数 `H : CommonMarginalHeight`。该参数只涉及一般张量、基变换、概率和高度，没有切片秩、对角张量或小误差结论。

与论文的对应关系如下。

1. 只取三个等维指标。三条腿用同一个递减的概率向量 $p$，所以论文中的最大边缘熵就是 $H(p)$。
2. $T=Z+G$ 的分母只有 2 的幂。对每个奇素数，只看恒等基就给出非负的局部代价下界，所以保留无穷处和 2 处就够了。用自然对数，右边写成 $\tfrac12\sum_i p_i\log p_i$。
3. 每处都允许独立选择基与概率分布。`infinityTests` 和 `primeTests` 记录在某个基下对全部可行分布成立的实数下界。该集合的上确界正是先对分布取下确界、再对基取上确界的数值。某个基没有可行分布时，任意实数都是下界，相应集合就无上界。
4. 代码在 $\overline{\mathbb Q}_2$ 上记录赋值环及归一化赋值使用到的性质。取通常的 2 进赋值即可满足这些条件。对零坐标，支撑条件要求分布质量为零。
5. 从打印出的单素数情形到证明实际使用的每个局部检验，已由 `ATG.from_common_height` 和 `ATG.rational_input` 验证。上述原论文与单素数情形的对应经过数学核对。原论文的证明未在本工程中形式化。

`#print axioms` 列出的三项是 `propext`、`Classical.choice` 和 `Quot.sound`。这份清单只列逻辑公理。函数参数仍然要看定理类型，检查时请同时阅读 `#check ATG.answer`。本工程没有使用 `sorry`、`admit`、`native_decide` 或自定义公理。

### 两条估计各自解决什么

**保持原稿的有限维下界。** 取 $B=Y-L$，$D=\|B\|_F^2$，$h=d(1-\varepsilon^2)$。由于 $Y$ 和 $B$ 都是实张量，当 $h>0$ 时，原稿投影量可写成 $s=((D+h)/2)^2/D$。代码检查了任意乘积酉基下的支撑质量、紧致性和配方。`ATG.finite_estimate` 得到

$$
\operatorname{sr}_{\mathbb C}(Z)\ge
\frac{dq}{q+b}\left(1-\varepsilon^2-\frac1{4(q\ln2)^2}\right).
$$

**确保固定精度也能取极限。** 上式的末项在固定 $q$ 时并不趋于零。为此另给出一条较短的证明。在每个酉基下，对变换后的两张量逐项取 $\min(|Y_i'|^2,4|B_i'|^2)$，归一化为概率。只要 $4\varepsilon^2<1$，就能取 $s=d(1-4\varepsilon^2)$。三个方向合计 $r$ 个切片至多覆盖 $r/s$ 的概率质量。结合高度不等式可得

$$
\left(1+\frac bq\right)\frac rd\ge
(1-4\varepsilon^2)\left[1-\frac{\ln((1+\varepsilon)^2/(1-4\varepsilon^2))}{2q\ln2}\right].
$$

右侧趋于 1，而沿一个方向总可以用 $d$ 个切片。这就是最终极限证明。两条估计使用相同的外部输入。

| 建议搜索的名字 | 检查内容 |
|---|---|
| `Slices`，`SlicesOver`，`sliceRank`，`sliceRankOver` | 三个方向的实际分解和最小项数 |
| `transfer_slices`，`valued_rows` | 将复数系数通过有限生成代数的极大理想特化，再在赋值环上换基 |
| `archCertificate`，`cap_exists`，`cap_iff` | 支撑概率、边缘约束及熵下界 |
| `projection`，`sharp_arch` | 原稿的投影与紧致性步骤 |
| `valued_test`，`strip_bound` | 三种方向混用时，坐标条带并集质量与赋值下界 |
| `answer`，`finite_estimate`，`example_9900` | 依次是极限、原稿有限维下界、指定参数下的 9,900 下界 |

在 $d=10\,000,b=10,q=990,\varepsilon\le10^{-3}$ 时，`example_9900` 排除了 9,899 个切片。工程未形式化 9,900 的构造上界、一般高阶版本、整条最优误差曲线或几何指数。核查结果也不能确立首发优先权。

### 复现

`ATG_OQ1.lean` 是独立的单文件源码，只导入 Mathlib。已有同版本 Mathlib 的环境可以直接运行 Lean。使用完整工程时，在有 elan 和网络的环境中从解压后的工程根目录运行

```sh
lake exe cache get
lake env lean -t 0 -j4 -DwarningAsError=true ATG_OQ1.lean
```

版本锁定到 Lean 4.19.0 和 Mathlib 提交 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。本次直接使用这些版本的工具链与已下载的依赖，在干净目录运行了同样的 Lean 检查，退出码为 0。`verification.log` 保存工具版本、显式前提、结论类型和依赖检查。第一次获取依赖可能需要一些时间。

### 独立的纸面核对

附录 `Alternative.md` 尝试用张量幂、符号向量与行列式整除绕开外部高度定理。它有单独的假设说明和有限维常数，未经过 Lean 验证或同行评审。主程序没有导入这份附录。
