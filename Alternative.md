# Mixed slice directions for a perturbed diagonal tensor

**Exploratory paper proof, 19 December 2026.** This argument has not been formalized in Lean or independently refereed. It addresses [Open question 1 in the note by Dugongue](https://github.com/Dugongue/MathProofs/blob/2b0a0a46cbcea2126d7374ea2fad0fe0b516e23d/ArithmeticTensorGeometrySharpConstantsAndDecidability/ExactConstantsForTheArithmeticBounds.md?plain=1). It gives a different finite estimate without invoking the common-marginal height inequality. In particular, the estimate here does not certify the exact 9,900-slice example.

## Statement

Let $d\ge 1$, $b\ge 0$, $q\ge 1$ be integers. Let $Y$ be the three-way diagonal tensor of side $d$, with $Y_{iii}=1$ and all other entries zero. Suppose
$$
 Y=Z+G+L,\qquad 2^b Z\text{ integral},\qquad 2^{-q}G\text{ integral},
 \qquad \varepsilon=\frac{\|L\|_F}{\sqrt d}<1.
$$
Integrality means entrywise membership in $\mathbb Z$. A slice is the product of one vector on one leg with a matrix on the two other legs. Write $r$ for the least number of slices over $\mathbb Q$ summing to $Z$, allowing any combination of the three directions. Then
$$
 \boxed{\displaystyle
 \frac{r}{d}\ \ge\ \frac{q}{q+b}
 -3\sqrt{-\tfrac12\ln(1-\varepsilon^2)}
 -\frac{1}{2(q+b)}\log_2\frac{1+\varepsilon}{1-\varepsilon}.}
 \tag{1}
$$
Here $\ln$ is the natural logarithm. In particular, if $b/q\to 0$ and $\varepsilon\to 0$, then $r/d\to 1$, since $r\le d$ by expansion on the first leg. There is no bound on $4^b\|L\|_F^2$ in this implication. A final section describes the extension to complex slice decompositions.

The idea is to take many tensor copies. In suitable integral coordinates, most rows, columns and third-leg indices see a large common power of two. A signed contraction can remove the exceptional third-leg indices while retaining a substantial real correlation with the diagonal. This reduces the comparison to the determinant of a matrix minor.

## 1. Coordinates and tensor powers

Put $p=q+b$, $B=Y-L=Z+G$, and $T=2^b B$. Thus $T$ is integral and agrees with $2^b Z$ modulo $2^p$. For a decomposition with $r$ slices, let $a_i$ be the dimension of the span $W_i$ of the vectors isolated on leg $i$, so that $a_1+a_2+a_3\le r$.

For each $i$ there is a square integer matrix $U_i$ of odd determinant sending $W_i$ into the first $a_i$ coordinates. To see this for a nonzero rational subspace, choose a primitive integer vector $v$ in it. Some $v_j$ is odd. Use first row $e_j^{\mathsf T}$ and remaining rows $v_j e_k^{\mathsf T}-v_k e_j^{\mathsf T}$ for $k\ne j$. The determinant is $\pm v_j^{d-1}$ and $v$ maps to a nonzero multiple of the first coordinate vector. The projection of the image subspace to the remaining coordinates has dimension one less. Recurse on those coordinates, using the identity for the zero subspace.

Use the convention that each $U_i$ acts by left multiplication on its own vector factor. For
$$
 T'=(U_1\otimes U_2\otimes U_3)T
$$
every entry outside the union of the three strips $j_i\le a_i$ is divisible by $2^p$. Indeed, the transformed $Z$ vanishes there, and $2^b G$ is a multiple of $2^p$. No integrality of the individual slices is needed.

Fix $\delta>0$. For a positive integer $n$, set $D=d^n$. Index each leg of the $n$th tensor power by words in $\{1,\ldots,d\}^n$, so its coefficients are products of $n$ coefficients. A word on leg $i$ is exceptional if more than $(a_i/d+\delta)n$ of its letters lie in the first $a_i$ positions of the alphabet. Let $E_i$ denote the exceptional set and $e_i=|E_i|$. Then
$$
 e_i\le D\exp(-2\delta^2 n). \tag{2}
$$
Indeed, for a uniform word each indicator is an independent Bernoulli variable of mean $a_i/d$. The logarithm of the moment generating function of a centered Bernoulli variable has value and derivative zero at zero. Its second derivative is the variance of a tilted Bernoulli law, at most $1/4$. Thus at $t\ge0$ that logarithm is at most $t^2/8$. Apply the exponential Markov inequality to the sum with $t=4\delta$.

If $r/d+3\delta\ge1$, the bound $r/d\ge1-3\delta$ already holds. Otherwise define
$$
 h=\left\lfloor np(1-r/d-3\delta)\right\rfloor\ge 0 .
$$
For three nonexceptional words at least $n(1-r/d-3\delta)$ positions avoid all three strips by the union bound. Hence the corresponding entry of $(T')^{\otimes n}$ is divisible by $2^h$.

## 2. Matching the exceptional third-leg coordinates

Write $V_i=U_i^{\otimes n}$, a square matrix of size $D$ with odd determinant. Let $R=\mathbb Z/2^{np}\mathbb Z$. For a sign vector $w\in\{-1,1\}^D$, record
$$
 S(w)=\left((V_3^{\mathsf T})^{-1} w\bmod 2^{np}\right)_{E_3}\in R^{e_3},
$$
where the inverse is taken in $R$. The number $N$ of possible records satisfies $\ln N\le np(\ln 2)e_3$.

Suppose $S(w)=S(v)$ and put $x=w-v$. Contract the original, untransformed $B^{\otimes n}$ against $x$ on its third leg, obtaining the $D\times D$ real matrix
$$
 M(x)_{ij}=\sum_k (B^{\otimes n})_{ijk}x_k .
$$
The matrix $A=2^{bn}M(x)$ is integral. Modulo $2^{np}$, $V_1 A V_2^{\mathsf T}$ is the contraction of $(T')^{\otimes n}$ against $(V_3^{\mathsf T})^{-1}x$. That vector is zero on $E_3$. Consequently every entry outside the rows $E_1$ and columns $E_2$ of $V_1 A V_2^{\mathsf T}$ is divisible by $2^h$, since $h\le np$.

For $m=\operatorname{rank} M(x)$ every $m$-minor of this transformed matrix is divisible by
$$
 2^{h\max(0,m-e_1-e_2)}.
$$
Each determinant term uses at most $e_1+e_2$ exceptional rows or columns. This conclusion concerns the actual integer entries, even when the resulting exponent exceeds $np$. It passes to all $m$-minors of $A$ by Cauchy–Binet applied to the two inverse changes of basis, whose denominators are odd. If $m>0$, some $m$-minor is nonzero. Applying Hadamard's inequality and the arithmetic-geometric mean inequality to its row norms gives
$$
 2^{h(m-e_1-e_2)}
 \ \le\ \left(2^{bn}\sqrt{\frac{F(x)}{m}}\right)^m,
 \qquad F(x)=\|M(x)\|_F^2. \tag{3}
$$

## 3. A pair with large correlation

Define
$$
 \tau=\frac{\langle B,Y\rangle}{d},\qquad
 \nu=\frac{\|B\|_F}{\sqrt d},\qquad
 C(x)=\langle M(x),\operatorname{diag}(x)\rangle_F .
$$
We have $0<1-\varepsilon\le\tau\le\nu\le1+\varepsilon$ by Cauchy–Schwarz and the triangle inequality. For a uniformly random sign vector $w$, independence of its coordinates gives
$$
 \mathbb E C(w)=D\tau^n,\qquad \mathbb E F(w)=D\nu^{2n}. \tag{4}
$$
Indeed, $\mathbb E w_i w_k$ is the Kronecker delta. The first identity therefore sums the diagonal entries of $B^{\otimes n}$, and the second sums the squares of all its entries.

Choose $w$ uniformly and then choose $v$ uniformly from the same record class as $w$, allowing $v=w$. Conditional on the record $s$, the two vectors are independent and uniform on the class. Put $\mu_s=\mathbb E[w\mid S(w)=s]$ and $P_s=\mathbb P(S(w)=s)$. For each nonempty class, Jensen's inequality gives
$$
 \exp(\|\mu_s\|_2^2)
 \le \mathbb E[\exp\langle\mu_s,w\rangle\mid S(w)=s]
 \le P_s^{-1}\prod_j\cosh((\mu_s)_j)
 \le P_s^{-1}\exp(\|\mu_s\|_2^2/2).
$$
Here $\cosh t\le\exp(t^2/2)$ follows by comparing the series coefficients. Taking logs and averaging, then using concavity of $\ln$, yields
$$
 \mathbb E\|\mu_{S(w)}\|_2^2
 \le 2\sum_s P_s\ln(1/P_s)\le2\ln N. \tag{5}
$$
For $x=w-v$, the cross term satisfies
$$
 \begin{aligned}
 \left|\mathbb E\langle M(w),\operatorname{diag}(v)\rangle_F\right|
 &=\left|\mathbb E\langle M(w),\operatorname{diag}(\mu_{S(w)})\rangle_F\right|\\
 &\le \sqrt{D\nu^{2n}\cdot 2\ln N}\\
 &\le D\nu^n\sqrt{2np\ln 2}\exp(-\delta^2 n).
 \end{aligned}
$$
Assume now $\delta^2>\ln(\nu/\tau)$. With $d,b,q,B$ fixed and $n$ sufficiently large, this is at most $D\tau^n/2$. Exchangeability gives the same estimate for the opposite cross term. Also $\mathbb E\langle M(w),M(v)\rangle_F=\mathbb E\|M(\mu_{S(w)})\|_F^2\ge0$. Expanding both quadratic forms now gives
$$
 \mathbb E C(x)\ge D\tau^n,\qquad
 \mathbb E F(x)\le 2D\nu^{2n}.
$$
Thus some record-matched pair satisfies
$$
 C(x)-\frac{\tau^n}{4\nu^{2n}}F(x)\ge \frac12D\tau^n. \tag{6}
$$
Fix such a pair. Its $m$ is positive. Let $P$ be the orthogonal projection onto the column space of $M(x)$. Since $P M(x)=M(x)$ and $|x_j|\le2$, we have
$$
 C(x)\le\sqrt{F(x)}\,\|P\operatorname{diag}(x)\|_F
 \le2\sqrt{m F(x)} .
$$
The first inequality uses $P^{\mathsf T}M(x)=M(x)$ and Cauchy–Schwarz. The second uses $\|P\|_F^2=m$. Combining with (6) first gives $\sqrt{F(x)/m}\le 8(\nu^2/\tau)^n$. Using this in $D\tau^n/2\le 2\sqrt{mF(x)}$ gives
$$
 m\ge \frac{D}{32}(\tau/\nu)^{2n},\qquad
 \frac{e_1+e_2}{m}\le 64\exp\bigl(-2n(\delta^2-\ln(\nu/\tau))\bigr). \tag{7}
$$

## 4. The limit

Suppose $r/d+3\delta<1$. Take base-two logarithms in (3) and divide by $mn$. The result is
$$
 \frac hn\left(1-\frac{e_1+e_2}{m}\right)
 \le b+\frac{3}{n}+\log_2(\nu^2/\tau).
$$
By (7), for fixed data and $\delta^2>\ln(\nu/\tau)$ we may let $n\to\infty$ to obtain
$$
 p(1-r/d-3\delta)\le b+\log_2(\nu^2/\tau). \tag{8}
$$
Expanding $\|B-Y\|_F^2$ gives $2\tau=\nu^2+1-\varepsilon^2\ge2\nu\sqrt{1-\varepsilon^2}$. Hence
$$
 \ln(\nu/\tau)\le-\tfrac12\ln(1-\varepsilon^2),\qquad
 \nu^2/\tau\le \frac{1+\varepsilon}{\sqrt{1-\varepsilon^2}}
 =\sqrt{\frac{1+\varepsilon}{1-\varepsilon}} .
$$
For any $\delta>\sqrt{-\tfrac12\ln(1-\varepsilon^2)}$, (8) gives (1) with $3\delta$ in place of its square-root term. The same bound is immediate when $r/d+3\delta\ge1$ because $q/p\le1$ and the last penalty in (1) is nonnegative. Let $\delta$ decrease to the stated threshold. This proves (1). The limit in the number of copies was taken separately for each fixed instance, so no growth relation between $q$ and $d$ is needed.

## Extension to complex slices

The rational case above suffices for a question stated with rational slices. If slices over $\mathbb C$ are allowed, the following additional standard facts from algebra give the same estimate.

For a fixed choice of slice orientations the coefficient equations are finitely many polynomial equations over $\mathbb Q$. A complex solution implies a solution over $\overline{\mathbb Q}$ by the weak Nullstellensatz. Embed its number field into $\overline{\mathbb Q}_2$ and take a finite extension $K/\mathbb Q_2$ containing its image, with valuation ring $\mathcal O$. In the coordinate argument of Section 1 scale a nonzero vector to have integral coordinates and one unit pivot. The same elimination gives $U_i\in\mathrm{GL}_d(\mathcal O)$. All divisibility statements in Section 2 hold over $\mathcal O$, including Cauchy–Binet. For ordinary integer minors, membership in $2^k\mathcal O$ still implies divisibility by $2^k$ over $\mathbb Z$.

Use $\mathcal O/2^{np}\mathcal O$ for the records. Its cardinality is $2^{np[K:\mathbb Q_2]}$, since $\mathcal O$ is free of rank $[K:\mathbb Q_2]$ over $\mathbb Z_2$. In Section 3 the cross-term bound acquires a factor $\sqrt{[K:\mathbb Q_2]}$. This is fixed as $n\to\infty$. The contraction, its real norm, and the real determinant comparison still use the original rational tensor and integer sign differences. Consequently (1) survives unchanged.
