# Three-Variable Rado Boundedness (`5 ≤ max minColours ≤ 12`, `≤ 4` for `|aᵢ| ≤ 8`, and 11-Colour Obstructions)

This note gives a mathematical account of the four kernel-verified result families formalized in Lean 4 (`v4.35.0`) in this repository: (1) a uniform 12-colour upper bound for all non-Rado homogeneous three-variable linear equations, (2) a kernel-checked 4-regularity lower bound and `[5, 6]` colour bracket for `x + 14y = 2z` (narrowing Ben Green's Open Problem 21 to `[5, 12]` inside Lean's kernel), (3) a 4-colour bound for all non-Rado equations with nonzero coefficients of absolute value at most 8, and (4) arithmetic and structural obstructions to an 11-colour counterexample (height `> 10^126`, abc quality `> 17/5`, pair gcd `> 10^24 g`, shared prime fourth powers, and singleton prime ninth powers). Each result is annotated with its Lean declaration name in `RadoBoundedness`.

---

## 1. Statements and context

Let $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$. We say that $a$ satisfies **Rado's condition** (`RadoBoundedness.RadoCondition`) if some nonempty subset $I \subseteq \{0, 1, 2\}$ has $\sum_{i \in I} a_i = 0$. By Rado's regularity theorem (1933), for nonzero coefficients $a_0, a_1, a_2$, the homogeneous equation
$$a_0 x_0 + a_1 x_1 + a_2 x_2 = 0$$
is partition regular over $\mathbb{N}_{>0}$ if and only if $a$ satisfies Rado's condition.

When $a$ fails Rado's condition, let `AvoidsColoring a r` denote the existence of an $r$-colouring $\mathrm{col} : \mathbb{N} \to \{0, \dots, r-1\}$ with no monochromatic positive solution $(x_0, x_1, x_2) \in \mathbb{N}_{>0}^3$, and let
$$\mathrm{minColours}(a) := \inf \{r \in \mathbb{N} : \mathrm{AvoidsColoring}(a, r)\}.$$

**Theorem 1** (*Lean:* `RadoBoundedness.avoidsColoring_twelve`, `RadoBoundedness.minColours_le_twelve`).
*For every $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$ failing Rado's condition, there exists a $12$-colouring of $\mathbb{N}$ avoiding monochromatic positive solutions to $a_0 x_0 + a_1 x_1 + a_2 x_2 = 0$. In particular, $\mathrm{minColours}(a) \le 12$.*

**Theorem 2** (*Lean:* `RadoBoundedness.avoidsColoring_four_of_coeff_le_eight`, `RadoBoundedness.minColours_le_four_of_coeff_le_eight`).
*For every $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$ with $0 < |a_i| \le 8$ for all $i \in \{0, 1, 2\}$ failing Rado's condition, there exists a $4$-colouring of $\mathbb{N}$ avoiding monochromatic positive solutions to $a_0 x_0 + a_1 x_1 + a_2 x_2 = 0$. In particular, $\mathrm{minColours}(a) \le 4$.*

**Theorem 3** (*Lean:* `RadoBoundedness.not_rado_one_fourteen_neg_two`, `RadoBoundedness.minColours_one_fourteen_neg_two_ge_five`, `RadoBoundedness.minColours_one_fourteen_neg_two_le_six`).
*The triple $(1, 14, -2)$ fails Rado's condition, and the equation $x + 14y = 2z$ satisfies $5 \le \mathrm{minColours}(1, 14, -2) \le 6$. In particular, a $4$-regular non-Rado homogeneous three-variable linear equation exists.*

**Theorem 4** (*Lean:* `RadoBoundedness.minColours_le_eleven_of_height_le_ten_pow_126`, `RadoBoundedness.exists_abc_quality_gt_seventeen_fifths`, `RadoBoundedness.minColours_le_eleven_of_abc_seventeen_fifths`, `RadoBoundedness.minColours_le_eleven_of_small_pair_gcd`, `RadoBoundedness.minColours_le_eleven_of_fourth_power_free_pair_gcds`, `RadoBoundedness.minColours_le_eleven_of_ninth_power_free_singletons`).
*For every non-Rado triple $a \in \mathbb{Z}^3$, eleven colours suffice ($\mathrm{minColours}(a) \le 11$) if any of the following holds: (a) $\max_i |a_i| \le 10^{126}$; (b) some pair gcd satisfies $\gcd(|a_i|, |a_j|) \le 10^{24}\gcd(|a_0|,|a_1|,|a_2|)$; (c) all three pair gcds of the primitive normalized triple are fourth-power-free; or (d) $a$ is primitive and every prime dividing exactly one coefficient divides it to exponent at most $8$. Moreover, any non-Rado triple with $\mathrm{minColours}(a) > 11$ yields coprime positive integers $x, y$ with $\operatorname{rad}(xy(x+y))^{17} < (x+y)^5$ (abc quality $> 17/5 = 3.4$), so the explicit uniform abc inequality $(x+y)^5 \le \operatorname{rad}(xy(x+y))^{17}$ implies $\mathrm{minColours}(a) \le 11$ for all non-Rado $a \in \mathbb{Z}^3$.*

Fox and Kleitman (2006, Theorem 2) proved $\mathrm{minColours}(a) \le 24$ over the positive integers and nonzero rationals. Ben Green's Open Problem 21 (`Green21.green_21.variants.fox_kleitman_sharp`) asks for the sharp uniform upper bound on $\mathrm{minColours}(a)$ over homogeneous three-variable equations. Chang, De Loera, and Wesley (2022) noted that it was unknown whether $24$ is best possible or whether any non-regular homogeneous three-variable equation is $4$-regular, and proved that no non-regular equation with $1 \le a, b, c \le 5$ is $4$-regular.

Theorems 1 and 3 together narrow the sharp homogeneous threshold from $[4, 24]$ to $[5, 12]$ entirely inside Lean's kernel (independent of Guy's earlier lower bound $\mathrm{minColours}(1, 2, -5) \ge 4$). Sai Smaran S B (December 2, 2026, `hexagon:2612.00228v1`) independently proved the uniform $12$-colour upper bound and a $9$-colour bound for pairwise coprime equations. Fox-Kleitman's Problem 1 concerns the general threshold $k(1, 3) \in [4, 36]$ including inhomogeneous equations (with $36$ from their Theorem 3(1)), which is unchanged here. Note also that our logarithmic colourings colour $\mathbb{N}_{>0}$ rather than $\mathbb{Q} \setminus \{0\}$, matching `Green21.minColours`. Theorem 2 extends the Chang-De Loera-Wesley non-4-regularity range from $5$ to $8$.

---

## 2. Reduction to coprime normalized triples

Write `AvoidsThree a₁ a₂ a₃ r` for the unpacked form of `AvoidsColoring ![a₁, a₂, a₃] r` (*Lean:* `RadoBoundedness.avoidsColoring_iff_avoidsThree`, `RadoBoundedness.avoidsColoring_of_avoidsThree`). Failure of Rado's condition is equivalent to all seven nonempty subset sums being nonzero (*Lean:* `RadoBoundedness.NonRadoThree`, `RadoBoundedness.nonRadoThree_of_not_radoCondition`):
$$a_1,\, a_2,\, a_3,\, a_1+a_2,\, a_1+a_3,\, a_2+a_3,\, a_1+a_2+a_3 \neq 0.$$

Both `NonRadoThree` and `AvoidsThree` are preserved under:
1. **Nonzero scaling** (*Lean:* `avoidsThree_scale`, `nonRadoThree_of_scale`): dividing $(a_0, a_1, a_2)$ by $g = \gcd(|a_0|, |a_1|, |a_2|) > 0$ (*Lean:* `natAbs_ediv_gcd_coprime`) reduces to $\gcd(|a_1|, |a_2|, |a_3|) = 1$.
2. **Coordinate permutations** (*Lean:* `avoidsThree_swap₁₂`, `avoidsThree_swap₂₃`, `avoidsThree_swap₁₃`, `avoidsThree_twelve_of_coprime`): sorting by absolute value gives $|a_1| \le |a_2| \le |a_3|$.
3. **Global negation** (*Lean:* `avoidsThree_neg`, `nonRadoThree_neg`, `avoidsThree_twelve_of_sorted`): negating all three coefficients if $a_1 < 0$ gives $a_1 > 0$.

Setting $u_i := |a_i| > 0$, we have $0 < u_1 \le u_2 \le u_3$, $\gcd(u_1, u_2, u_3) = 1$, and $a_1 = u_1 > 0$. The signs of $a_2, a_3$ yield five configurations (*Lean:* `avoidsThree_twelve_normalized`):

- **All positive** $(u_1, u_2, u_3)$: $u_1 x + u_2 y + u_3 z > 0$ for all $x, y, z > 0$, so $1$ colour suffices (*Lean:* `avoidsThree_of_pos`, `avoidsThree_mono`).
- **One positive, two negative** $(u_1, -u_2, -u_3)$: $a_1 + a_2 \neq 0$ forces $u_1 < u_2 \le u_3$.
- **Alternating signs** $(u_1, -u_2, u_3)$: $a_1 + a_2 \neq 0$ and $a_2 + a_3 \neq 0$ force $u_1 < u_2 < u_3$.
- **Two positive, subadditive negative** $(u_1, u_2, -u_3)$ with $u_1 \le u_2 < u_3 < u_1 + u_2$.
- **Two positive, superadditive negative** $(u_1, u_2, -u_3)$ with $u_1 \le u_2$ and $u_1 + u_2 < u_3$.

---

## 3. 3-fold circular $p$-adic colourings at $M = 12$

For a prime $p$ and nonzero $a \in \mathbb{Z}$, let $v_p(a)$ denote the $p$-adic valuation of $|a|$ (*Lean:* `RadoBoundedness.vp`).

### 3.1 Graph-colouring primitives and additive packing

Fox and Kleitman (2006) construct $p$-adic colourings as a direct product of a valuation colouring and a $3$-colouring of $(\mathbb{Z}/p^{e+1}\mathbb{Z})^\times$, multiplying the colour count by $3$. Our $p$-adic improvement replaces this product with an additive circular packing of the $\mathrm{Fin}\,3$ Cayley colour into a valuation block colouring modulo $M$.

**Lemma 3.1 (Cayley 3-colouring)** (*Lean:* `RadoBoundedness.cayley_three_coloring`).
*If $G$ is a finite group and $g \in G \setminus \{1\}$, then there exists $C : G \to \{0, 1, 2\}$ such that $C(gu) \neq C(u)$ for every $u \in G$.*

*Proof.* Let $d = \mathrm{ord}(g) \ge 2$. Partition $G$ into left orbits $\{g^j r : 0 \le j < d\}$ of $\langle g \rangle$, and set $C(g^j r) = 2$ if $j = d-1$ and $d$ is odd, and $C(g^j r) = j \bmod 2$ otherwise. $\square$

**Lemma 3.2 (Greedy 4-colouring)** (*Lean:* `RadoBoundedness.diff_graph_four_coloring`).
*For any $d_1, d_2, d_3 \in \mathbb{N}$, there exists $\mathrm{col} : \mathbb{N} \to \mathrm{Fin}\,4$ such that $\mathrm{col}(m) \neq \mathrm{col}(n)$ whenever $m < n$ and $n - m \in \{d_1, d_2, d_3\}$.*

*Proof.* Colour $n = 0, 1, 2, \dots$ greedily; each $n$ has at most $3$ already-coloured neighbours $n - d_1, n - d_2, n - d_3$. $\square$

**Lemma 3.3 (Circular 3-fold modular gap)** (*Lean:* `circular_gap_ne`, `mod_ne_of_between`, `eq_of_add_mod_eq`).
*Let $M \ge 6$, $A > 0$, $B \in \mathbb{N}$ satisfy $3B \le (M - 3)A$, and let $c_1, c_2 \in \{0, 1, 2\}$.*
1. *If $v_1 + A \le v_2 \le v_1 + B$, then $(\lfloor 3v_1 / A \rfloor + c_1) \not\equiv (\lfloor 3v_2 / A \rfloor + c_2) \pmod M$.*
2. *If $v_1 = v_2$ and $(\lfloor 3v_1 / A \rfloor + c_1) \equiv (\lfloor 3v_2 / A \rfloor + c_2) \pmod M$, then $c_1 = c_2$.*

*Proof.* Set $q_i = \lfloor 3v_i / A \rfloor$. For (1), $q_1 A \le 3v_1 < (q_1 + 1)A$ and $3v_1 + 3A \le 3v_2 \le 3v_1 + 3B < (q_1 + 1)A + (M - 3)A = (q_1 + M - 2)A$, so $q_1 + 3 \le q_2 \le q_1 + M - 3$. Since $c_1, c_2 \in \{0, 1, 2\}$, we obtain $1 \le (q_2 + c_2) - (q_1 + c_1) \le M - 1$, ruling out congruence modulo $M$. Part (2) follows from $|c_1 - c_2| \le 2 < M$. $\square$

### 3.2 Three $p$-adic colouring lemmas

For any prime $p$ and $k \in \mathbb{N}$, define the unit part $u_p(n) := (n / p^{v_p(n)}) \bmod p^k \in (\mathbb{Z}/p^k\mathbb{Z})^\times$ for $n > 0$ (*Lean:* `natUnitPart`).

**Proposition 3.4 (Distinct valuations; Fox-Kleitman Lemma 4)** (*Lean:* `RadoBoundedness.avoidsThree_of_distinct_vp`).
*If $p$ is prime and $0 = v_p(a) < v_p(b) < v_p(c)$, then `AvoidsThree a b c 4`.*

*Proof.* Apply Lemma 3.2 with $\{d_1, d_2, d_3\} = \{v_p(b),\, v_p(c),\, v_p(c) - v_p(b)\}$ to obtain $C' : \mathbb{N} \to \mathrm{Fin}\,4$, and set $\mathrm{col}(n) := C'(v_p(n))$. In any monochromatic solution $ax + by + cz = 0$, the valuations $v_p(ax) = v_p(x)$, $v_p(by) = v_p(b) + v_p(y)$, and $v_p(cz) = v_p(c) + v_p(z)$ are pairwise distinct, so $v_p(ax + by) = \min(v_p(ax), v_p(by)) \neq v_p(cz)$, contradicting $ax + by = -cz$. $\square$

**Proposition 3.5 (Two equal positive valuations; strengthened Lemma 5)** (*Lean:* `RadoBoundedness.avoidsThree_of_two_equal_vp`).
*Let $p$ be prime and $M \ge 6$. If $a, b, c, a+b \neq 0$, $0 = v_p(c) < d := v_p(a) = v_p(b)$, and*
$$3\, v_p(a + b) \le (M - 3)\, d,$$
*then `AvoidsThree a b c M`.*

*Proof.* Let $e := v_p(a + b) - d \ge 0$, $a_0 := a / p^d$, $b_0 := b / p^d$, and $Q := p^{e+1}$. Then $a_0, b_0$ are units modulo $Q$, and $g := -a_0 b_0^{-1} \neq 1$ in $(\mathbb{Z}/Q\mathbb{Z})^\times$ because $p^{e+1} \nmid (a_0 + b_0)$. Let $C_1 : (\mathbb{Z}/Q\mathbb{Z})^\times \to \{0, 1, 2\}$ be a Cayley $3$-colouring for $g$ (Lemma 3.1), and define
$$\mathrm{col}(n) := \bigl(\lfloor 3 v_p(n) / d \rfloor + C_1(u_p(n))\bigr) \bmod M.$$
Suppose $ax + by = -cz$ is a monochromatic positive solution, and write $v_x = v_p(x)$, $v_y = v_p(y)$, $v_z = v_p(z)$. Then $v_p(ax + by) = v_p(-cz) = v_z$.
- If $v_x < v_y$, then $v_z = d + v_x$, so $v_x + d \le v_z \le v_x + v_p(a+b)$, contradicting $\mathrm{col}(x) = \mathrm{col}(z)$ by Lemma 3.3(1) with $A = d$, $B = v_p(a+b)$. The case $v_y < v_x$ is symmetric.
- If $v_x = v_y$, then $v_z \ge d + v_x$. If $v_z \le v_x + v_p(a+b)$, Lemma 3.3(1) again contradicts $\mathrm{col}(x) = \mathrm{col}(z)$. Otherwise $v_z \ge v_x + v_p(a+b) + 1 = d + v_x + e + 1$, so $Q \mid (a_0 u_p(x) + b_0 u_p(y))$. Hence $u_p(y) = g \cdot u_p(x)$ in $(\mathbb{Z}/Q\mathbb{Z})^\times$, so $C_1(u_p(y)) \neq C_1(u_p(x))$, contradicting $\mathrm{col}(x) = \mathrm{col}(y)$ via Lemma 3.3(2). $\square$

**Proposition 3.6 (One positive valuation; strengthened Lemma 6)** (*Lean:* `RadoBoundedness.avoidsThree_of_one_pos_vp`).
*Let $p$ be prime and $M \ge 6$. If $a, b, c, a+b \neq 0$, $0 = v_p(a) = v_p(b) < C := v_p(c)$, and*
$$(M - 3)\, v_p(a + b) \le (M - 6)\, C,$$
*then `AvoidsThree a b c M`.*

*Proof.* Set $e := v_p(a + b)$. The hypothesis implies $e < C$, so $A := C - e > 0$ and $3C \le (M - 3)A$. With $Q := p^{e+1}$, $g := -a b^{-1} \neq 1$ in $(\mathbb{Z}/Q\mathbb{Z})^\times$, and $C_1$ from Lemma 3.1, define
$$\mathrm{col}(n) := \bigl(\lfloor 3 v_p(n) / A \rfloor + C_1(u_p(n))\bigr) \bmod M.$$
In a monochromatic solution $ax + by = -cz$, we have $v_p(ax + by) = C + v_z$.
- If $v_x < v_y$, then $v_x = C + v_z$, so $v_z + A \le v_x \le v_z + C$, contradicting $\mathrm{col}(z) = \mathrm{col}(x)$ by Lemma 3.3(1) with $(A, B) = (C - e, C)$. The case $v_y < v_x$ is symmetric.
- If $v_x = v_y$, then $v_x \le C + v_z$. If $v_z + A \le v_x$, Lemma 3.3(1) contradicts $\mathrm{col}(z) = \mathrm{col}(x)$. Otherwise $v_x < v_z + C - e$, so $C + v_z \ge v_x + e + 1$, giving $Q \mid (a u_p(x) + b u_p(y))$ and $u_p(y) = g \cdot u_p(x)$, contradicting $\mathrm{col}(x) = \mathrm{col}(y)$ via Lemma 3.3(2). $\square$

### 3.3 Prime-by-prime aggregation at $M = 12$

Suppose $(a_1, a_2, a_3)$ satisfies `NonRadoThree`, $\gcd(|a_1|, |a_2|, |a_3|) = 1$, and $\neg\,\mathrm{AvoidsThree}(a_1, a_2, a_3, 12)$. For each prime $p$, write $e_i := v_p(a_i)$, $s_{ij} := v_p(a_i + a_j)$, and $s_{123} := v_p(a_1 + a_2 + a_3)$. By coprimality, $\min(e_1, e_2, e_3) = 0$. Proposition 3.4 rules out two distinct positive valuations. Thus at each prime $p$:
- If two valuations are equal and positive ($0 = e_k < e_i = e_j$), failure of Proposition 3.5 at $M = 12$ forces $3 e_i < s_{ij}$.
- If one valuation is positive ($0 = e_i = e_j < e_k$), failure of Proposition 3.6 at $M = 12$ forces $2 e_k < 3 s_{ij}$, and since $s_{123} \ge \min(s_{ij}, e_k)$ (*Lean:* `vp_sum_three_ge_of_one_pos`), also $2 e_k \le 3 s_{123}$.

Checking the seven possible valuation patterns verifies three linear inequalities at every prime $p$ (*Lean:* `prime_valuation_bounds_twelve`):
$$\begin{aligned}
6 e_1 + 6 e_2 + 6 e_3 &\le 4 s_{12} + 4 s_{13} + 4 s_{23} + 5 s_{123}, \\
14 e_1 + 14 e_2 + 16 e_3 &\le 13 s_{12} + 10 s_{13} + 10 s_{23} + 11 s_{123}, \\
9 e_1 + 12 e_2 + 12 e_3 &\le 7 s_{12} + 7 s_{13} + 8 s_{23} + 11 s_{123}.
\end{aligned}$$
Since all seven subset sums are nonzero, $v_p(X) \le v_p(Y)$ for all primes $p$ implies $X \mid Y$ and hence $X \le Y$. Writing $A_i := |a_i|$, $S_{ij} := |a_i + a_j|$, and $S_{123} := |a_1 + a_2 + a_3|$, we obtain:

**Theorem 3.7 (Three $M = 12$ prime-product inequalities)** (*Lean:* `RadoBoundedness.three_inequalities_of_not_avoids_twelve`).
*If a coprime non-Rado triple $(a_1, a_2, a_3)$ admits no $12$-colouring, then:*
$$\begin{aligned}
A_1^{6} A_2^{6} A_3^{6} &\le S_{12}^{4} S_{13}^{4} S_{23}^{4} S_{123}^{5}, \tag{$Q_{\mathrm{sym}}$} \\
A_1^{14} A_2^{14} A_3^{16} &\le S_{12}^{13} S_{13}^{10} S_{23}^{10} S_{123}^{11}, \tag{$Q_{S_{12}}$} \\
A_1^{9} A_2^{12} A_3^{12} &\le S_{12}^{7} S_{13}^{7} S_{23}^{8} S_{123}^{11}. \tag{$Q_{\mathrm{hi23}}$}
\end{aligned}$$

*Unformalized heuristic remark on the $M = 12$ cutoff.* Within the linear prime-by-prime large-valuation framework, consider any prime-product inequality $\prod A_i^{\alpha_i} \le S_{12}^{\beta_{12}} S_{13}^{\beta_{13}} S_{23}^{\beta_{23}} S_{123}^{\gamma}$ with non-negative exponents (not all $\alpha_i = 0$) deduced prime-by-prime from failure of Propositions 3.5 and 3.6 at palette size $M$. Summing the six non-trivial valuation-pattern constraints gives
$$3 \cdot \deg(\mathrm{RHS}) \ge \left(\frac{12}{M - 3} + \frac{M - 3}{M - 6}\right) \deg(\mathrm{LHS}).$$
At $M = 12$, $12/9 + 9/6 = 17/6 < 3$, so homogeneous and super-homogeneous ($\deg(\mathrm{RHS}) \le \deg(\mathrm{LHS})$) prime-product inequalities exist, reaching degree $18 > 17$ in $Q_{\mathrm{sym}}$. At $M = 11$, $12/8 + 8/5 = 31/10 > 3$, so no such inequality with $\deg(\mathrm{RHS}) \le \deg(\mathrm{LHS})$ exists from these 3-fold circular $p$-adic lemmas alone. This remark is not formalized in Lean.

---

## 4. Two-base product and single-base logarithmic 12-colourings

For any real base $R > 1$ and positive integer $M$, define $b_R(n) := \lfloor \log_R n \rfloor$ (`logBucket`) and $\mathrm{logCol}_M(R)(n) := b_R(n) \bmod M$ (`logCol`). For positive integers $x, y$ with $\mathrm{logCol}_M(R)(x) = \mathrm{logCol}_M(R)(y)$, we have $M \mid (b_R(x) - b_R(y))$ (`dvd_logBucket_sub`), which gives two basic step implications (`step_ratio_lt`, `step_ratio_gt`):
- If $x < R^{M-1} y$, then $b_R(x) \le b_R(y)$ and hence $x < R y$.
- If $x > R y$, then $b_R(x) - b_R(y) \ge M$ and hence $x > R^{M-1} y$.

### 4.1 Two-base product 12-colourings (`prodLogCol`)

Factoring $12 = M_1 \cdot M_2$ with $(M_1, M_2) \in \{(3, 4), (4, 3)\}$, define the 12-colouring
$$\mathrm{prodLogCol}_{M_1, M_2}(R_1, R_2)(n) := \bigl(\mathrm{logCol}_{M_1}(R_1)(n),\; \mathrm{logCol}_{M_2}(R_2)(n)\bigr) \in \mathrm{Fin}(M_1 M_2).$$

**Proposition 4.1 (Product avoidance engine)** (*Lean:* `avoidsThree_prod_engine`).
*Write $c_1 x_1 + c_2 x_2 = c_3 x_3$ ($c_1, c_2, c_3 > 0$) as $x_3 = x_1 / B + x_2 / A$ with $B := c_3/c_1$ and $A := c_3/c_2$. Suppose $\mathrm{logCol}_{M_1}(R_1)$ forces $x_2 / (A x_3) < \delta$ whenever $x_2 < A x_3$, and $\mathrm{logCol}_{M_2}(R_2)$ forbids $B(1 - \delta) x_3 < x_1 < B x_3$. Then `AvoidsThree c₁ c₂ (-c₃) 12`.*

Instantiating step 1 via `step1_of_lt_one` (for $A < 1$, base $R_1 = A^{-1}$, $\delta = A^{M_1 - 2}$) or `step1_sqrt_of_gt_one` (for $A > 1$, $M_1 = 3$, base $R_1 = \sqrt{A}$, $\delta = (\sqrt{A})^{-1}$), and step 2 via `step2_of_gt_one` (for $L > 1$, $U \le L^{M_2 - 1}$) or `step2_of_lt_one` (for $U < 1$, $U^{M_2 - 1} \le L$), yields six closed-form 12-colouring lemmas:

1. **One positive, two negative ($a_1 x_1 = a_2 x_2 + a_3 x_3$, $0 < a_1 < a_2, a_3$):**
   - `avoidsThree_prod34_one_pos_two_neg`: succeeds when $a_1^2 a_3 + a_1 a_2^2 \le a_2^2 a_3$.
   - `avoidsThree_prod43_one_pos_two_neg`: succeeds when $a_1 a_3^2 + a_1^2 a_2 \le a_2 a_3^2$.
2. **Two positive, one negative ($a_1 x_1 + a_2 x_2 = c x_3$, $0 < a_1, a_2 < c$):**
   - `avoidsThree_prod34_two_pos_one_neg`: succeeds when $1 \le (c / a_1)^2 \bigl(1 - (\sqrt{c / a_2})^{-1}\bigr)^3$.
3. **Alternating signs ($a_1 x_1 + a_3 x_3 = a_2 x_2$, $0 < a_1 < a_2 < a_3$):**
   - `avoidsThree_prod34_alternating`: succeeds when $a_1^2 a_3^3 \le a_2^2 (a_3 - a_2)^3$.
   - `avoidsThree_prod43_alternating`: succeeds when $a_1 a_3^4 \le a_2 (a_3^2 - a_2^2)^2$.
   - `avoidsThree_prod34_alternating_swap`: succeeds when $(a_2 / a_3)^2 + (\sqrt{a_2 / a_1})^{-1} \le 1$.

### 4.2 Single-base logarithmic 12-colourings (`logCol 12 R`)

**Proposition 4.2 (Alternating-sign quadrant)** (*Lean:* `RadoBoundedness.avoidsThree_arch12_alternating_box`).
*If $a_1, a_2, a_3 > 0$, $31 a_1 \le 20 a_2$ ($A := a_2/a_1 \ge 31/20$), and $3 a_2 \le 2 a_3$ ($B := a_3/a_2 \ge 3/2$), then `AvoidsThree a₁ (-a₂) a₃ 12`.*

*Proof.* First apply `avoidsThree_prod43_alternating` and `avoidsThree_prod34_alternating_swap`. Failure of the first with $B \ge 3/2$ forces $A \le 81/25$. Failure of the second with $A \ge 31/20$ forces $B \le 23/10$. On the compact box $A \in [31/20, 81/25]$, $B \in [3/2, 23/10]$, the single constant base $R = 34/25$ satisfies $R \le B$, $A \le R^{11}$, and $R / A + B R^{-11} \le 1$, so $\mathrm{logCol}_{12}(34/25)$ avoids monochromatic solutions (`avoidsThree_log12_alternating_k0`). $\square$

**Proposition 4.3 (Two positive, large negative)** (*Lean:* `RadoBoundedness.avoidsThree_arch12_two_pos_large_neg`).
*If $0 < a_1 \le a_2$, $c > 0$, and $5(a_1 + a_2) \le 4c$ ($D := c / (a_1 + a_2) \ge 5/4$), then `AvoidsThree a₁ a₂ (-c) 12`.*

*Proof.* Set $A := c/a_2 \in (D, 2D]$ and $B := c/a_1$.
- If $B \le D^{11}$: $\mathrm{logCol}_{12}(D)$ succeeds at $k = 0$ since $A \le 2D \le D^{11}$ for $D \ge 5/4$ (`avoidsThree_log12_two_pos_k0`).
- If $B > D^{11}$ and $D > 7/5$: `avoidsThree_prod34_two_pos_one_neg` succeeds directly because $B \ge (7/5)^{11}$ and $1 - (\sqrt{A})^{-1} \ge 154/1000$ give $B^2 (1 - (\sqrt{A})^{-1})^3 \ge 1$.
- If $B > D^{11}$ and $D \in [5/4, 7/5]$: split into $[5/4, 13/10]$ and $(13/10, 7/5]$ (`avoidsThree_two_pos_interval`). After first testing `avoidsThree_prod34_two_pos_one_neg`, failure gives an upper bound $B < b_{\mathrm{hi}}$ ($30$ on the first interval, $24$ on the second). In `two_pos_interval_exists_R`, choose $R = D$ when $D^{13} \le \frac{4}{5} B$ and $R = (\frac{4}{5} B)^{1/13}$ otherwise. Writing $b_R(x) - b_R(z) = 12p$ and $b_R(y) - b_R(z) = 12q$, we have $p = 1$ and $q \le 0$. The two-sided lemma `avoidsThree_log12_two_pos_twosided_k1` eliminates $(p, q) = (1, 0)$ from below ($1 \le R^{11}/B + (RA)^{-1}$) and $(p, q) = (1, \le -1)$ from above ($R^{13}/B + (R^{11} A)^{-1} \le 1$). $\square$

---

## 5. Closing all remaining regimes for Theorem 1 (`MainBound.lean`)

Suppose a normalized coprime triple $(a_1, a_2, a_3)$ is not covered by Section 2 (all positive) or Section 4, and assume for contradiction that no 12-colouring exists. Then $u_i = |a_i|$ and the subset-sum magnitudes $S_{ij}, S_{123}$ satisfy $Q_{\mathrm{sym}}$, $Q_{S_{12}}$, and $Q_{\mathrm{hi23}}$ of Theorem 3.7.

1. **Two positive, subadditive negative** ($u_1 \le u_2 < u_3 < u_1 + u_2$; *Lean:* `contra_two_pos_subadditive_neg_twelve`):
   Here $S_{12} = u_1 + u_2 \le 2 u_2$, $S_{13} = u_3 - u_1 \le u_2$, $S_{23} = u_3 - u_2 \le u_1$, and $S_{123} = u_1 + u_2 - u_3$. Since $S_{23} + S_{123} = u_1$ and $S_{13} + S_{123} = u_2$, AM-GM gives $4 S_{23} S_{123} \le u_1^2$ and $4 S_{13} S_{123} \le u_2^2$. Squaring $Q_{\mathrm{sym}}$ and multiplying by $2^{20}$ yields
   $$2^{20} u_1^{12} u_2^{12} u_3^{12} \le S_{12}^8 S_{13}^3 S_{23}^3 (4 S_{23} S_{123})^5 (4 S_{13} S_{123})^5 \le 2^8 u_1^{12} u_2^{12} (u_1 u_2^9) \le 2^8 u_1^{12} u_2^{12} u_3^{12},$$
   a contradiction.

2. **One positive, two negative** ($u_1 < u_2 \le u_3$, failing `prod34` and `prod43`; *Lean:* `contra_one_pos_two_neg_twelve`):
   Failure of `prod34` ($u_2^2 u_3 < u_1^2 u_3 + u_1 u_2^2$) with $u_2 \le u_3$ gives $8 u_2 < 13 u_1$. Failure of `prod43` ($u_2 u_3^2 < u_1 u_3^2 + u_1^2 u_2$) gives $S_{12} u_3^2 \le u_1^2 u_2$. Substituting this into $Q_{S_{12}}$ gives $u_2 u_3^{42} \le u_1^{12} S_{13}^{10} S_{23}^{10} S_{123}^{11}$. Splitting on $4 u_3 \le 7 u_1$, $\frac{7}{4} u_1 < u_3 \le \frac{5}{2} u_1$, and $u_3 > \frac{5}{2} u_1$ contradicts $Q_{S_{12}}$ (first case) or the reduced inequality (second and third cases) by exact integer arithmetic.

3. **Two positive, superadditive negative, small ratio** ($u_1 \le u_2$, $u_1 + u_2 < u_3 < \frac{5}{4}(u_1 + u_2)$, failing `prod34`; *Lean:* `contra_two_pos_superadditive_neg_twelve`):
   Set $t := u_2 / u_1 \ge 1$ and apply $Q_{\mathrm{hi23}}$:
   - *$t \in [1, 31/2]$* (`contra_two_pos_superadditive_small_ratio`): Since $4 S_{123} \le S_{12}$ and $S_{12} + S_{123} = u_3$, the elementary bound $5^{18} S_{12}^7 S_{123}^{11} \le 4^7 u_3^{18}$ (`pow18_weighted_bound`) eliminates $S_{12}$ and $S_{123}$. Using $4 u_3 \le 5(u_1 + u_2)$ gives $4^{14} 5^{12} u_1^9 u_2^{12} \le (u_2 + u_1)^6 (5 u_2 + u_1)^7 (u_2 + 5 u_1)^8$, which fails on the three monotone intervals $[1, 5]$, $[5, 10]$, and $[10, 31/2]$ (`quad_over_self_mono`).
   - *$t \in (31/2, 40)$*: Closed by 24 monotone rational boxes (`contra_two_pos_superadditive_box`), bounding $u_3 / u_2$ on each subinterval either from $\neg\mathrm{prod34}$ (`sqrt_A_lt_of_not_prod34`) or from $4 u_3 < 5(u_1 + u_2)$.
   - *$t \ge 40$* (`contra_two_pos_superadditive_large_ratio`): $\neg\mathrm{prod34}$ yields $\sqrt{u_3/u_2} < 271/250$ and $S_{23}^3 < (521/250)^3 u_1^2 u_2$. Combining six copies of this bound with the weighted AM-GM identity $8^8 a^7 b \le 7^7 (a + b)^8$ (`amgm_seven_one`) applied to $(a, b) = (S_{12}, S_{123})$ contradicts $Q_{\mathrm{hi23}}$.

4. **Alternating signs, small lower ratio** ($u_1 < u_2 < u_3$, $a := u_2 / u_1 < 31/20$, failing `prod43`; *Lean:* `contra_alternating_small_lower_ratio_twelve`):
   Set $b := u_3 / u_2 > 1$ and apply $Q_{S_{12}}$:
   - *Tail $b \ge 7/2$*: $\neg\mathrm{prod43}$ forces $S_{12} u_3^2 < 2 u_2^3$ and hence $41 u_2 < 49 u_1$. With $S_{13} S_{23} \le u_3^2$ and $S_{123} \le u_3$, multiplying $Q_{S_{12}}$ by $u_3^{26}$ gives $7^{11} 41^{14} \le 2^{24} 49^{14}$, impossible.
   - *Bounded $b < 7/2$*: Closed by 10 one-dimensional rational boxes on $a \in (1, 31/20]$ (`contra_alternating_small_lower_ratio_box`), using exact monotonicity of $(1 + 1/(ab))(1 - 1/b)$ (`pair_monotone_le`) and the upper bound on $b$ from $\neg\mathrm{prod43}$ (`upper_b_of_not_prod43`).

5. **Alternating signs, small upper ratio** ($u_1 < u_2 < u_3$, $b := u_3 / u_2 < 3/2$, failing `prod34` and `prod43`; *Lean:* `contra_alternating_small_upper_ratio_twelve`):
   Apply $Q_{\mathrm{hi23}}$:
   - *Tail $a \ge 10$*: $\neg\mathrm{prod43}$ gives $50 u_3 \le 61 u_2$. If $S_{23} \le 2 u_1$, then $S_{123} \le 3 u_1$ contradicts $Q_{\mathrm{hi23}}$ via $11^7 2^8 3^{11} < 10^{17}$. If $S_{23} > 2 u_1$, then $2 S_{123} \le 3 S_{23}$, and applying $\neg\mathrm{prod34}$ ($u_2^2 S_{23}^3 \le u_1^2 u_3^3$) six times contradicts $Q_{\mathrm{hi23}}$ via $11^8 3^{11} 61^{13} < 10^{10} 2^{11} 50^{14}$.
   - *Bounded $a < 10$*: Closed by 12 one-dimensional rational boxes on $a \in (1, 10]$ (`contra_alternating_small_upper_ratio_box`), again using `pair_monotone_le` and `upper_b_of_not_prod43`.

This exhausts all cases and completes the proof of Theorem 1. $\blacksquare$

---

## 6. Proof of Theorem 2: four colours for coefficients up to 8 (`FourColours/*.lean`)

### 6.1 Reduction to 187 normalized equations

Let $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$ satisfy $0 < |a_i| \le 8$ and $\neg\,\mathrm{RadoCondition}(a)$ (*Lean:* `avoidsThree_four_of_abs_le_eight`).
- If all three coefficients share a sign, $1$ colour suffices (`avoidsThree_of_pos`, `avoidsThree_neg`, `avoidsThree_mono`).
- Otherwise, global negation and a coordinate permutation bring the equation to $a x + b y = c z$ with $1 \le a, b, c \le 8$, $a \neq c$, $b \neq c$, and $a + b \neq c$ (`avoidsThree_four_pos_pos_neg`, `fourGood_of_le_eight`).
- Dividing by $g = \gcd(a, b, c)$ (`fourGood_of_div`) and sorting $a \le b$ (`fourGood_swap`) maps $(a, b, c)$ to `normTriple a b c`. Exhaustive kernel verification (`coverCheck_eq_true` via `decide +kernel`) proves that every valid triple with $1 \le a, b, c \le 8$ lands in the list `certTriples` of 187 coprime non-regular equations.

### 6.2 Soundness of $p$-adic class certificates (`FourColours/PadicClass.lean`)

Fix a prime $p$, a period $m \ge 1$, a precision $k \ge 1$, and a 4-colour table `tbl` indexed by $(v, u) \in \{0, \dots, m-1\} \times \{0, \dots, p^k - 1\}$. Colour each $n \in \mathbb{N}$ by
$$\mathrm{padicColour}(p, m, k, \mathrm{tbl}, n) := \mathrm{tblColour}(p^k, \mathrm{tbl},\; v_p(n) \bmod m,\; (n / p^{v_p(n)}) \bmod p^k) \in \{0, 1, 2, 3\}.$$

Write $a = p^{v_a} a'$, $b = p^{v_b} b'$, $c = p^{v_c} c'$ with $p \nmid a' b' c'$, and let `binv`, `cinv` be modular inverses of $b', c'$ modulo $p^k$. For any positive solution $a x + b y = c z$, write $x = p^{v_x} u_x$, $y = p^{v_y} u_y$, $z = p^{v_z} u_z$ with $p \nmid u_x u_y u_z$.

1. **Minimum valuation repeats** (`padic_three_cases`): Among the three term valuations $v_a + v_x$, $v_b + v_y$, $v_c + v_z$, the minimum occurs at least twice. Dividing out that power of $p$ leaves one of three forms: $a' u_x + b' u_y = p^d c' u_z$, $a' u_x + p^d b' u_y = c' u_z$, or $p^d a' u_x + b' u_y = c' u_z$, for some gap $d \ge 0$.
2. **Finite gap reduction** (`exists_gap_rep`): Every $d \in \mathbb{N}$ has a representative $d' < k + m$ with $d' \equiv d \pmod m$ and $p^{d'} \equiv p^d \pmod{p^k}$ (for $d \ge k$, take $d' = k + (d - k) \bmod m$, where both powers vanish modulo $p^k$).
3. **Unit determination** (`unit_of_low`, `unit_of_high_right`, `unit_of_high_left`): Reducing modulo $p^k$, two of the unit parts $(u_x, u_y, u_z) \bmod p^k$ uniquely determine the third using `binv` or `cinv`.

Therefore, checking all $(r, d', u, w) \in [0, m) \times [0, k+m) \times [0, p^k)^2$ across the three cases (`padicCore`, `padicCheck`) suffices to rule out monochromatic positive solutions (`padicColour_not_monochromatic`, `fourGood_of_padicCheck`). In `FourColours/Certificates.lean`, 183 of the 187 equations are discharged by invoking `fourGood_of_padicCheck` with `decide +kernel` (kernel reduction only; zero compiler-trust axioms).

### 6.3 Four digit-count colourings (`FourColours/LogClass.lean`)

The remaining 4 equations are proved directly using `logColour R M n := Nat.log R n % M`:
- `3x + 6y = z` (`fourGood_3_6_1`): $R = 3$, $M = 3$. Writing $u = \max(x, y)$, we have $3 u \le z \le 9 u$, forcing $\log_3 u + 1 \le \log_3 z \le \log_3 u + 2$, impossible when $\log_3 u \equiv \log_3 z \pmod 3$.
- `7x + 8y = z` (`fourGood_7_8_1`): $R = 7$, $M = 3$. For $u = \max(x, y)$, $7 u \le z \le 49 u$ gives $\log_7 u + 1 \le \log_7 z \le \log_7 u + 2$.
- `x + 2y = 6z` (`fourGood_1_2_6`): $R = 2$, $M = 4$. For $u = \max(x, y)$, $2 z \le u \le 8 z$ gives $\log_2 z + 1 \le \log_2 u \le \log_2 z + 3$.
- `x + 8y = 3z` (`fourGood_1_8_3`): $R = 2$, $M = 4$. Since $2 y < z$ and $\log_2 y \equiv \log_2 z \pmod 4$, we must have $\log_2 y + 4 \le \log_2 z$, so $8 y < z$ and hence $2 z < x < 4 z$, giving $\log_2 z + 1 \le \log_2 x \le \log_2 z + 2$.

Combining all 187 certificates (`certTriples_allFourGood`) completes the proof of Theorem 2. $\blacksquare$

---

## 7. Proof of Theorem 3: 4-regularity and `[5, 6]` bracket for `x + 14y = 2z` (`PositiveTransfer.lean`, `FourteenLower/*.lean`)

### 7.1 Colour-focusing transfer from augmented obstructions (`PositiveTransfer.lean`)

Fix positive integers $a, b, c$ and a bound $R \ge 1$. An **augmented solution** on $\{0, \dots, R\}$ under an $r$-colouring $f : \mathbb{N} \to \mathrm{Fin}\,r$ (`PositiveTransfer.AugmentedSolution`) is a triple $(x, y, z)$ with $0 < z \le R$, $0 \le x, y \le R$, $ax + by = cz$, and $f(x) = f(z)$ whenever $x > 0$ and $f(y) = f(z)$ whenever $y > 0$. An **augmented witness** (`PositiveTransfer.AugmentedWitness`) states that every $r$-colouring admits an augmented solution on $\{0, \dots, R\}$.

Adapting the forward-shift colour-focusing method of Golowich (2014, Corollary 2.3), we prove (`PositiveTransfer.exists_dilate_without_augmented`, `PositiveTransfer.not_avoidsThree_of_augmented`) that if $f$ avoids all positive monochromatic solutions to $ax + by = cz$, then some positive dilate $n \mapsto f(Dn)$ avoids all augmented solutions on $\{0, \dots, R\}$:
- By Mathlib's Hales-Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`), every finite colouring of $\mathbb{N}$ contains bounded monochromatic arithmetic progressions (`bounded_progression`).
- Lifting $f$ to the product colouring $n \mapsto (i \mapsto f(i n))$ on $\{0, \dots, R\}$ yields $A, d > 0$ such that $f(i(A + j d)) = f(i A)$ for all $i \le R$ and $j \le T \max(a, b) R!$.
- Setting $U = R!\, d$, an augmented solution $(x, y, z)$ for $i \mapsto f(i A)$ with colour $\mathrm{red} := f(z A)$ has $f(i A + l U) = \mathrm{red}$ for all $l \le T \max(a, b)$ and $1 \le i \le R$ with $f(i A) = \mathrm{red}$.
- If $x = 0$ (so $by = cz$), then for $1 \le t \le T$ the positive triple $(c U t,\; y A,\; z A + t a U)$ satisfies $a(c U t) + b(y A) = c(z A + t a U)$, forcing $f(c U t) \neq \mathrm{red}$; similarly if $y = 0$, while $x, y > 0$ immediately contradicts positive-solution avoidance.
- Iterating `palette` removes one colour at each step, contradicting the finite palette size $r$ after $r + 1$ steps.

Together with `avoidsColoring_twelve` (ensuring the `Nat.sInf` set is nonempty), `PositiveTransfer.lt_minColours_of_augmented` yields $r < \mathrm{minColours}(a, b, -c)$.

### 7.2 Kernel replay of the finite LRAT refutation (`FourteenLower/{ClauseReplay,Model,Replay,Bound}.lean`)

For $x + 14y = 2z$, any 4-colouring avoiding augmented solutions on $\{0, \dots, 2000\}$ must give $1, 2, 14$ three distinct colours (from $(2, 0, 1)$, $(14, 1, 14)$, $(0, 2, 14)$); renaming those colours to $0, 1, 2$ produces a `FourteenLower.Model` (`augmented_of_no_model`). On the $7$-smooth vertex set $\{2^i 3^j 5^k 7^l \le 2000 : i, j, k, l < 5\}$, the committed 21,241-clause text certificate `RadoBoundedness/FourteenLower/four-colour-refutation.lrat` gives a reverse-unit-propagation (RUP) refutation.

At elaboration time, `replay_fourteen` (`FourteenLower/Replay.lean`, `ClauseReplay.lean`) constructs an ordinary kernel theorem for each input and derived clause by unit propagation using only `Model.option`, `Model.edge` (with `Eq.refl` on `decide` for each equation instance), and `Classical.byContradiction`. Lean's kernel and Palomar's independent second kernel verify all derived clause proof terms directly, yielding `noFourteenModel : Model → False` and hence `minColours_one_fourteen_neg_two_ge_five : 5 ≤ minColours ![1, 14, -2]` using only `[propext, Classical.choice, Quot.sound]`.

### 7.3 Explicit 6-colour dyadic upper bound (`FourteenLower/DyadicSix.lean`)

Writing each positive integer $n = 2^v u$ with $u$ odd, define `dyadicSix n` to record $(v \bmod 3,\; u \bmod 4) \in \mathrm{Fin}\,6$. For any positive solution $x + 14y = 2z$ with $x = 2^i u$, $y = 2^j v$, $z = 2^k w$, we have $2^i u + 2^{j+1}(7v) = 2^{k+1} w$. If all three share a colour, then $i \equiv j \equiv k \pmod 3$ and $u \equiv v \equiv w \pmod 4$. By `padic_three_cases`, the minimum of $\{i, j+1, k+1\}$ must occur at least twice; the only modularly compatible case is $j + 1 = k + 1 < i$, forcing $i \ge j + 2$ and $4 \cdot 2^{i-j-2} u + 7v = w$, which contradicts $v \equiv w \pmod 4$ since $7v \equiv 3v \not\equiv v \pmod 4$ (`dyadicSix_avoids`, `minColours_one_fourteen_neg_two_le_six`). $\blacksquare$

---

## 8. Proof of Theorem 4: obstructions to an 11-colour counterexample

Write a primitive mixed-sign non-Rado equation in ordered form as $a x + b y = c z$ with $0 < a \le b$, $c > 0$, $\gcd(a, b, c) = 1$, and signed triple $(a, b, -c)$. Put $H := \max(b, c)$, $Z := |abc|$, and $S := |(a+b)(a-c)(b-c)(a+b-c)|$.

1. **Two-scale logarithmic 11-colourings and finite minimum sieve (`TwoScaleEleven.lean`, `CoefficientHeight.lean`, `SmallMinimum.lean`):** Two-scale logarithmic partitions force $H^{11} \le 40^{11} \min(a, c)^{29}$ (`coefficient_height_of_not_avoids_eleven`), and in the remaining real region either the compact bound $S^3 \le 59 Z^4$ holds or the cusp estimate $a S^{12} \le 172^4 c Z^{16}$ holds (`compact_or_fourth_power_ratio`). The kernel-checked finite sieve (`SmallMinimum.lean`) excludes every primitive equation with $\min(a, c) \le 6$.
2. **Local prime-power colourings and auxiliary primes through 79 (`SparseAngularDigits.lean`, `FiniteAngularLifts.lean`, `TerminalCarryTable.lean`, `TerminalAngularLifts.lean`, `TernarySignatureTables.lean`, `AuxiliaryDigitCertificate.lean`, `AuxiliaryUnitTiles.lean`, `AuxiliaryPrime43..79.lean`):**
   - For primes $p \ge 7$ dividing a single coefficient to order $d$, angular digit lifts yield 11 colours whenever $3e \le 2d$, where $e$ is the valuation of the opposite pair sum (`SparseAngularDigits.lean`). At $p = 3$ and $p = 5$, keeping $k = 2$ and $k = 1$ extra terminal base-$p$ digits (`TerminalCarryTable.lean` checked via `decide +kernel`, `TerminalAngularLifts.lean`) gives 11 colours whenever $3(e + k) \le 2d$, bounding the local denominator loss at $3$ and $5$ by a fixed constant.
   - First-unit-digit colourings (`AuxiliaryUnitTiles.lean` for $p \le 41$, and kernel-checked projective orbit tables `AuxiliaryPrime43.lean` through `AuxiliaryPrime79.lean` via `decide +kernel`) force every prime $p \le 79$ to divide $Z S$, hence $79\# \mid Z S$ (`QuadraticAbc.primorial_seventy_nine_dvd`).
   - Combining all primes gives the terminal divisor estimate `SubsetSumRadical.terminal_divisor_budget`: for every squarefree $m \mid Z S$,
     $$2 m Z^4 \mid 3^{11} 5^5 S^3.$$
3. **Height $> 10^{126}$ and abc quality $> 17/5$ (`TerminalCusp.lean`, `QuadraticAbc*.lean`, `CuspQuality.lean`):** Taking $m = 41\#$ excludes the compact case $S^3 \le 59 Z^4$; in the cusp $a S^{12} \le 172^4 c Z^{16}$, taking $m = 79\#$ yields $c > 10^{79} a$ (`aspect_ratio_of_not_avoids_eleven`). Combined with $H^{11} \le 40^{11} a^{29}$, this forces $H > 10^{126}$ and $\operatorname{rad}(Z S)^{116} \le 10^{1260} H^{18}$ (`cusp_bounds`), giving `minColours_le_eleven_of_height_le_ten_pow_126`. Partitioning the zero-sum quadruple $(a, b, -c, -(a+b-c))$ into two pairs in all three ways produces a coprime positive sum $x + y = K$ with $H^{10} \le 4^{15} K^{12}$ and $\operatorname{rad}(xyK) \mid Z S$ (`QuadraticAbc.exists_abc_with_radical`), which yields $\operatorname{rad}(xyK)^{17} < K^5$ (`exists_abc_quality_gt_seventeen_fifths`, `minColours_le_eleven_of_abc_seventeen_fifths`).
4. **Pair gcd $> 10^{24}$ and shared fourth powers (`PairDivisibility.lean`, `PairGcdHeight.lean`, `SharedCancellation.lean`):** For each permutation $(u, v, w)$ of the signed coefficients with $G = \gcd(|v|, |w|)$, local divisibility gives $|u|^3 |vw|^5 \mid G^{10} |(u+v)(u+w)|^3 |u+v+w|^5$, while the two-scale bounds in the cusp give $H^2 \le 73728 g^{10}$ for the least pair gcd $g$ (`PairGcdHeight.height_le`). Since $H > 10^{126}$, every pair gcd exceeds $10^{24}$ (`minColours_le_eleven_of_small_pair_gcd`). Furthermore, if no shared prime satisfies $8 d < 3 v_p(u + v) \le 11 d / 4$ (which has no integer solution for $d \le 3$), the extra valuation surplus at shared primes contradicts `79#` in the cusp (`SharedCancellation.lean`, `minColours_le_eleven_of_fourth_power_free_pair_gcds`).
5. **Singleton prime exponents $\le 8$ (`SingletonCubeBound.lean`, `SingletonFifth*.lean`, `SingletonCompensation.lean`):** Combining the singleton-cube transversal colouring (`SignedSectionArithmetic`, `SignedUnitSection`, `SingletonTransversals`, `SingletonTransversalTables`), the sixth-power lifts at $p = 5, 7$ (`FiniteAngularLifts`), and the dyadic angular colouring (`EvenAngularColoring`), the only exception to $5d \le 7e$ for singleton orders $d \le 8$ is $(p, d, e) = (3, 6, 4)$, whose loss of $3^{24}$ is absorbed by the three shared primes and dyadic valuation in the cusp and compact estimates (`SingletonCompensation.lean`, `minColours_le_eleven_of_ninth_power_free_singletons`). $\blacksquare$

---

## 9. Cross-reference table

| Mathematical result | Lean file | Declaration (`RadoBoundedness.*`) |
|---|---|---|
| Core definitions and invariance | `RadoBoundedness/Defs.lean` | `RadoCondition`, `AvoidsColoring`, `minColours`, `AvoidsThree`, `NonRadoThree` |
| 3-fold circular $p$-adic lemmas and $M = 12$ inequalities | `RadoBoundedness/PadicColoring.lean` | `cayley_three_coloring`, `diff_graph_four_coloring`, `avoidsThree_of_{distinct,two_equal,one_pos}_vp`, `three_inequalities_of_not_avoids_twelve` |
| Product and two-sided logarithmic 12-colourings | `RadoBoundedness/ArchimedeanColoring.lean` | `avoidsThree_prod{34,43}_*`, `avoidsThree_arch12_*` |
| Theorem 1 ($\le 12$) and corollaries | `RadoBoundedness/MainBound.lean` | `avoidsColoring_twelve`, `minColours_le_twelve`, `minColours_le_{fifteen,sixteen,twentyFour}` |
| Theorem 2 ($\le 4$ for $|a_i| \le 8$) | `RadoBoundedness/FourColours/*.lean` | `padicColour_not_monochromatic`, `certTriples_allFourGood`, `avoidsColoring_four_of_coeff_le_eight`, `minColours_le_four_of_coeff_le_eight` |
| Colour-focusing transfer | `RadoBoundedness/PositiveTransfer.lean` | `exists_dilate_without_augmented`, `lt_minColours_of_augmented` |
| Theorem 3 ($5 \le \mathrm{minColours}(1,14,-2) \le 6$) | `RadoBoundedness/FourteenLower/{ClauseReplay,Model,Replay,Bound,DyadicSix}.lean` | `not_rado_one_fourteen_neg_two`, `minColours_one_fourteen_neg_two_ge_five`, `minColours_one_fourteen_neg_two_le_six` |
| Theorem 4a (Height $\le 10^{126}$ and abc quality $> 17/5$) | `RadoBoundedness/CuspQuality.lean`, `Solution.lean` | `minColours_le_eleven_of_height_le_ten_pow_126`, `exists_abc_quality_gt_seventeen_fifths`, `minColours_le_eleven_of_abc_seventeen_fifths` |
| Theorem 4b (Pair gcd $\le 10^{24} g$) | `RadoBoundedness/PairGcdHeight.lean` | `minColours_le_eleven_of_small_pair_gcd` |
| Theorem 4c (Fourth-power-free pair gcds) | `RadoBoundedness/SharedCancellation.lean` | `minColours_le_eleven_of_fourth_power_free_pair_gcds` |
| Theorem 4d (Singleton prime exponents $\le 8$) | `RadoBoundedness/SingletonCompensation.lean`, `Solution.lean` | `minColours_le_eleven_of_ninth_power_free_singletons` |

---

## 10. References and verification note

- R. Rado, *Studien zur Kombinatorik*, Math. Z. **36** (1933), 424–470. [DOI: 10.1007/BF01188632](https://doi.org/10.1007/BF01188632)
- J. Fox and D. J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A **113** (2006), 84–100. [DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004)
- N. Golowich, *Resolving a Conjecture on Degree of Regularity of Linear Homogeneous Equations*, arXiv:1404.3384 (2014). [arXiv:1404.3384](https://arxiv.org/abs/1404.3384)
- Y. Chang, J. A. De Loera, and W. J. Wesley, *Rado Numbers and SAT Computations*, arXiv:2210.03262 (2022). [arXiv:2210.03262](https://arxiv.org/abs/2210.03262)
- B. Green, *Open Problem 21*, formalized in `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`).
- Sai Smaran S B, *Halving the Fox-Kleitman Bound: Every Non-Regular Three-Variable Linear Equation Is Avoided by Twelve Colors*, `hexagon:2612.00228v1` (December 2, 2026). [hexagon:2612.00228v1](https://hexagonmath.org/abs/2612.00228)

**Verification and disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, `RadoBoundedness.lean`, and `RadoBoundedness/` compiles sorry-free under Lean `v4.35.0` using only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for multi-kernel verification via Palomar Comparator (`comparator.json`). The proofs, certificates, and Lean formalization were developed with AI assistance under human supervision of `tomato414941` and audited across AI models; they have not undergone independent human mathematical peer review.
