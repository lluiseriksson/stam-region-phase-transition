# Non-Convexity, Exact Convex Hull, Dimensional Hierarchy, and the n=3 versus n=4 Diagonal-Collapse Phase Transition for the Stam Region

Author: Lluis Eriksson

This repository contains the manuscript source and complete independent verification suite accompanying the paper *"Non-Convexity, Exact Convex Hull, Dimensional Hierarchy, and the $n=3$ versus $n=4$ Diagonal-Collapse Phase Transition for the Stam Region"*, resolving Problem 2.5 of the 2015 AIM Problem List on Entropy Power Inequalities (Madiman) and the structural questions of Madiman and Ghassemi (arXiv:1704.01177, 2017; IEEE Trans. Inform. Theory, 2019).

## Main Results

1. **Complete Convexity Dichotomy (Theorem 1.1):** For $n = 2$, $\overline{\Gamma(2)} = \Gamma_{\mathrm{FSA}}(2)$ and $\overline{\Gamma_d^{\mathrm{G}}(2)}$ are convex cones. For every $n \ge 3$ and $d \ge 1$, the regions $\Gamma_d(n)$, $\overline{\Gamma_d(n)}$, $\Gamma(n)$, and $\overline{\Gamma(n)}$ are non-convex; for every $n \ge 3$, $\overline{\Gamma_1^{\mathrm{G}}(n)} = \Gamma_{\mathrm{add}}(n)$ is convex while for every $d \ge 2$, $\Gamma_d^{\mathrm{G}}(n)$, $\overline{\Gamma_d^{\mathrm{G}}(n)}$, $\Gamma^{\mathrm{G}}(n)$, and $\overline{\Gamma^{\mathrm{G}}(n)}$ are non-convex. Explicit rational witnesses are given in $\Gamma_2^{\mathrm{G}}(3)$, $\Gamma_d^{\mathrm{G}}(3)$ for all $d \ge 2$, and smooth one-dimensional Gaussian mixtures in $\Gamma_1(3)$.
2. **Exact Convex Hull for $n = 3$ (Theorem 1.2):** $\operatorname{conv}(\overline{\Gamma_{\mathrm{diag}}^{\mathrm{G}}(3)}) = \operatorname{conv}(\overline{\Gamma^{\mathrm{G}}(3)}) = \operatorname{conv}(\overline{\Gamma(3)}) = \Gamma_{\mathrm{TFSA}}(3) \subsetneq \Gamma_{\mathrm{FSA}}(3)$, with a constructive 10-ray V-representation into the $\{0,1\}$ extreme rays of $\Gamma_{\mathrm{TFSA}}(3)$. Every valid linear inequality on $\Gamma(3)$ or $\Gamma^{\mathrm{G}}(3)$ is a nonnegative linear combination of the ten defining facet inequalities of $\Gamma_{\mathrm{TFSA}}(3)$.
3. **Exact Diagonal Collapse for $n = 3$ (Theorem 1.3 & Corollary 1.4):** $\overline{\Gamma^{\mathrm{G}}(3)} = \overline{\Gamma_{\mathrm{diag}}^{\mathrm{G}}(3)} = \overline{\operatorname{log\text{-}conv}}(\Gamma_{\mathrm{add}}(3))$, proved via congruence normalization, positive-submodularity coercivity, a self-contained real Halmos two-projections reduction to $1\times 1$ and $2\times 2$ blocks, and Bloch-ball triangle elimination. Corollaries include the sharp determinantal inequality $\det(A+B+C)^3\det(A)\det(B)\det(C) \le (3/4)^{3d}\det(A+B)^2\det(A+C)^2\det(B+C)^2$, the exact symmetric slice $[3r/2, 3r^2/4]$ for $r \ge 2$, a five-tier strict containment chain inside $\Gamma_{\mathrm{FSA}}(3)$, and the inclusion of all independent symmetric $\alpha$-stable triples in $\overline{\Gamma^{\mathrm{G}}(3)}$.
4. **Strict Dimensional Hierarchy (Theorem 1.5):** While $\overline{\Gamma_d^{\mathrm{G}}(2)}$ stabilizes at $d = 2$, for every $n \ge 3$ the finite-dimensional Gaussian Stam regions never stabilize ($\overline{\Gamma_{\mathrm{diag},d+1}^{\mathrm{G}}(n)} \not\subseteq \overline{\Gamma_d^{\mathrm{G}}(n)}$ for every $d \ge 1$ via the sharp boundary obstruction $\sqrt{u_{12}u_{13}} \le 2^{-1/d} u_{123}$ when $u_1 = 0$) and form a strictly increasing infinite divisibility chain $\overline{\Gamma_d^{\mathrm{G}}(n)} \subsetneq \overline{\Gamma_{kd}^{\mathrm{G}}(n)}$ ($k \ge 2$) with $\bigcup_{d=1}^\infty \overline{\Gamma_d^{\mathrm{G}}(n)} \subsetneq \overline{\Gamma^{\mathrm{G}}(n)}$.
5. **Breakdown of Diagonal Collapse at $n \ge 4$ (Theorem 1.6):** For every $n \ge 4$, diagonal collapse fails already in dimension $d = 2$, in the precise sense that $\Gamma_2^{\mathrm{G}}(n) \not\subseteq \overline{\Gamma_{\mathrm{diag}}^{\mathrm{G}}(n)}$, $\overline{\Gamma_{\mathrm{diag},2}^{\mathrm{G}}(n)} \subsetneq \overline{\Gamma_2^{\mathrm{G}}(n)}$, and $\overline{\Gamma_{\mathrm{diag}}^{\mathrm{G}}(n)} \subsetneq \overline{\Gamma^{\mathrm{G}}(n)}$, proved by elementary four-variable polynomial identities and an explicit rational functional separating four equispaced $2\times 2$ covariance matrices (both rank-one and strictly positive interior perturbations at $\varepsilon = 1/1000$) from $\overline{\Gamma_{\mathrm{diag}}^{\mathrm{G}}(4)}$.

## Repository Layout

- `paper/main.tex`: Complete self-contained LaTeX manuscript.
- `verify/verify_zero_float.py`: Zero-float exact rational and integer certificate suite with an internal AST gate enforcing zero float literals, zero float calls, and zero floating-point imports.
- `verify/hp_check.py`: Independent 50-digit `mpmath` high-precision verification of all determinants, Fano tail bounds, limits, and separation ratios.
- `verify/test_adversarial.py`: Adversarial `pytest` suite (10 tests) including deterministic negative controls and randomized sanity checks.
- `lean/StamRegion.lean` and `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization of 20 core algebraic, combinatorial, and exact arithmetic theorems with zero `sorry`, zero `admit`, zero `native_decide`, and axioms restricted to `propext` and `Quot.sound`.

## Reproduction

```bash
# 1. Exact rational zero-float verification
python3 verify/verify_zero_float.py

# 2. 50-digit high-precision verification
python3 verify/hp_check.py

# 3. Adversarial pytest suite
pytest -W error verify/test_adversarial.py

# 4. Pure-Init Lean 4.36.0 build and axiom audit
cd lean
lake build StamRegion
lake env lean -DwarningAsError=true AuditAxioms.lean
```

## License

MIT License. See `LICENSE`.
