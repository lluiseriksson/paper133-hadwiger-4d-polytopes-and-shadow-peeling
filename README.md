# Higher-Dimensional Hadwiger Covering Beyond Three Dimensions

**Author:** Lluis Eriksson  
**License:** MIT (code & formalization) / CC-BY-4.0 (manuscript)

## Overview

Following Aiger, Har-Peled, and Žužić's resolution of Hadwiger's covering conjecture in $\mathbb{R}^3$ (`arXiv:2611.32334`, November 2026), this repository establishes exact machine-checked results for $d \ge 4$ (especially $d = 4$, where $c(K) \le 16$ remains open), verified in Lean 4.36.0 (20 theorems, zero `sorry`, zero `Classical.choice`, zero external imports) and an AST-audited zero-float exact-rational verifier (16 SHA-256 certificates, 56 adversarial tests):

1. **Exact Illumination Number of the Self-Dual 4D 24-Cell ($P_{24}$, $F_4$): $c(P_{24}) = 8$:** Exhaustive Lean 4 kernel proof that the 15-regular distance-2 graph $G_2(P_{24})$ has independence number $\alpha(G_2(P_{24})) = 3$ (forcing $c(P_{24}) \ge 24/3 = 8$), matched by an explicit centrally symmetric 4-pair illumination certificate $\pm(2,0,-1,-1), \pm(0,2,-1,1), \pm(0,1,2,-1), \pm(1,0,1,2)$ illuminating all 24 vertices (and hence all of $\partial P_{24}$).
2. **Exact Continuum 8-Homothet Covering Bounds $\frac{3}{4} \le \lambda_8(P_{24}) \le \frac{8}{9}$:** Proves $\lambda_8(P_{24}) \ge 3/4$ via a one-line 4-vector LP dual identity, and proves $\lambda_8(P_{24}) \le 8/9$ unconditionally over the entire continuum $P_{24} \subset \mathbb{R}^4$ via 576 exact rational Voronoi-cell LP dual certificates (max denominator 3, verified inside Lean 4 `thm14`–`thm15`).
3. **Complete Exact Covering Classification of the Core 4D Regular Polytopes:** 5-cell $\Delta_4$ ($c=5, \lambda_5 = 4/5$), 16-cell $\beta_4$ ($c=8, \lambda_8 = 3/4$, and exact $\lambda_{2d}(\beta_d) = (d-1)/d$ for all $d \ge 2$), 24-cell $P_{24}$ ($c=8, \lambda_8 \in [3/4, 8/9]$), and 8-cell $C_4$ ($c=16$, exact closed minimum $\lambda_{16} = 1/2$ via shifts $(\pm 1/2)^4$, and strict open-interior cover at $\lambda = 2/3$ with the same centers $(\pm 1/2)^4$).
4. **Two Exact Obstructions to Extending 3D Shadow Peeling into $d \ge 4$:** (a) Exact factor-$d$ collapse of the 1-homothet $S$-diameter covering threshold from $2$ (1D arcs) to $2/d$ ($1/2$ in 4D) on the inverted $d$-simplex; and (b) Universal Measure-1 Non-Smooth Double-Shadow Obstruction proving that for *every* pair of directions $(w_1, w_2) \in S^3 \times S^3$, $\Sigma(C_4, w_1) \cap \Sigma(C_4, w_2)$ retains at least 4 complete 2-dimensional square faces (requiring $k_{\min}(d) = 1 + \lceil \log_2 d\rceil$ pairs, with $k=3$ achieved via Hadamard $H_4$ in 4D), together with the exact higher-dimensional John mean-width Wallis recurrence $(d\kappa_d)((d+1)\kappa_{d+1}) = \frac{2(d+1)}{\pi}$.

## Quick Verification

```bash
lean -DwarningAsError=true lean/HadwigerFourDim.lean
python verification/verify_hadwiger_4d.py
pytest -q tests/test_adversarial.py
```
