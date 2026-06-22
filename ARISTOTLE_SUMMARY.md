# Summary of changes for run 1bf2581f-f775-49a3-882e-1a6aa150a916
Formalized and proved the **Cauchy–Goursat theorem for a triangle** (Goursat's lemma) in `RequestProject/Main.lean`.

**Main result** (`CauchyGoursat.triInt_eq_zero_of_differentiableOn`): if `f : ℂ → ℂ` is complex differentiable on an open set `U` that contains the closed (solid) triangle `convexHull ℝ {a, b, c}`, then the contour integral of `f` along the triangle boundary `a → b → c → a` is zero:
`triInt f a b c = 0`.

The boundary integral is defined as `triInt f a b c = segInt f a b + segInt f b c + segInt f c a`, where `segInt f z w = ∫ t in 0..1, (w - z) * f (z + t·(w - z))` is the integral of `f` over the oriented segment from `z` to `w`.

**Approach.** The proof is the classical Goursat subdivision argument, built from scratch since Mathlib does not contain the triangle version (it proves Cauchy's theorem via rectangles/Green's theorem). The development includes, all proved without `sorry`:
- properties of the segment integral: orientation reversal, a fundamental-theorem-of-calculus form for primitives, linearity, a length-based norm bound, and midpoint additivity;
- the subdivision identity expressing the triangle integral as the sum of the four medial sub-triangles (interior edges cancel), giving the factor-4 pigeonhole estimate;
- geometry of the subdivision (solid regions nest, diameters halve);
- vanishing of the triangle integral of affine functions (via a global primitive);
- construction of the nested sequence of sub-triangles, their convergence to a common point, and the final estimate using complex differentiability at that point.

**Verification.** The whole file builds successfully, contains no `sorry`, and `triInt_eq_zero_of_differentiableOn` depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.