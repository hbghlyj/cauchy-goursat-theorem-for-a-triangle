import Mathlib

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Topology

open Complex MeasureTheory Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace CauchyGoursat

/-!
# Cauchy–Goursat theorem for a triangle (Goursat's lemma)

If `f` is complex differentiable on an open set `U` containing the closed (solid) triangle
with vertices `a, b, c`, then the contour integral of `f` along the boundary of the triangle
`a → b → c → a` vanishes.

The proof is the classical subdivision argument of Goursat.
-/

/-- The contour integral of `f` along the oriented segment from `z` to `w`,
parametrised by `t ↦ z + t (w - z)`. -/
noncomputable def segInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, (w - z) * f (z + (t : ℂ) * (w - z))

/-- The contour integral of `f` along the boundary of the triangle `a → b → c → a`. -/
noncomputable def triInt (f : ℂ → ℂ) (a b c : ℂ) : ℂ :=
  segInt f a b + segInt f b c + segInt f c a

/-- Triangle integral applied to a triple. -/
noncomputable def triIntT (f : ℂ → ℂ) (t : ℂ × ℂ × ℂ) : ℂ :=
  triInt f t.1 t.2.1 t.2.2

/-- The "diameter" of a triangle: the largest of its three side lengths. -/
noncomputable def triDiam (t : ℂ × ℂ × ℂ) : ℝ :=
  max (max (dist t.1 t.2.1) (dist t.2.1 t.2.2)) (dist t.2.2 t.1)

/-- The solid triangle (convex hull of the three vertices). -/
noncomputable def solid (t : ℂ × ℂ × ℂ) : Set ℂ :=
  convexHull ℝ {t.1, t.2.1, t.2.2}

/-- The four sub-triangles obtained by joining the midpoints of the sides. -/
noncomputable def subTris (t : ℂ × ℂ × ℂ) : List (ℂ × ℂ × ℂ) :=
  let a := t.1; let b := t.2.1; let c := t.2.2
  let p := midpoint ℝ a b; let q := midpoint ℝ b c; let r := midpoint ℝ c a
  [(a, p, r), (p, b, q), (r, q, c), (p, q, r)]

/-! ## Basic properties of the segment integral -/

/-
Reversing the orientation of a segment negates the integral.
-/
lemma segInt_swap (f : ℂ → ℂ) (z w : ℂ) : segInt f w z = - segInt f z w := by
  unfold segInt;
  rw [ ← intervalIntegral.integral_neg ];
  convert intervalIntegral.integral_comp_sub_left _ 1 using 3 <;> push_cast <;> ring

/-
Continuity of the integrand of `segInt` along a segment.
-/
lemma segInt_integrand_continuous {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f (segment ℝ z w)) :
    IntervalIntegrable (fun t : ℝ => (w - z) * f (z + (t : ℂ) * (w - z))) volume 0 1 := by
  apply_rules [ ContinuousOn.intervalIntegrable ];
  refine' ContinuousOn.mul continuousOn_const <| hf.comp ( Continuous.continuousOn _ ) _;
  · fun_prop;
  · norm_num [ segment_eq_image ];
    exact fun x hx => ⟨ x, hx, by ring ⟩

/-
If `F` is a primitive of `f` along the segment from `z` to `w`, then the segment
integral equals `F w - F z`.
-/
lemma segInt_eq_sub_of_hasDerivAt (F f : ℂ → ℂ) (z w : ℂ)
    (hF : ∀ p ∈ segment ℝ z w, HasDerivAt F (f p) p)
    (hf : ContinuousOn f (segment ℝ z w)) :
    segInt f z w = F w - F z := by
  by_contra h_contra;
  -- Let `γ : ℝ → ℂ`, `γ t = z + (t:ℂ)*(w-z)`. Then `HasDerivAt γ (w-z) t` for every `t`.
  set γ : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
  have hγ : ∀ t, HasDerivAt γ (w - z) t := by
    intro t; convert HasDerivAt.const_add _ ( HasDerivAt.mul ( hasDerivAt_id t |> HasDerivAt.ofReal_comp ) ( hasDerivAt_const _ _ ) ) using 1; norm_num;
  -- By the chain rule `HasDerivAt.comp`, `HasDerivAt (F ∘ γ) (f (γ t) * (w - z)) t`, and `f (γ t) * (w-z) = (w-z) * f (γ t)` by `mul_comm`.
  have h_chain : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (F ∘ γ) ((w - z) * f (γ t)) t := by
    intro t ht; convert HasDerivAt.comp t ( hF _ _ ) ( hγ t ) using 1; ring;
    rw [ segment_eq_image ];
    exact ⟨ t, ht, by simpa [ γ ] using by ring ⟩;
  -- Apply `intervalIntegral.integral_eq_sub_of_hasDerivAt` to get `segInt f z w = (F∘γ) 1 - (F∘γ) 0 = F w - F z` (since `γ 1 = w`, `γ 0 = z`).
  have h_integral : ∫ t in (0 : ℝ)..1, (w - z) * f (γ t) = (F ∘ γ) 1 - (F ∘ γ) 0 := by
    rw [ intervalIntegral.integral_eq_sub_of_hasDerivAt ];
    · aesop;
    · apply_rules [ ContinuousOn.intervalIntegrable ];
      refine' ContinuousOn.mul continuousOn_const ( hf.comp _ _ );
      · exact continuousOn_of_forall_continuousAt fun t ht => HasDerivAt.continuousAt ( hγ t );
      · intro t ht; simp_all +decide [ segment_eq_image ];
        exact ⟨ t, ht, by ring ⟩;
  exact h_contra <| h_integral.trans <| by aesop;

/-
Linearity of the segment integral in the integrand (difference form).
-/
lemma segInt_sub {f g : ℂ → ℂ} (z w : ℂ)
    (hf : ContinuousOn f (segment ℝ z w)) (hg : ContinuousOn g (segment ℝ z w)) :
    segInt (fun x => f x - g x) z w = segInt f z w - segInt g z w := by
  convert intervalIntegral.integral_sub _ _ using 2 <;> norm_cast;
  · exact intervalIntegral.integral_congr fun x _ => by ring;
  · convert segInt_integrand_continuous hf using 1;
  · convert segInt_integrand_continuous hg using 1

/-
Bound on the segment integral by the length of the segment times a uniform bound.
-/
lemma segInt_norm_le {f : ℂ → ℂ} {z w : ℂ} {M : ℝ}
    (hM : ∀ p ∈ segment ℝ z w, ‖f p‖ ≤ M) :
    ‖segInt f z w‖ ≤ dist w z * M := by
  refine' le_trans ( intervalIntegral.norm_integral_le_of_norm_le_const _ ) _;
  exact ‖w - z‖ * M;
  · simp_all +decide [ segment_eq_image ];
    exact fun x hx₁ hx₂ => mul_le_mul_of_nonneg_left ( hM _ x hx₁.le hx₂ ( by ring ) ) ( norm_nonneg _ );
  · norm_num [ dist_eq_norm ]

/-
Midpoint additivity: splitting a segment at its midpoint.
-/
lemma segInt_midpoint_add {f : ℂ → ℂ} (z w : ℂ)
    (hf : ContinuousOn f (segment ℝ z w)) :
    segInt f z (midpoint ℝ z w) + segInt f (midpoint ℝ z w) w = segInt f z w := by
  unfold segInt;
  convert intervalIntegral.integral_add_adjacent_intervals _ _ using 1;
  case convert_5 => exact 1 / 2;
  · congr! 1;
    · convert intervalIntegral.integral_comp_div _ two_ne_zero using 3 <;> norm_num [ midpoint_eq_smul_add ] ; ring;
      rotate_right;
      use fun x => ( w - z ) * f ( z + x * ( w - z ) ) / 2;
      · push_cast; ring;
      · norm_num [ mul_div_cancel₀, ← intervalIntegral.integral_const_mul ];
    · convert intervalIntegral.integral_comp_div _ two_ne_zero using 3 <;> norm_num [ midpoint_eq_smul_add ] ; ring;
      rotate_right;
      use fun x => ( w - z ) * f ( z + ( x + 1 / 2 ) * ( w - z ) ) / 2;
      · push_cast; ring;
      · norm_num [ mul_div_cancel₀, ← intervalIntegral.integral_const_mul ];
        convert intervalIntegral.integral_comp_sub_right _ ( 1 / 2 ) using 2 <;> norm_num;
  · apply_rules [ ContinuousOn.intervalIntegrable ];
    refine' ContinuousOn.mul continuousOn_const ( hf.comp ( Continuous.continuousOn ( by continuity ) ) fun x hx => _ );
    rw [ segment_eq_image ];
    exact ⟨ x, ⟨ by norm_num at hx; linarith, by norm_num at hx; linarith ⟩, by simpa using by ring ⟩;
  · apply_rules [ ContinuousOn.intervalIntegrable ];
    refine' ContinuousOn.mul continuousOn_const ( hf.comp _ _ );
    · fun_prop;
    · intro t ht; simp +decide [ segment_eq_image ] ;
      exact ⟨ t, ⟨ by norm_num at ht; linarith, by norm_num at ht; linarith ⟩, by ring ⟩

/-! ## Triangle integral of functions with a global primitive -/

/-
If `f` has a global primitive `F` (and is continuous), its triangle integral vanishes.
-/
lemma triInt_of_primitive {F f : ℂ → ℂ} (a b c : ℂ)
    (hF : ∀ p, HasDerivAt F (f p) p) (hf : Continuous f) :
    triInt f a b c = 0 := by
  unfold triInt;
  rw [ segInt_eq_sub_of_hasDerivAt, segInt_eq_sub_of_hasDerivAt, segInt_eq_sub_of_hasDerivAt ];
  rotate_left;
  exacts [ F, fun p hp => hF p, hf.continuousOn, F, fun p hp => hF p, hf.continuousOn, F, fun p hp => hF p, hf.continuousOn, by ring ]

/-
The triangle integral of an affine function vanishes.
-/
lemma triInt_affine (u v a b c : ℂ) :
    triInt (fun z => u + v * z) a b c = 0 := by
  have h_primitive : ∀ p : ℂ, HasDerivAt (fun z => u * z + v * z^2 / 2) (u + v * p) p := by
    intro p; convert HasDerivAt.add ( HasDerivAt.const_mul u ( hasDerivAt_id p ) ) ( HasDerivAt.div_const ( HasDerivAt.const_mul v ( hasDerivAt_pow 2 p ) ) 2 ) using 1; ring;
  convert triInt_of_primitive a b c h_primitive ( show Continuous fun z => u + v * z from continuous_const.add ( continuous_const.mul continuous_id' ) ) using 1

/-! ## Geometry of the subdivision -/

/-
Each vertex of the original triangle, and each midpoint, lies in the solid triangle.
-/
lemma vertices_mem_solid (t : ℂ × ℂ × ℂ) :
    t.1 ∈ solid t ∧ t.2.1 ∈ solid t ∧ t.2.2 ∈ solid t := by
  exact ⟨ subset_convexHull ℝ _ <| by simp +decide, subset_convexHull ℝ _ <| by simp +decide, subset_convexHull ℝ _ <| by simp +decide ⟩

/-
Any two points of the solid triangle are within `triDiam` of each other.
-/
lemma dist_le_triDiam_of_mem_solid {t : ℂ × ℂ × ℂ} {x y : ℂ}
    (hx : x ∈ solid t) (hy : y ∈ solid t) : dist x y ≤ triDiam t := by
  convert Metric.dist_le_diam_of_mem _ _ _;
  rw [ convexHull_diam ];
  any_goals exact { t.1, t.2.1, t.2.2 };
  · refine' le_antisymm _ _;
    · refine' max_le _ _;
      · refine' max_le _ _; all_goals exact Metric.dist_le_diam_of_mem ( by exact Set.Finite.isBounded <| Set.toFinite _ ) ( by norm_num ) ( by norm_num );
      · refine' Metric.dist_le_diam_of_mem _ _ _ <;> norm_num;
    · refine' Metric.diam_le_of_forall_dist_le _ _;
      · exact le_max_of_le_left ( le_max_of_le_left ( dist_nonneg ) );
      · simp +decide [ triDiam ];
        simp +decide [ dist_comm ];
  · refine' isBounded_iff_forall_norm_le.mpr _;
    exact IsCompact.exists_bound_of_continuousOn ( show IsCompact ( convexHull ℝ { t.1, t.2.1, t.2.2 } ) from ( Set.Finite.isCompact_convexHull <| Set.toFinite _ ) ) continuousOn_id;
  · exact hx;
  · exact hy

/-
Each side of the original triangle lies in the solid triangle.
-/
lemma segment_subset_solid (t : ℂ × ℂ × ℂ) :
    segment ℝ t.1 t.2.1 ⊆ solid t ∧ segment ℝ t.2.1 t.2.2 ⊆ solid t ∧
      segment ℝ t.2.2 t.1 ⊆ solid t := by
  refine' ⟨ _, _, _ ⟩;
  · exact convex_convexHull ℝ _ |> fun h => h.segment_subset ( vertices_mem_solid t |>.1 ) ( vertices_mem_solid t |>.2.1 );
  · refine' segment_subset_convexHull _ _;
    · norm_num;
    · grind;
  · exact convex_convexHull ℝ _ |> fun h => h.segment_subset ( vertices_mem_solid t |>.2.2 ) ( vertices_mem_solid t |>.1 )

/-
A sub-triangle's solid region is contained in the parent's solid region.
-/
lemma subTris_solid_subset {t s : ℂ × ℂ × ℂ} (hs : s ∈ subTris t) :
    solid s ⊆ solid t := by
  refine' convexHull_min _ _;
  · simp_all +decide [ Set.insert_subset_iff, subTris ];
    rcases hs with ( rfl | rfl | rfl | rfl ) <;> simp_all +decide [ vertices_mem_solid, segment_subset_solid ];
    · exact ⟨ segment_subset_solid t |>.1 ( midpoint_mem_segment _ _ ), segment_subset_solid t |>.2.2 ( midpoint_mem_segment _ _ ) ⟩;
    · exact ⟨ segment_subset_solid t |>.1 ( midpoint_mem_segment _ _ ), segment_subset_solid t |>.2.1 ( midpoint_mem_segment _ _ ) ⟩;
    · constructor;
      · exact convex_convexHull ℝ _ |> fun h => h.segment_subset ( vertices_mem_solid t |>.2.2 ) ( vertices_mem_solid t |>.1 ) ( midpoint_mem_segment _ _ );
      · exact segment_subset_solid t |>.2.1 ( midpoint_mem_segment _ _ );
    · exact ⟨ segment_subset_solid t |>.1 ( midpoint_mem_segment _ _ ), segment_subset_solid t |>.2.1 ( midpoint_mem_segment _ _ ), segment_subset_solid t |>.2.2 ( midpoint_mem_segment _ _ ) ⟩;
  · exact convex_convexHull ℝ _

/-
The diameter of a sub-triangle is at most half that of the parent.
-/
lemma subTris_triDiam {t s : ℂ × ℂ × ℂ} (hs : s ∈ subTris t) :
    triDiam s ≤ triDiam t / 2 := by
  refine' max_le _ _;
  · refine' max_le _ _ <;> unfold subTris at hs <;> simp_all +decide;
    · unfold triDiam; rcases hs with ( rfl | rfl | rfl | rfl ) <;> norm_num [ dist_eq_norm, midpoint_eq_smul_add ] ; ring_nf ;
      · rw [ show t.1 * ( 1 / 2 ) + t.2.1 * ( -1 / 2 ) = ( t.1 - t.2.1 ) / 2 by ring ] ; norm_num [ norm_div ] ; ring_nf ; norm_num;
      · rw [ show ( 1 / 2 : ℂ ) * t.1 + ( 1 / 2 : ℂ ) * t.2.1 - t.2.1 = ( 1 / 2 : ℂ ) * ( t.1 - t.2.1 ) by ring ] ; norm_num ; ring_nf ; norm_num;
      · ring_nf;
        rw [ show t.1 * ( 1 / 2 ) + t.2.1 * ( -1 / 2 ) = ( t.1 - t.2.1 ) / 2 by ring ] ; norm_num ; ring_nf ; norm_num;
      · rw [ show ( 1 / 2 : ℂ ) * t.1 + ( 1 / 2 : ℂ ) * t.2.1 - ( ( 1 / 2 : ℂ ) * t.2.1 + ( 1 / 2 : ℂ ) * t.2.2 ) = ( 1 / 2 : ℂ ) * ( t.1 - t.2.2 ) by ring ] ; norm_num ; ring_nf ; norm_num;
        norm_num [ neg_add_eq_sub, norm_sub_rev ];
    · rcases hs with ( rfl | rfl | rfl | rfl ) <;> norm_num [ dist_eq_norm, midpoint_eq_smul_add ];
      · ring_nf;
        norm_num [ ← sub_eq_add_neg, triDiam ];
        norm_num [ ← sub_mul, dist_eq_norm ];
      · ring_nf;
        norm_num [ ← sub_eq_add_neg, triDiam ];
        norm_num [ ← sub_mul, dist_eq_norm ];
      · rw [ show ( 1 / 2 : ℂ ) * t.2.1 + ( 1 / 2 : ℂ ) * t.2.2 - t.2.2 = ( 1 / 2 : ℂ ) * ( t.2.1 - t.2.2 ) by ring ] ; norm_num [ norm_mul ];
        linarith [ show ‖t.2.1 - t.2.2‖ ≤ triDiam t from le_max_of_le_left ( le_max_right _ _ ) ];
      · rw [ show ( 1 / 2 : ℂ ) * t.2.1 + 1 / 2 * t.2.2 - ( 1 / 2 * t.2.2 + 1 / 2 * t.1 ) = ( 1 / 2 : ℂ ) * ( t.2.1 - t.1 ) by ring ] ; norm_num [ norm_mul ];
        unfold triDiam; norm_num [ dist_eq_norm' ] ; ring_nf; norm_num;
  · unfold subTris at hs;
    simp +zetaDelta at *;
    rcases hs with ( rfl | rfl | rfl | rfl ) <;> norm_num [ dist_eq_norm, midpoint_eq_smul_add ];
    · rw [ show ( 1 / 2 * t.2.2 + 1 / 2 * t.1 - t.1 : ℂ ) = ( 1 / 2 : ℂ ) * ( t.2.2 - t.1 ) by ring, norm_mul ] ; norm_num;
      unfold triDiam; norm_num [ dist_eq_norm ] ; ring_nf; norm_num;
    · rw [ show ( 1 / 2 * t.2.1 + 1 / 2 * t.2.2 - ( 1 / 2 * t.1 + 1 / 2 * t.2.1 ) ) = ( 1 / 2 : ℂ ) * ( t.2.2 - t.1 ) by ring ] ; norm_num [ norm_mul ];
      linarith [ show ‖t.2.2 - t.1‖ ≤ triDiam t from le_max_of_le_right le_rfl ];
    · ring_nf;
      rw [ show t.2.2 * ( 1 / 2 ) + t.1 * ( -1 / 2 ) = ( t.2.2 - t.1 ) * ( 1 / 2 ) by ring, norm_mul ] ; norm_num;
      exact le_max_of_le_right le_rfl;
    · norm_num [ Complex.norm_def, Complex.normSq ] ; ring_nf ; norm_num;
      rw [ Real.sqrt_le_left ] <;> norm_num [ triDiam ];
      norm_num [ dist_eq_norm, Complex.normSq, Complex.norm_def ];
      rw [ mul_pow, max_def, max_def ] ; split_ifs <;> nlinarith [ Real.sqrt_nonneg ( ( t.1.re - t.2.1.re ) * ( t.1.re - t.2.1.re ) + ( t.1.im - t.2.1.im ) * ( t.1.im - t.2.1.im ) ), Real.sqrt_nonneg ( ( t.2.1.re - t.2.2.re ) * ( t.2.1.re - t.2.2.re ) + ( t.2.1.im - t.2.2.im ) * ( t.2.1.im - t.2.2.im ) ), Real.sqrt_nonneg ( ( t.2.2.re - t.1.re ) * ( t.2.2.re - t.1.re ) + ( t.2.2.im - t.1.im ) * ( t.2.2.im - t.1.im ) ), Real.mul_self_sqrt ( add_nonneg ( mul_self_nonneg ( t.1.re - t.2.1.re ) ) ( mul_self_nonneg ( t.1.im - t.2.1.im ) ) ), Real.mul_self_sqrt ( add_nonneg ( mul_self_nonneg ( t.2.1.re - t.2.2.re ) ) ( mul_self_nonneg ( t.2.1.im - t.2.2.im ) ) ), Real.mul_self_sqrt ( add_nonneg ( mul_self_nonneg ( t.2.2.re - t.1.re ) ) ( mul_self_nonneg ( t.2.2.im - t.1.im ) ) ) ]

/-
The subdivision identity: the triangle integral is the sum of the four sub-triangle
integrals (interior edges cancel).
-/
lemma triInt_subdiv {f : ℂ → ℂ} (t : ℂ × ℂ × ℂ)
    (hf : ContinuousOn f (solid t)) :
    triIntT f t = ((subTris t).map (triIntT f)).sum := by
  unfold triIntT subTris; norm_num [ triInt ] ; ring;
  -- By the properties of integrals, we can split the integral over a segment into the sum of integrals over subsegments.
  have h_split : ∀ (z w : ℂ), ContinuousOn f (segment ℝ z w) → segInt f z w = segInt f z (midpoint ℝ z w) + segInt f (midpoint ℝ z w) w := by
    exact fun z w hw => Eq.symm ( segInt_midpoint_add z w hw );
  rw [ h_split t.1 t.2.1, h_split t.2.1 t.2.2, h_split t.2.2 t.1 ];
  · grind +suggestions;
  · exact hf.mono ( segment_subset_solid t |>.2.2 );
  · exact hf.mono ( segment_subset_solid t |>.2.1 );
  · exact hf.mono ( segment_subset_solid t |>.1 )

/-! ## Bound on the triangle integral -/

/-
If `‖f‖ ≤ M` on the solid triangle, the triangle integral is bounded by `3 · triDiam · M`.
-/
lemma triIntT_norm_le {f : ℂ → ℂ} {t : ℂ × ℂ × ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ solid t, ‖f p‖ ≤ M) :
    ‖triIntT f t‖ ≤ 3 * triDiam t * M := by
  -- Apply the triangle inequality to the sum of the segment integrals.
  have h_triangle : ‖triIntT f t‖ ≤ ‖segInt f t.1 t.2.1‖ + ‖segInt f t.2.1 t.2.2‖ + ‖segInt f t.2.2 t.1‖ := by
    exact le_trans ( norm_add₃_le .. ) ( by norm_num );
  -- By the properties of the segment integrals, we can bound each term in the sum.
  have h_segment_bound : ∀ z w : ℂ, z ∈ solid t ∧ w ∈ solid t → ‖segInt f z w‖ ≤ dist w z * M := by
    intros z w hzw
    apply segInt_norm_le
    intro p hp
    exact hM p (by
    exact convex_convexHull ℝ _ |> fun h => h.segment_subset hzw.1 hzw.2 hp);
  refine le_trans h_triangle <| le_trans ( add_le_add_three ( h_segment_bound _ _ ?_ ) ( h_segment_bound _ _ ?_ ) ( h_segment_bound _ _ ?_ ) ) ?_ <;> norm_num [ dist_comm, vertices_mem_solid ];
  unfold triDiam; rw [ ← add_mul, ← add_mul ] ; gcongr ;
  rw [ dist_comm t.2.2 t.1 ] ; cases max_cases ( max ( dist t.1 t.2.1 ) ( dist t.2.1 t.2.2 ) ) ( dist t.1 t.2.2 ) <;> cases max_cases ( dist t.1 t.2.1 ) ( dist t.2.1 t.2.2 ) <;> linarith;

/-! ## The selection step and the nested sequence -/

/-
There is a sub-triangle whose triangle integral has maximal norm.
-/
lemma exists_max_subTri (f : ℂ → ℂ) (t : ℂ × ℂ × ℂ) :
    ∃ s ∈ subTris t, ∀ s' ∈ subTris t, ‖triIntT f s'‖ ≤ ‖triIntT f s‖ := by
  obtain ⟨s, hs⟩ : ∃ s ∈ ({(t.1, midpoint ℝ t.1 t.2.1, midpoint ℝ t.2.2 t.1), (midpoint ℝ t.1 t.2.1, t.2.1, midpoint ℝ t.2.1 t.2.2), (midpoint ℝ t.2.2 t.1, midpoint ℝ t.2.1 t.2.2, t.2.2), (midpoint ℝ t.1 t.2.1, midpoint ℝ t.2.1 t.2.2, midpoint ℝ t.2.2 t.1)} : Finset (ℂ × ℂ × ℂ)), ∀ s' ∈ ({(t.1, midpoint ℝ t.1 t.2.1, midpoint ℝ t.2.2 t.1), (midpoint ℝ t.1 t.2.1, t.2.1, midpoint ℝ t.2.1 t.2.2), (midpoint ℝ t.2.2 t.1, midpoint ℝ t.2.1 t.2.2, t.2.2), (midpoint ℝ t.1 t.2.1, midpoint ℝ t.2.1 t.2.2, midpoint ℝ t.2.2 t.1)} : Finset (ℂ × ℂ × ℂ)), ‖triIntT f s'‖ ≤ ‖triIntT f s‖ := by
    exact Finset.exists_max_image _ _ ⟨ _, Finset.mem_insert_self _ _ ⟩;
  unfold subTris; aesop;

/-- The chosen sub-triangle at each step. -/
noncomputable def pickMax (f : ℂ → ℂ) (t : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (exists_max_subTri f t).choose

lemma pickMax_mem (f : ℂ → ℂ) (t : ℂ × ℂ × ℂ) : pickMax f t ∈ subTris t :=
  (exists_max_subTri f t).choose_spec.1

lemma pickMax_max (f : ℂ → ℂ) (t : ℂ × ℂ × ℂ) :
    ∀ s' ∈ subTris t, ‖triIntT f s'‖ ≤ ‖triIntT f (pickMax f t)‖ :=
  (exists_max_subTri f t).choose_spec.2

/-
The chosen sub-triangle carries at least a quarter of the parent's triangle integral.
-/
lemma pickMax_quarter {f : ℂ → ℂ} (t : ℂ × ℂ × ℂ)
    (hf : ContinuousOn f (solid t)) :
    ‖triIntT f t‖ ≤ 4 * ‖triIntT f (pickMax f t)‖ := by
  rw [ triInt_subdiv t hf ];
  convert norm_sum_le _ _ |> le_trans <| Finset.sum_le_sum fun i _ => ?_ using 1;
  rotate_left;
  rotate_left;
  exact ℂ;
  exact inferInstance;
  exact fun i => triIntT f ( List.get ( subTris t ) i );
  exact fun _ => ‖triIntT f ( pickMax f t )‖;
  exact Finset.univ;
  · exact pickMax_max f t _ ( by simp );
  · congr! 1;
  · norm_num;
    exact Or.inl rfl

/-- The nested sequence of triangles. -/
noncomputable def triSeq (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) : ℕ → ℂ × ℂ × ℂ :=
  fun n => (pickMax f)^[n] t0

lemma triSeq_zero (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) : triSeq f t0 0 = t0 := rfl

lemma triSeq_succ (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) (n : ℕ) :
    triSeq f t0 (n + 1) = pickMax f (triSeq f t0 n) := by
  simp [triSeq, Function.iterate_succ_apply']

/-! ## Properties of the nested sequence -/

lemma triDiam_nonneg (t : ℂ × ℂ × ℂ) : 0 ≤ triDiam t := by
  exact le_max_of_le_left ( le_max_of_le_left dist_nonneg )

/-
Each triangle in the sequence has its solid region inside the previous one.
-/
lemma triSeq_solid_subset (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) (n : ℕ) :
    solid (triSeq f t0 n) ⊆ solid t0 := by
      induction' n with n ih;
      · rfl;
      · exact Set.Subset.trans ( subTris_solid_subset <| by simpa only [ triSeq_succ ] using pickMax_mem f ( triSeq f t0 n ) ) ih

/-
The solid regions are nested (antitone in the index).
-/
lemma triSeq_solid_mono (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) {n m : ℕ} (h : n ≤ m) :
    solid (triSeq f t0 m) ⊆ solid (triSeq f t0 n) := by
      induction h <;> simp_all +decide [ Function.iterate_succ_apply', triSeq ];
      exact Set.Subset.trans ( subTris_solid_subset ( pickMax_mem _ _ ) ) ‹_›

/-
The diameters shrink geometrically.
-/
lemma triSeq_triDiam (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) (n : ℕ) :
    triDiam (triSeq f t0 n) ≤ triDiam t0 / 2 ^ n := by
      induction' n with n ih;
      · norm_num [ triSeq ];
      · -- By definition of `pickMax`, we have `triDiam (triSeq f t0 (n + 1)) ≤ triDiam (triSeq f t0 n) / 2`.
        have h_pickMax : triDiam (triSeq f t0 (n + 1)) ≤ triDiam (triSeq f t0 n) / 2 := by
          exact subTris_triDiam ( by simpa only [ triSeq_succ ] using pickMax_mem f ( triSeq f t0 n ) );
        convert h_pickMax.trans ( div_le_div_of_nonneg_right ih zero_le_two ) using 1 ; ring

/-
The triangle integral of `t0` is controlled by that of the `n`-th triangle.
-/
lemma triSeq_norm_ge {f : ℂ → ℂ} {t0 : ℂ × ℂ × ℂ} (hf : ContinuousOn f (solid t0)) (n : ℕ) :
    ‖triIntT f t0‖ ≤ 4 ^ n * ‖triIntT f (triSeq f t0 n)‖ := by
      induction' n with n ih;
      · norm_num [ triSeq_zero ];
      · have h_sub := pickMax_quarter ( triSeq f t0 n ) ( hf.mono ( triSeq_solid_subset f t0 n ) );
        convert le_trans ih ( mul_le_mul_of_nonneg_left h_sub <| by positivity ) using 1 ; rw [ pow_succ' ] ; ring!;
        rw [ add_comm, triSeq_succ ]

/-
Subtracting an affine function does not change the triangle integral.
-/
lemma triIntT_sub_affine {f : ℂ → ℂ} {s : ℂ × ℂ × ℂ} (u v : ℂ)
    (hf : ContinuousOn f (solid s)) :
    triIntT (fun z => f z - (u + v * z)) s = triIntT f s := by
      unfold triIntT triInt;
      rw [ segInt_sub, segInt_sub, segInt_sub ];
      any_goals apply_rules [ ContinuousOn.add, ContinuousOn.mul, continuousOn_const, continuousOn_id ];
      · have := triInt_affine u v s.1 s.2.1 s.2.2; simp_all +decide [ triInt ] ;
        linear_combination -this;
      · exact hf.mono ( segment_subset_solid s |>.2.2 );
      · exact hf.mono ( segment_subset_solid s |>.2.1 );
      · exact hf.mono ( segment_subset_solid s |>.1 )

/-
The nested triangles converge to a common point.
-/
lemma exists_limit_point (f : ℂ → ℂ) (t0 : ℂ × ℂ × ℂ) :
    ∃ z0, ∀ n, z0 ∈ solid (triSeq f t0 n) := by
      -- By the properties of the nested triangles, there exists a point `z0` in the intersection of all `solid (triSeq f t0 n)`.
      have h_compact : IsCompact (⋂ n, solid (triSeq f t0 n)) := by
        refine' IsCompact.of_isClosed_subset ( show IsCompact ( solid t0 ) from ?_ ) ?_ ?_;
        · exact Set.Finite.isCompact_convexHull ( Set.toFinite _ );
        · refine' isClosed_iInter fun n => _;
          exact IsCompact.isClosed ( Set.Finite.isCompact_convexHull <| Set.toFinite _ );
        · exact Set.iInter_subset_of_subset 0 ( triSeq_solid_subset f t0 0 );
      have h_nonempty : (⋂ n, solid (triSeq f t0 n)).Nonempty := by
        apply_rules [ IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed, h_compact ];
        · exact fun n => triSeq_solid_mono f t0 ( Nat.le_succ _ );
        · exact fun n => ⟨ _, vertices_mem_solid _ |>.1 ⟩;
        · exact Set.Finite.isCompact_convexHull ( Set.toFinite _ );
        · intro n
          have h_finite : Set.Finite ({(triSeq f t0 n).1, (triSeq f t0 n).2.1, (triSeq f t0 n).2.2} : Set ℂ) := by
            exact Set.toFinite _
          exact h_finite.isCompact_convexHull.isClosed;
      exact ⟨ h_nonempty.some, fun n => Set.mem_iInter.mp h_nonempty.choose_spec n ⟩

/-! ## Main theorem -/

/-
**Cauchy–Goursat theorem for a triangle.**
If `f` is complex differentiable on an open set `U` containing the solid triangle with
vertices `a, b, c`, then the contour integral of `f` along the boundary `a → b → c → a`
vanishes.
-/
theorem triInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {a b c : ℂ} (hsub : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    triInt f a b c = 0 := by
  -- By the properties of the nested triangles and the Cauchy integral theorem, we can show that the triangle integral tends to zero as the number of subdivisions increases.
  have h_zero : ∀ ε > 0, ‖triIntT f (a, b, c)‖ ≤ 3 * (triDiam (a, b, c))^2 * ε := by
    intro ε hε_pos
    obtain ⟨z0, hz0⟩ : ∃ z0, ∀ n, z0 ∈ solid (triSeq f (a, b, c) n) := exists_limit_point f (a, b, c);
    -- Since `f` is differentiable at `z0`, we can apply the definition of differentiability to find a `δ > 0` such that `‖f ζ - f z0 - (ζ - z0) * deriv f z0‖ ≤ ε * ‖ζ - z0‖` for all `ζ` with `dist ζ z0 < δ`.
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ ζ, dist ζ z0 < δ → ‖f ζ - f z0 - (ζ - z0) * deriv f z0‖ ≤ ε * ‖ζ - z0‖ := by
      have h_diff : HasDerivAt f (deriv f z0) z0 := by
        refine' hf.hasDerivAt ( hU.mem_nhds _ );
        exact hsub <| hz0 0 |> fun h => by simpa [ solid ] using h;
      have := h_diff.isLittleO.def hε_pos;
      rw [ Metric.eventually_nhds_iff ] at this; obtain ⟨ δ, hδ_pos, hδ ⟩ := this; use δ, hδ_pos; intro ζ hζ; specialize hδ hζ; simp_all +decide [ mul_comm ] ;
    -- Choose `n` with `triDiam (triSeq f (a, b, c) n) < δ`.
    obtain ⟨n, hn⟩ : ∃ n, triDiam (triSeq f (a, b, c) n) < δ := by
      have h_lim_zero : Filter.Tendsto (fun n => triDiam (triSeq f (a, b, c) n)) Filter.atTop (nhds 0) := by
        exact squeeze_zero ( fun n => triDiam_nonneg _ ) ( fun n => triSeq_triDiam f ( a, b, c ) n ) ( tendsto_const_nhds.div_atTop ( tendsto_pow_atTop_atTop_of_one_lt one_lt_two ) );
      exact ( h_lim_zero.eventually ( gt_mem_nhds hδ_pos ) ) |> fun h => h.exists;
    -- For `ζ ∈ solid (triSeq f (a, b, c) n)`, we have `dist ζ z0 ≤ triDiam (triSeq f (a, b, c) n) < δ`.
    have h_dist : ∀ ζ ∈ solid (triSeq f (a, b, c) n), dist ζ z0 ≤ triDiam (triSeq f (a, b, c) n) := by
      exact fun ζ hζ => dist_le_triDiam_of_mem_solid hζ ( hz0 n );
    -- Apply `triIntT_norm_le` to the function `fun ζ => f ζ - (u + v * ζ)` with `M := ε * triDiam (triSeq f (a, b, c) n)`.
    have h_bound : ‖triIntT (fun ζ => f ζ - (f z0 - deriv f z0 * z0 + deriv f z0 * ζ)) (triSeq f (a, b, c) n)‖ ≤ 3 * triDiam (triSeq f (a, b, c) n) * (ε * triDiam (triSeq f (a, b, c) n)) := by
      apply triIntT_norm_le;
      · exact mul_nonneg hε_pos.le ( triDiam_nonneg _ );
      · intro p hp; specialize hδ p ( lt_of_le_of_lt ( h_dist p hp ) hn ) ; ring_nf at hδ ⊢; simp_all +decide [ dist_eq_norm ] ;
        exact hδ.trans ( mul_le_mul_of_nonneg_left ( h_dist p hp ) hε_pos.le );
    -- By `triIntT_sub_affine`, the LHS equals `‖triIntT f (triSeq f (a, b, c) n)‖`.
    have h_eq : ‖triIntT f (triSeq f (a, b, c) n)‖ ≤ 3 * triDiam (triSeq f (a, b, c) n) * (ε * triDiam (triSeq f (a, b, c) n)) := by
      convert h_bound using 1;
      rw [ triIntT_sub_affine ];
      refine' hf.continuousOn.mono _;
      refine' Set.Subset.trans _ hsub;
      convert triSeq_solid_subset f ( a, b, c ) n using 1;
    -- By `triSeq_norm_ge`, we have `‖triIntT f (a, b, c)‖ ≤ 4^n * ‖triIntT f (triSeq f (a, b, c) n)‖`.
    have h_norm_ge : ‖triIntT f (a, b, c)‖ ≤ 4^n * ‖triIntT f (triSeq f (a, b, c) n)‖ := by
      apply triSeq_norm_ge;
      exact hf.continuousOn.mono ( by simpa [ solid ] using hsub );
    -- By `triSeq_triDiam`, we have `triDiam (triSeq f (a, b, c) n) ≤ triDiam (a, b, c) / 2^n`.
    have h_triDiam : triDiam (triSeq f (a, b, c) n) ≤ triDiam (a, b, c) / 2^n := by
      convert triSeq_triDiam f ( a, b, c ) n using 1;
    refine le_trans h_norm_ge <| le_trans ( mul_le_mul_of_nonneg_left h_eq <| by positivity ) ?_;
    convert mul_le_mul_of_nonneg_left ( mul_le_mul h_triDiam h_triDiam ( by exact triDiam_nonneg _ ) ( by exact div_nonneg ( triDiam_nonneg _ ) ( by positivity ) ) ) ( by positivity : ( 0 : ℝ ) ≤ 3 * ε * 4 ^ n ) using 1 ; ring;
    field_simp
    ring;
    norm_num [ pow_mul' ];
  contrapose! h_zero;
  exact ⟨ ‖triIntT f ( a, b, c )‖ / ( 3 * triDiam ( a, b, c ) ^ 2 + 1 ), div_pos ( norm_pos_iff.mpr <| by simpa [ triIntT ] using h_zero ) <| by positivity, by rw [ mul_div, div_lt_iff₀ <| by positivity ] ; nlinarith [ norm_pos_iff.mpr <| show triIntT f ( a, b, c ) ≠ 0 from by simpa [ triIntT ] using h_zero ] ⟩

end CauchyGoursat