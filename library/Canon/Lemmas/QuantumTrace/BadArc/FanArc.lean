/-
The half-circle around a cusp on the boundary of a glued space of ideal triangles, as a tangle.
-/
import Canon.Lemmas.QuantumTrace.BadArc.LocalClass
import Canon.Lemmas.Skein.LocalArcClass
import Canon.Lemmas.Surface.IdealRealization.CuspPlaneCoordinates

/-!
# The half-circle around a cusp on the boundary of a glued space of ideal triangles

Let `par`, `pl` be plane coordinates (`Skein.IsPlaneCoordinates`) of the half-disc of radius
`1 / 4` around the centre `C` of a cusp on the boundary of a glued space of ideal triangles, in
which the chart around the cusps reads `C + (pl z 0, pl z 1)`; such coordinates exist by
`Surface.IdealRealization.exists_isPlaneCoordinates_cusp`.  The half-circle of radius
`ρ < 1 / 4` around the cusp is the curve with coordinates `(ρ sin (π t), -ρ cos (π t))`,
`t ∈ [0, 1]`: it leaves the lower boundary ray of the half-disc, crosses every corner of the
triangles at the cusp once, and arrives at the upper boundary ray.  The vertical band over it
with the heights going up from `0` to `1` is a boundary tangle with one rectangle, the *fan arc*
of the cusp.  Every vertical arc over the half-disc which goes from the lower ray to the upper
ray, its first end being the lower one, is isotopic to the fan arc with the same states: the
open half-disc is convex, so the classification of vertical arcs over an open part with convex
plane coordinates (`Skein.IsPlaneCoordinates.class_eq_of_isVerticalArc_opens`) applies.

## Main statements

* `Skein.DiscArc.isArc_halfCircle`: the half-circle is an arc of the open half-disc.
* `Surface.IdealRealization.bCuspMapC_par_halfCircle`: the chart around the cusps sends the
  half-circle to the half-circle `t ↦ C + ρ exp (i (π t - π / 2))` of the plane.
* `Surface.IdealRealization.isTangleParam_verticalBand_par_halfCircle`: the vertical band over
  the half-circle is a boundary tangle.
* `Surface.IdealRealization.isVerticalArc_arcTangle_par_halfCircle`: its stated tangles are
  vertical arcs over the half-disc, from the lower boundary ray to the upper one.
* `Surface.IdealRealization.exists_mem_par_eq_of_im_lt`,
  `Surface.IdealRealization.exists_mem_par_eq_of_lt_im`: the boundary points of the half-disc
  below and above the cusp have their coordinates on the lower and on the upper ray.
* `Surface.IdealRealization.class_eq_arcTangle_par_halfCircle`: every vertical arc over the
  half-disc from the lower ray to the upper ray, lower end first, has the class of the fan arc
  with the same states.
-/

open Complex Function Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace Skein.DiscArc

/-- The velocity of the half-circle of radius `ρ` around the origin of the plane. -/
theorem hasDerivAt_halfCircle (ρ t : ℝ) :
    HasDerivAt (fun t : ℝ => (!₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] :
        EuclideanSpace ℝ (Fin 2)))
      !₂[ρ * (Real.pi * Real.cos (Real.pi * t)), ρ * (Real.pi * Real.sin (Real.pi * t))] t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · exact ((HalfPlaneBand.hasDerivAt_sin_pi ρ t).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))).hasFDerivWithinAt
  · exact ((HalfPlaneBand.hasDerivAt_neg_cos_pi ρ t).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))).hasFDerivWithinAt

/-- The points of the half-circle of radius `ρ` are at distance `ρ` from the origin. -/
theorem norm_halfCircle {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    ‖(!₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] :
      EuclideanSpace ℝ (Fin 2))‖ = ρ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have e : ‖(!₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] :
      EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 + ‖(!₂[ρ * Real.sin (Real.pi * t),
        -(ρ * Real.cos (Real.pi * t))] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = ρ ^ 2 := by
    change ‖ρ * Real.sin (Real.pi * t)‖ ^ 2 + ‖-(ρ * Real.cos (Real.pi * t))‖ ^ 2 = ρ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
  rw [e, Real.sqrt_sq hρ]

/-- **The half-circle is an arc of the half-disc.**  The half-circle of radius `ρ` around the
origin of the plane, run from `(0, -ρ)` to `(0, ρ)` through the right half-plane, is an arc of
the open right half-disc of any greater radius. -/
theorem isArc_halfCircle {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) :
    IsArc {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < r} !₂[0, -ρ] !₂[0, ρ]
      (fun t => !₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))]) := by
  refine ⟨?_, fun t ht t' ht' e => ?_, fun t ht h0 => ?_, fun t ht => ⟨?_, ?_⟩, by simp,
    by simp⟩
  · refine ContDiff.contDiffOn (contDiff_euclidean.2 fun i => ?_)
    fin_cases i
    · change ContDiff ℝ ∞ fun t : ℝ => ρ * Real.sin (Real.pi * t)
      fun_prop
    · change ContDiff ℝ ∞ fun t : ℝ => -(ρ * Real.cos (Real.pi * t))
      fun_prop
  · have e1 : -(ρ * Real.cos (Real.pi * t)) = -(ρ * Real.cos (Real.pi * t')) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    have e2 : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') :=
      mul_left_cancel₀ hρ.ne' (neg_injective e1)
    have e3 := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [Real.pi_pos, ht.2]⟩
      ⟨mul_nonneg Real.pi_pos.le ht'.1, by nlinarith [Real.pi_pos, ht'.2]⟩ e2
    exact mul_left_cancel₀ Real.pi_ne_zero e3
  · rw [(hasDerivAt_halfCircle ρ t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)] at h0
    have i0 : ρ * (Real.pi * Real.cos (Real.pi * t)) = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    have i1 : ρ * (Real.pi * Real.sin (Real.pi * t)) = 0 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    have : ρ * Real.pi = 0 := by
      linear_combination Real.cos (Real.pi * t) * i0 + Real.sin (Real.pi * t) * i1 -
        ρ * Real.pi * hsc
    exact absurd this (mul_ne_zero hρ.ne' Real.pi_ne_zero)
  · change 0 < ρ * Real.sin (Real.pi * t)
    exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by nlinarith [Real.pi_pos, ht.2]))
  · change ‖(!₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] :
      EuclideanSpace ℝ (Fin 2))‖ < r
    rw [norm_halfCircle hρ.le]
    exact hr

/-- The points of the half-circle of radius `ρ < 1 / 4` lie in the closed right half-disc of
radius `1 / 4` without its centre. -/
theorem halfCircle_mem_halfDisc {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (!₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} := by
  refine ⟨mul_nonneg hρ.le (HalfPlaneBand.sin_pi_mul_nonneg ht), fun h => ?_, ?_⟩
  · have := norm_halfCircle hρ.le t
    rw [h, norm_zero] at this
    exact hρ.ne this
  · rw [norm_halfCircle hρ.le]
    exact hρ'


/-! ### The two rays of the half-disc -/

/-- A point of the closed right half-disc of radius `r`, at distance less than `r` from the
centre, lies in the closure of the open half-disc. -/
theorem mem_closure_openHalfDisc {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h0 : 0 ≤ x 0)
    (hx : ‖x‖ < r) : x ∈ closure {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < r} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < min ε (r - ‖x‖) / 2 := by
    have := lt_min hε (sub_pos.2 hx)
    linarith
  have hn : ‖(EuclideanSpace.single 0 (min ε (r - ‖x‖) / 2) : EuclideanSpace ℝ (Fin 2))‖ =
      min ε (r - ‖x‖) / 2 := by
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg hδ.le]
  refine ⟨x + EuclideanSpace.single 0 (min ε (r - ‖x‖) / 2), ⟨?_, ?_⟩, ?_⟩
  · change 0 < x 0 + (EuclideanSpace.single 0 (min ε (r - ‖x‖) / 2) :
      EuclideanSpace ℝ (Fin 2)) 0
    rw [EuclideanSpace.single, PiLp.single_apply, if_pos rfl]
    linarith
  · have h1 := norm_add_le x (EuclideanSpace.single 0 (min ε (r - ‖x‖) / 2))
    rw [hn] at h1
    have h2 := min_le_right ε (r - ‖x‖)
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
    have h2 := min_le_left ε (r - ‖x‖)
    linarith

/-- The points of the closed half-disc without its centre that are not in the open half-disc lie
on the diameter and in the closure of the open half-disc. -/
theorem halfDisc_diff_subset {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < r})
    (hx' : x ∉ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < r}) :
    x 0 = 0 ∧ x ∈ closure {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < r} :=
  ⟨le_antisymm (not_lt.1 fun h => hx' ⟨h, hx.2.2⟩) hx.1, mem_closure_openHalfDisc hx.1 hx.2.2⟩

/-- The lower ray of the half-disc of radius `r`, the part of its diameter below the centre, is
convex. -/
theorem convex_lowerRay (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < r} := by
  have e : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < r} =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∩ ({x | x 1 < 0} ∩ Metric.ball 0 r) := by
    ext x
    simp
  rw [e]
  exact (convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter
    ((convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter (convex_ball 0 r))

/-- The upper ray of the half-disc of radius `r`, the part of its diameter above the centre, is
convex. -/
theorem convex_upperRay (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < r} := by
  have e : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < r} =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∩ ({x | 0 < x 1} ∩ Metric.ball 0 r) := by
    ext x
    simp
  rw [e]
  exact (convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter
    ((convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter (convex_ball 0 r))

/-- The lower ray of the half-disc lies in the closed half-disc without its centre, outside the
open half-disc. -/
theorem lowerRay_subset (r : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < r} ⊆
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < r} \ {x | 0 < x 0 ∧ ‖x‖ < r} := by
  rintro x ⟨h0, h1, h2⟩
  refine ⟨⟨h0.ge, fun h => ?_, h2⟩, fun h => h.1.ne' h0⟩
  rw [h] at h1
  exact lt_irrefl _ h1

/-- The upper ray of the half-disc lies in the closed half-disc without its centre, outside the
open half-disc. -/
theorem upperRay_subset (r : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < r} ⊆
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < r} \ {x | 0 < x 0 ∧ ‖x‖ < r} := by
  rintro x ⟨h0, h1, h2⟩
  refine ⟨⟨h0.ge, fun h => ?_, h2⟩, fun h => h.1.ne' h0⟩
  rw [h] at h1
  exact lt_irrefl _ h1

end Skein.DiscArc

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {C : ℂ} {V : TopologicalSpace.Opens (IdealRealization side)}
  {par : EuclideanSpace ℝ (Fin 2) → V} {pl : V → EuclideanSpace ℝ (Fin 2)}

/-- **The half-circle around a cusp on the boundary, read by the chart around the cusps.**  In
plane coordinates `par`, `pl` of the half-disc of radius `1 / 4` around the centre `C` of a cusp
on the boundary, the point with coordinates `(ρ sin (π t), -ρ cos (π t))`, for `t ∈ [0, 1]`, lies
in the domain of the chart around the cusps, which sends it to `C + ρ exp (i (π t - π / 2))`. -/
theorem bCuspMapC_par_halfCircle
    (hV : ∀ z : IdealRealization side, z ∈ V ↔ z ∈ cuspDomain side ∧
      ‖bCuspMapC hs.out z - C‖ < 1 / 4)
    (hc : Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl)
    (hΦ : ∀ z : V, bCuspMapC hs.out (z : IdealRealization side) =
      C + Complex.mk (pl z 0) (pl z 1))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ((par !₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] : V) :
          IdealRealization side) ∈ cuspDomain side ∧
        bCuspMapC hs.out ((par !₂[ρ * Real.sin (Real.pi * t),
          -(ρ * Real.cos (Real.pi * t))] : V) : IdealRealization side) =
          C + ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I) := by
  intro t ht
  refine ⟨((hV _).1 (par _).2).1, ?_⟩
  rw [hΦ, hc.pl_par _ (Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' ht)]
  congr 1
  apply Complex.ext
  · change ρ * Real.sin (Real.pi * t) = _
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two]
  · change -(ρ * Real.cos (Real.pi * t)) = _
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two]
    ring

omit [Finite F] [Nonempty F] in
/-- **The vertical band over the half-circle around a cusp on the boundary is a boundary
tangle.**  In plane coordinates `par`, `pl` of the half-disc of radius `1 / 4` around a cusp on
the boundary, the vertical band of half-width `w < 1 / 2` over the half-circle of radius
`ρ < 1 / 4`, run from the lower boundary ray to the upper one with the height going up from `0`
to `1`, is a boundary tangle of the glued space with one rectangle. -/
theorem isTangleParam_verticalBand_par_halfCircle
    (hc : Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl)
    {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w) (hw' : w < 1 / 2) :
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Skein.verticalBand
        (fun t : ℝ => ((par !₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] : V) :
          IdealRealization side)) (fun t => t) w) := by
  have harc := Skein.DiscArc.isArc_halfCircle hρ hρ'
  have hband := harc.isPlanarBand_vertical 1 hw
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hP : (!₂[0, -ρ] : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} := by
    rw [← harc.start]
    exact Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' h0
  have hQ : (!₂[0, ρ] : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} := by
    rw [← harc.finish]
    exact Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' h1
  have h := hc.isTangleParam_localBand (orientation (side := side)) hband hP
    (fun hK => lt_irrefl _ hK.1) hQ (fun hK => lt_irrefl _ hK.1) fun _ s hs s' hs' => by
      have : w * s - w * s' < 1 := by nlinarith [hs.1, hs.2, hs'.1, hs'.2]
      intro e
      linarith
  have e : Skein.localBand par (fun p : ℝ × ℝ =>
      (!₂[ρ * Real.sin (Real.pi * p.1), -(ρ * Real.cos (Real.pi * p.1))] :
        EuclideanSpace ℝ (Fin 2))) (fun p => 1 * p.1 + w * p.2) =
      Skein.verticalBand (fun t : ℝ => ((par !₂[ρ * Real.sin (Real.pi * t),
        -(ρ * Real.cos (Real.pi * t))] : V) : IdealRealization side)) (fun t => t) w := by
    funext p
    simp [Skein.localBand, Skein.verticalBand]
  rw [← e]
  exact h

omit [Finite F] [Nonempty F] in
/-- **The tangle over the half-circle around a cusp on the boundary is a vertical arc.**  The
stated tangle made of the vertical band over the half-circle of radius `ρ < 1 / 4` in plane
coordinates `par`, `pl` of the half-disc around a cusp on the boundary, with the states `ε₁` and
`ε₂`, is a vertical arc from the point with coordinates `(0, -ρ)` at height `0`, on the lower
boundary ray, to the point with coordinates `(0, ρ)` at height `1`, on the upper boundary ray,
and all its points lie over the half-disc. -/
theorem isVerticalArc_arcTangle_par_halfCircle
    (hc : Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl)
    {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Skein.verticalBand
        (fun t : ℝ => ((par !₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] : V) :
          IdealRealization side)) (fun t => t) w))
    (ε₁ ε₂ : ℤˣ) :
    Skein.StatedSurfaceTangle.IsVerticalArc (Skein.arcTangle h ε₁ ε₂)
        (((par !₂[0, -ρ] : V) : IdealRealization side), 0)
        (((par !₂[0, ρ] : V) : IdealRealization side), 1) ε₁ ε₂ ∧
      (∀ p ∈ (Skein.arcTangle h ε₁ ε₂).1.1, p.1 ∈ V) ∧
      (!₂[0, -ρ] : EuclideanSpace ℝ (Fin 2)) ∈
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < 1 / 4} ∧
      (!₂[0, ρ] : EuclideanSpace ℝ (Fin 2)) ∈
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < 1 / 4} := by
  have harc := Skein.DiscArc.isArc_halfCircle hρ hρ'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hn0 := (Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' h0).2.2
  have hn1 := (Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' h1).2.2
  rw [harc.start] at hn0
  rw [harc.finish] at hn1
  refine ⟨⟨_, h, rfl, fun t _ s _ => rfl, fun t _ s _ s' _ hss => ?_, fun t ht t' ht' e => ?_,
    ?_, ?_⟩, ?_, ⟨rfl, ?_, hn0⟩, ⟨rfl, hρ, hn1⟩⟩
  · simpa using mul_lt_mul_of_pos_left hss hw
  · have e' : par !₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] =
        par !₂[ρ * Real.sin (Real.pi * t'), -(ρ * Real.cos (Real.pi * t'))] := Subtype.ext e
    have e2 := congrArg pl e'
    rw [hc.pl_par _ (Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' ht),
      hc.pl_par _ (Skein.DiscArc.halfCircle_mem_halfDisc hρ hρ' ht')] at e2
    exact harc.injOn ht ht' e2
  · refine Prod.ext ?_ (by simp)
    change ((par !₂[ρ * Real.sin (Real.pi * 0), -(ρ * Real.cos (Real.pi * 0))] : V) :
      IdealRealization side) = _
    rw [harc.start]
  · refine Prod.ext ?_ (by simp)
    change ((par !₂[ρ * Real.sin (Real.pi * 1), -(ρ * Real.cos (Real.pi * 1))] : V) :
      IdealRealization side) = _
    rw [harc.finish]
  · intro p hp
    rw [Skein.arcTangle_bands] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact (par _).2
  · change -ρ < 0
    linarith

/-! ### Vertical arcs over the half-disc have the class of the fan arc -/

/-- A boundary point of the half-disc around a cusp on the boundary that the chart around the
cusps sends below the centre `C` of the cusp has its plane coordinates on the lower ray of the
half-disc. -/
theorem exists_mem_par_eq_of_im_lt
    (hc : Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl)
    (hΦ : ∀ z : V, bCuspMapC hs.out (z : IdealRealization side) =
      C + Complex.mk (pl z 0) (pl z 1))
    {z : IdealRealization side} (hz : z ∈ V)
    (hzb : z ∈ (𝓡∂ 2).boundary (IdealRealization side))
    (him : (bCuspMapC hs.out z).im < C.im) :
    ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < 1 / 4},
      (par x : IdealRealization side) = z := by
  have hb : (⟨z, hz⟩ : V) ∈ (𝓡∂ 2).boundary V := by
    have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_subtype_val V)
    rw [← h]
    exact hzb
  have hK := (hc.mem_boundary_iff _).1 hb
  have hD := hc.pl_mem ⟨z, hz⟩
  have h0 : pl ⟨z, hz⟩ 0 = 0 := le_antisymm (not_lt.1 fun h => hK ⟨h, hD.2.2⟩) hD.1
  have e1 : (bCuspMapC hs.out z).im = C.im + pl ⟨z, hz⟩ 1 := congrArg Complex.im (hΦ ⟨z, hz⟩)
  exact ⟨pl ⟨z, hz⟩, ⟨h0, by linarith, hD.2.2⟩, congrArg Subtype.val (hc.par_pl ⟨z, hz⟩)⟩

/-- A boundary point of the half-disc around a cusp on the boundary that the chart around the
cusps sends above the centre `C` of the cusp has its plane coordinates on the upper ray of the
half-disc. -/
theorem exists_mem_par_eq_of_lt_im
    (hc : Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl)
    (hΦ : ∀ z : V, bCuspMapC hs.out (z : IdealRealization side) =
      C + Complex.mk (pl z 0) (pl z 1))
    {z : IdealRealization side} (hz : z ∈ V)
    (hzb : z ∈ (𝓡∂ 2).boundary (IdealRealization side))
    (him : C.im < (bCuspMapC hs.out z).im) :
    ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < 1 / 4},
      (par x : IdealRealization side) = z := by
  have hb : (⟨z, hz⟩ : V) ∈ (𝓡∂ 2).boundary V := by
    have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_subtype_val V)
    rw [← h]
    exact hzb
  have hK := (hc.mem_boundary_iff _).1 hb
  have hD := hc.pl_mem ⟨z, hz⟩
  have h0 : pl ⟨z, hz⟩ 0 = 0 := le_antisymm (not_lt.1 fun h => hK ⟨h, hD.2.2⟩) hD.1
  have e1 : (bCuspMapC hs.out z).im = C.im + pl ⟨z, hz⟩ 1 := congrArg Complex.im (hΦ ⟨z, hz⟩)
  exact ⟨pl ⟨z, hz⟩, ⟨h0, by linarith, hD.2.2⟩, congrArg Subtype.val (hc.par_pl ⟨z, hz⟩)⟩

omit [Finite F] [Nonempty F] in
/-- **A vertical arc over the half-disc around a cusp on the boundary has the class of the fan
arc.**  Let `par`, `pl` be plane coordinates of the half-disc of radius `1 / 4` around a cusp on
the boundary of the glued space.  A vertical arc of the glued space which lies over the
half-disc, starts on its lower boundary ray and finishes on its upper boundary ray, the first
end being the lower one if the two rays lie in one component of the boundary, is isotopic, as a
stated tangle of the glued space, to the vertical band over the half-circle of any radius
`ρ < 1 / 4` with the same states. -/
theorem class_eq_arcTangle_par_halfCircle
    (hc : Skein.IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 1 / 4}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 1 / 4} par pl)
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    {p₁ p₂ : IdealRealization side × ℝ} {ε ε' : ℤˣ} (hT : T.IsVerticalArc p₁ p₂ ε ε')
    (hTV : ∀ p ∈ T.1.1, p.1 ∈ V)
    (hp₁ : ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 < 0 ∧ ‖x‖ < 1 / 4},
      (par x : IdealRealization side) = p₁.1)
    (hp₂ : ∃ x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ ‖x‖ < 1 / 4},
      (par x : IdealRealization side) = p₂.1)
    (hord : connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side)) p₁.1 =
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side)) p₂.1 → p₁.2 < p₂.2)
    {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => Skein.verticalBand
        (fun t : ℝ => ((par !₂[ρ * Real.sin (Real.pi * t), -(ρ * Real.cos (Real.pi * t))] : V) :
          IdealRealization side)) (fun t => t) w)) :
    (Quot.mk _ T : Skein.StatedTangle.Class (𝓡∂ 2)
      ((𝓡∂ 2).boundary (IdealRealization side)) ℤˣ) = Quot.mk _ (Skein.arcTangle h ε ε') := by
  obtain ⟨hT', hTV', hA, hB⟩ := isVerticalArc_arcTangle_par_halfCircle hc hρ hρ' hw h ε ε'
  refine hc.class_eq_of_isVerticalArc_opens (orientation (side := side))
    (Skein.convex_openHalfDisc _) (fun x hx => hx.1)
    (fun x hx hx' => Skein.DiscArc.halfDisc_diff_subset hx hx')
    (Skein.DiscArc.convex_lowerRay _) (Skein.DiscArc.convex_upperRay _)
    (Skein.DiscArc.lowerRay_subset _) (Skein.DiscArc.upperRay_subset _)
    (Set.disjoint_left.2 fun x hx hx' => lt_asymm hx.2.1 hx'.2.1)
    hT hT' hTV hTV' hp₁ hp₂ ⟨_, hA, rfl⟩ ⟨_, hB, rfl⟩ fun hcomp => ?_
  have := hord hcomp
  change 0 < (p₁.2 - p₂.2) * (0 - 1)
  nlinarith

end Surface.IdealRealization
