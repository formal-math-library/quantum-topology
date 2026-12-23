/-
A chart of the half-plane without the origin at its puncture at infinity which keeps the
standard curve.
-/
import Canon.Lemmas.Skein.StripCornerOrder
import Canon.Lemmas.Skein.CornerPairOrder

/-!
# A chart at infinity that keeps the standard curve

The half-plane `{x₀ ≥ 0}` without the origin is a disc without two points of its boundary, the
origin and the point at infinity; the chart `Skein.StripCorner.chart` identifies it with the
strip `[0, 1] × ℝ`, the origin going to the upper end.  The rotation of the strip by a half
turn exchanges the two ends, so it gives a topological chart of the half-plane without the
origin at the point at infinity,
`x ↦ (x₀, -x₁) / λ²`, where `λ > 0` is the parameter of the curve `4 λ x₀ = λ² - x₁²` through
`x`.  It carries the standard curve `4 x₀ = 1 - x₁²` onto itself, exchanging its two ends: the
arc of parabola around the origin is also a corner arc at the point at infinity, read in the
opposite direction.  On the boundary line the chart is the inversion `(0, t) ↦ (0, -1 / t)`.

## Main definitions and statements

* `Skein.StripCorner.farChart`: the chart at the point at infinity.
* `Skein.StripCorner.isCornerChart_farChart`: it is a topological chart at a boundary puncture.
* `Skein.StripCorner.farChart_image_cornerCurve`: it carries the standard curve onto the arc of
  parabola around the origin.
* `Skein.StripCorner.farChart_bpt`: its values on the boundary line.
* `Skein.StripCorner.boundaryPrecedes_farChart`: it carries the half-line `x₁ > 0` along the
  direction of the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.StripCorner

open Skein.HalfPlaneBoundary Skein.PuncturedHalfPlane Skein.PuncturedBoundary Skein.Bigon
  Skein.PuncturedInversion

/-- The inverse of the chart of the strip at its upper end, as a homeomorphism from the strip
onto the half-plane without the origin. -/
def backHomeomorph : (Icc (0 : ℝ) 1 × ℝ) ≃ₜ puncturedHalfPlane where
  toFun z := ⟨back z, back_ne_zero z⟩
  invFun y := chart y
  left_inv z := chart_back z
  right_inv y := Subtype.ext (back_chart y.2)
  continuous_toFun := continuous_back.subtype_mk _
  continuous_invFun := continuousOn_chart.comp_continuous continuous_subtype_val fun y => y.2

/-- The chart of the half-plane without the origin at the point at infinity: the chart of the
strip at its upper end, the rotation of the strip by a half turn, and the inverse of the
chart. -/
def farChart (x : EuclideanHalfSpace 2) : puncturedHalfPlane :=
  backHomeomorph (rotate (chart x))

/-- The first coordinate of the image of a point under the chart at infinity. -/
theorem farChart_val_zero {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (farChart x : EuclideanHalfSpace 2).val 0 = x.val 0 / scale x ^ 2 := by
  have hpos := scale_pos hx
  have hs := scale_sq x
  change (back (rotate (chart x))).val 0 = _
  unfold back
  rw [pt_val_zero, rotate_snd, rotate_fst_coe, chart_snd, chart_fst, neg_neg, Real.exp_neg,
    Real.exp_log hpos]
  field_simp
  linear_combination hs

/-- The second coordinate of the image of a point under the chart at infinity. -/
theorem farChart_val_one {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (farChart x : EuclideanHalfSpace 2).val 1 = -x.val 1 / scale x ^ 2 := by
  have hpos := scale_pos hx
  change (back (rotate (chart x))).val 1 = _
  unfold back
  rw [pt_val_one, rotate_snd, rotate_fst_coe, chart_snd, chart_fst, neg_neg, Real.exp_neg,
    Real.exp_log hpos]
  field_simp
  ring

/-- On the boundary line the chart at infinity is the inversion: it carries the boundary point
`(0, t)`, `t ≠ 0`, to the boundary point `(0, -1 / t)`. -/
theorem farChart_bpt {t : ℝ} (ht : t ≠ 0) : farChart (bpt t) = incl (bd (-1 / t)) := by
  have hne : bpt t ≠ 0 := by
    rw [bpt_eq_bd]
    exact ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; exact ht))
  have hb : bd (-1 / t) ≠ 0 :=
    ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; exact div_ne_zero (by norm_num) ht))
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [farChart_val_zero hne, coe_incl hb, bpt_val_zero, bd, pt_val_zero, zero_div]
  · rw [farChart_val_one hne, coe_incl hb, bpt_val_one, scale_bpt, sq_abs, bd, pt_val_one]
    field_simp

/-- The chart at infinity is a topological chart of the half-plane without the origin at a
boundary puncture. -/
theorem isCornerChart_farChart : IsCornerChart (𝓡∂ 2) farChart := by
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · exact (backHomeomorph.continuous.comp contMDiff_rotate.continuous).comp_continuousOn
      continuousOn_chart
  · exact backHomeomorph.isClosedEmbedding.comp (rotateHomeomorph.isClosedEmbedding.comp
      (isClosedEmbedding_chart isClosed_standardHalfDisc))
  · have h1 : ∀ z : Icc (0 : ℝ) 1 × ℝ,
        (backHomeomorph z ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔
          z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) := by
      intro z
      rw [PuncturedHalfPlane.mem_boundary_iff]
      change (back z).val 0 = 0 ↔ _
      rw [← chart_mem_boundary_iff (back_ne_zero z), chart_back]
    rw [farChart, h1, rotate_mem_boundary_iff]
    exact chart_mem_boundary_iff hx

/-- On the standard curve the chart at infinity is the reflection `(x₀, x₁) ↦ (x₀, -x₁)`. -/
theorem farChart_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) :
    farChart x = incl (mirror x) ∧ mirror x ∈ cornerCurve := by
  have hx' : 4 * x.val 0 = 1 - x.val 1 ^ 2 := hx
  have hm : mirror x ∈ cornerCurve := by
    change 4 * (mirror x).val 0 = 1 - (mirror x).val 1 ^ 2
    rw [mirror_val_zero, mirror_val_one, hx']
    ring
  refine ⟨Subtype.ext (ext_val ?_ ?_), hm⟩
  · rw [farChart_val_zero (ne_zero_of_mem_cornerCurve hx), scale_eq_one_of_mem_cornerCurve hx,
      coe_incl (ne_zero_of_mem_cornerCurve hm), mirror_val_zero]
    norm_num
  · rw [farChart_val_one (ne_zero_of_mem_cornerCurve hx), scale_eq_one_of_mem_cornerCurve hx,
      coe_incl (ne_zero_of_mem_cornerCurve hm), mirror_val_one]
    norm_num

/-- The chart at infinity carries the standard curve `4 x₀ = 1 - x₁²` onto the arc of parabola
around the origin. -/
theorem farChart_image_cornerCurve : farChart '' cornerCurve = incl '' cornerCurve := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mirror x, (farChart_of_mem_cornerCurve hx).2, (farChart_of_mem_cornerCurve hx).1.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mirror x, (farChart_of_mem_cornerCurve hx).2, ?_⟩
    rw [(farChart_of_mem_cornerCurve (farChart_of_mem_cornerCurve hx).2).1, mirror_mirror]

/-- **The edge arriving at the point at infinity.**  The chart at infinity carries the
half-line `x₀ = 0`, `x₁ > 0` along the direction of the boundary: the image `(0, -1)` of the
point `(0, 1)` comes before the image `(0, -1 / t)` of the point `(0, t)`, `0 < t < 1`. -/
theorem boundaryPrecedes_farChart {u : EuclideanHalfSpace 2} (hu0 : u.1 0 = 0) (hu : 0 < u.1 1)
    (hu1 : u.1 1 < 1) :
    BoundaryPrecedes (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (farChart (bpt 1))
      (farChart u) := by
  have h := boundaryPrecedes_of_isOrientedCorner isOrientedCorner_incl_comp_inv
    (w := bpt 1) (u := u) (bpt_val_zero _) (bpt_val_one _) hu0 hu hu1
  rw [eq_bpt hu0] at h ⊢
  rw [Function.comp_apply, Function.comp_apply, bpt_eq_bd, bpt_eq_bd, inv_bd one_ne_zero,
    inv_bd hu.ne'] at h
  rwa [farChart_bpt one_ne_zero, farChart_bpt hu.ne']

end Skein.StripCorner
