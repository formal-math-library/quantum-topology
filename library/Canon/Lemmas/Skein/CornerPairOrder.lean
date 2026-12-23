/-
The order of the ends of the two parallel arcs around the puncture of the half-plane without the
origin, along its two boundary edges.
-/
import Canon.Lemmas.Skein.CornerOrder
import Canon.Lemmas.Skein.PuncturedInversion

/-!
# The ends of two parallel corner arcs along the boundary

The half-plane `{x₀ ≥ 0}` without the origin has two boundary edges, the half-lines `x₁ > 0` and
`x₁ < 0` of the boundary line; both run in the direction of decreasing `x₁`, the first towards
the puncture and the second away from it.  The two parallel arcs around the puncture
(`Skein.PuncturedBoundary.cornerPair`) end at the points `(0, ±1)` and `(0, ±2)`.  On the edge
that arrives at the puncture the end `(0, 2)` of the outer arc comes before the end `(0, 1)` of
the inner arc, and on the edge that leaves it the end `(0, -1)` of the inner arc comes before
the end `(0, -2)` of the outer arc.

## Main statements

* `Skein.PuncturedBoundary.boundaryPrecedes_outerCurve_one`,
  `Skein.PuncturedBoundary.boundaryPrecedes_curve_zero`: the order of the ends on the two edges.
* `Skein.PuncturedBoundary.inner_high_mem_cornerPair_ends`,
  `Skein.PuncturedBoundary.outer_high_mem_cornerPair_ends`: the ends of the two arcs on the edge
  that arrives at the puncture.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.PuncturedBoundary

open Skein.HalfPlaneBoundary Skein.PuncturedHalfPlane Skein.PuncturedInversion

/-- The boundary point `(0, u)` of the half-plane, in its two notations. -/
theorem bpt_eq_bd (u : ℝ) : bpt u = bd u :=
  ext_val (by rw [bpt_val_zero, bd, pt_val_zero]) (by rw [bpt_val_one, bd, pt_val_one])

/-- The end of the inner arc on the edge that arrives at the puncture is the point `(0, 1)`. -/
theorem curve_one : curve 1 = incl (dil (bd (1 / 2))) := by
  have hne : dil (bd (1 / 2)) ≠ 0 :=
    dil_ne_zero (ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; norm_num)))
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [curve_val_zero (right_mem_Icc.2 zero_le_one), coe_incl hne, dil_val, bd, pt_val_zero]
    norm_num
  · rw [curve_val_one, coe_incl hne, dil_val, bd, pt_val_one]
    norm_num

/-- The end of the outer arc on the edge that arrives at the puncture is the point `(0, 2)`. -/
theorem outerCurve_one : outerCurve 1 = incl (dil (bd 1)) := by
  have hne : dil (bd 1) ≠ 0 :=
    dil_ne_zero (ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; norm_num)))
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [outerCurve_val_zero (right_mem_Icc.2 zero_le_one), coe_incl hne, dil_val, bd,
      pt_val_zero]
    norm_num
  · rw [outerCurve_val_one, coe_incl hne, dil_val, bd, pt_val_one]
    norm_num

/-- The end of the inner arc on the edge that leaves the puncture is the point `(0, -1)`. -/
theorem curve_zero : curve 0 = incl (bd (-1)) := by
  have hne : bd (-1) ≠ 0 := ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; norm_num))
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [curve_val_zero (left_mem_Icc.2 zero_le_one), coe_incl hne, bd, pt_val_zero]
    norm_num
  · rw [curve_val_one, coe_incl hne, bd, pt_val_one]
    norm_num

/-- The end of the outer arc on the edge that leaves the puncture is the point `(0, -2)`. -/
theorem outerCurve_zero : outerCurve 0 = incl (bd (-2)) := by
  have hne : bd (-2) ≠ 0 := ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; norm_num))
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [outerCurve_val_zero (left_mem_Icc.2 zero_le_one), coe_incl hne, bd, pt_val_zero]
    norm_num
  · rw [outerCurve_val_one, coe_incl hne, bd, pt_val_one]
    norm_num

/-- **The edge that arrives at the puncture.**  On the half-line `x₁ > 0` of the boundary of the
half-plane without the origin, the end `(0, 2)` of the outer arc comes before the end `(0, 1)`
of the inner arc. -/
theorem boundaryPrecedes_outerCurve_one :
    BoundaryPrecedes (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (outerCurve 1)
      (curve 1) := by
  have h := boundaryPrecedes_of_isOrientedCorner isOrientedCorner_incl_comp_dil
    (w := bpt 1) (u := bpt (1 / 2)) (bpt_val_zero _) (bpt_val_one _) (bpt_val_zero _)
    (by rw [bpt_val_one]; norm_num) (by rw [bpt_val_one]; norm_num)
  rwa [Function.comp_apply, Function.comp_apply, bpt_eq_bd, bpt_eq_bd, ← outerCurve_one,
    ← curve_one] at h

/-- **The edge that leaves the puncture.**  On the half-line `x₁ < 0` of the boundary of the
half-plane without the origin, the end `(0, -1)` of the inner arc comes before the end
`(0, -2)` of the outer arc. -/
theorem boundaryPrecedes_curve_zero :
    BoundaryPrecedes (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (curve 0)
      (outerCurve 0) := by
  have h := boundaryPrecedes_of_isOrientedCorner isOrientedCorner_incl_comp_inv
    (w := bpt 1) (u := bpt (1 / 2)) (bpt_val_zero _) (bpt_val_one _) (bpt_val_zero _)
    (by rw [bpt_val_one]; norm_num) (by rw [bpt_val_one]; norm_num)
  rw [Function.comp_apply, Function.comp_apply, bpt_eq_bd, bpt_eq_bd, inv_bd one_ne_zero,
    inv_bd (by norm_num)] at h
  have e1 : (-1 : ℝ) / 1 = -1 := by norm_num
  have e2 : (-1 : ℝ) / (1 / 2) = -2 := by norm_num
  rwa [e1, e2, ← curve_zero, ← outerCurve_zero] at h

section Ends

variable {L : Type*} (μ ν : L)

/-- The end of the inner arc over the point `(0, 1)`, at the height `1`, has the label `μ`. -/
theorem inner_high_mem_cornerPair_ends :
    ((curve 1, (1 : ℝ)) : puncturedHalfPlane × ℝ) ∈ (cornerPair μ ν).1.2 μ :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, Prod.ext rfl (by simp [pairHeight])⟩⟩

/-- The end of the outer arc over the point `(0, 2)`, at the height `3/5`, has the label
`ν`. -/
theorem outer_high_mem_cornerPair_ends :
    ((outerCurve 1, (3 / 5 : ℝ)) : puncturedHalfPlane × ℝ) ∈ (cornerPair μ ν).1.2 ν :=
  ⟨1, 0, ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, Prod.ext rfl (by simp [pairHeight]; norm_num)⟩⟩

end Ends

end Skein.PuncturedBoundary
