/-
Two atlases of the plane with two charts each: one whose charts differ by a shear, one whose
charts differ by a reflection.
-/
import Canon.Lemmas.RibbonGraph.Surface.Shear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The sheared plane and the mirrored plane

Support for tests about atlases of surfaces: two copies of the plane `ℝ × ℝ`, each with an atlas
of two charts.

The sheared plane is covered by the two open half-planes `{x < 1}` and `{0 < x}`. On the first
the chart is the identity; on the second it is the shear `(x, y) ↦ (x, y e^x)`. Neither chart is
defined on the whole plane. Both are defined on the strip `{0 < x < 1}`, and there the change of
charts is the shear, whose Jacobian determinant at `(x, y)` is `e^x`: positive, not constant,
and greater than `1`. The changes of charts are smooth, so the sheared plane is a smooth
surface.

The mirrored plane has two charts defined everywhere, the identity and the reflection
`(x, y) ↦ (y, x)`. The change of charts between them is that reflection, of determinant `-1`.

## Main definitions

* `RibbonGraphB.ShearedPlane`: the sheared plane, with its charts
  `RibbonGraphB.ShearedPlane.leftChart` and `RibbonGraphB.ShearedPlane.rightChart`.
* `RibbonGraphB.ShearedPlane.shear`: the shear, a homeomorphism of the plane.
* `RibbonGraphB.MirrorPlane`: the mirrored plane.

## Main results

* `RibbonGraphB.ShearedPlane.source_leftChart_symm_trans_rightChart`: the change of charts of
  the sheared plane is defined on the strip.
* `RibbonGraphB.ShearedPlane.det_fderiv_leftChart_symm_trans_rightChart`,
  `RibbonGraphB.ShearedPlane.det_fderiv_rightChart_symm_trans_leftChart`: the Jacobian
  determinants of the change of charts and of its inverse are `e^x` and `e^{-x}`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- The sheared plane: the plane `ℝ × ℝ`, with the atlas of two charts that is given below, the
identity of the half-plane `{x < 1}` and the shear `(x, y) ↦ (x, y e^x)` of the half-plane
`{0 < x}`. -/
def ShearedPlane : Type :=
  ℝ × ℝ

namespace ShearedPlane

instance : TopologicalSpace ShearedPlane :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ))

/-- The shear `(x, y) ↦ (x, y e^x)` of the plane, with inverse `(x, y) ↦ (x, y e^{-x})`. -/
def shear : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 * Real.exp p.1)
  invFun q := (q.1, q.2 * Real.exp (-q.1))
  left_inv p := by
    refine Prod.ext rfl ?_
    show p.2 * Real.exp p.1 * Real.exp (-p.1) = p.2
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  right_inv q := by
    refine Prod.ext rfl ?_
    show q.2 * Real.exp (-q.1) * Real.exp q.1 = q.2
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart of the left half-plane `{x < 1}` of the sheared plane: the identity. -/
def leftChart : OpenPartialHomeomorph ShearedPlane (ℝ × ℝ) :=
  (OpenPartialHomeomorph.refl (ℝ × ℝ)).restrOpen {p | p.1 < 1}
    (isOpen_lt continuous_fst continuous_const)

/-- The chart of the right half-plane `{0 < x}` of the sheared plane: the shear
`(x, y) ↦ (x, y e^x)`. -/
def rightChart : OpenPartialHomeomorph ShearedPlane (ℝ × ℝ) :=
  shear.toOpenPartialHomeomorph.restrOpen {p | 0 < p.1}
    (isOpen_lt continuous_const continuous_fst)

/-- The atlas of the sheared plane: the identity chart of the half-plane `{x < 1}` and the shear
chart of the half-plane `{0 < x}`. The chart at a point is the first of the two whose half-plane
contains the point. -/
instance : ChartedSpace (ℝ × ℝ) ShearedPlane where
  atlas := {leftChart, rightChart}
  chartAt p := if p.1 < 1 then leftChart else rightChart
  mem_chart_source p := by
    split_ifs with h
    · exact ⟨mem_univ _, h⟩
    · exact ⟨mem_univ _, lt_of_lt_of_le one_pos (not_lt.1 h)⟩
  chart_mem_atlas p := by
    split_ifs
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl

/-- The charts of the sheared plane are its left chart and its right chart. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph ShearedPlane (ℝ × ℝ)} :
    e ∈ atlas (ℝ × ℝ) ShearedPlane ↔ e = leftChart ∨ e = rightChart :=
  Iff.rfl

/-- The change of charts from the left chart to the right chart is defined on the strip
`{0 < x < 1}`. -/
theorem source_leftChart_symm_trans_rightChart :
    (leftChart.symm ≫ₕ rightChart).source = {p | 0 < p.1 ∧ p.1 < 1} := by
  ext p
  constructor
  · rintro ⟨⟨-, h1⟩, -, h0⟩
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨mem_univ _, h1⟩, mem_univ _, h0⟩

/-- The change of charts from the left chart to the right chart has Jacobian determinant `e^x`
at `(x, y)`. -/
theorem det_fderiv_leftChart_symm_trans_rightChart (p : ℝ × ℝ) :
    (fderiv ℝ (leftChart.symm ≫ₕ rightChart) p).det = Real.exp p.1 :=
  det_fderiv_shear p

/-- The change of charts from the right chart to the left chart has Jacobian determinant
`e^{-x}` at `(x, y)`. -/
theorem det_fderiv_rightChart_symm_trans_leftChart (p : ℝ × ℝ) :
    (fderiv ℝ (rightChart.symm ≫ₕ leftChart) p).det = Real.exp (-p.1) :=
  det_fderiv_shear_symm p

/-- The change of charts from the left chart to itself has Jacobian determinant `1`. -/
theorem det_fderiv_leftChart_symm_trans_leftChart (p : ℝ × ℝ) :
    (fderiv ℝ (leftChart.symm ≫ₕ leftChart) p).det = 1 := by
  have h : ⇑(leftChart.symm ≫ₕ leftChart) = ⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    funext fun q => rfl
  rw [h, ContinuousLinearMap.fderiv, det_plane]
  simp

/-- The change of charts from the right chart to itself has Jacobian determinant `1`. -/
theorem det_fderiv_rightChart_symm_trans_rightChart (p : ℝ × ℝ) :
    (fderiv ℝ (rightChart.symm ≫ₕ rightChart) p).det = 1 := by
  have h : ⇑(rightChart.symm ≫ₕ rightChart) = ⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    funext fun q => shear.apply_symm_apply q
  rw [h, ContinuousLinearMap.fderiv, det_plane]
  simp

/-- The sheared plane is a smooth surface: its changes of charts are the identity, the shear and
the inverse of the shear. -/
instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ ShearedPlane := by
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp q.1)) := by fun_prop
  have hs' : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-q.1))) := by fun_prop
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases mem_atlas_iff.1 he with rfl | rfl <;> rcases mem_atlas_iff.1 he' with rfl | rfl
  · exact contDiff_id.contDiffOn
  · exact hs.contDiffOn
  · exact hs'.contDiffOn
  · exact (hs.comp hs').contDiffOn

end ShearedPlane

/-- The mirrored plane: the plane `ℝ × ℝ`, with the atlas of two charts that is given below, the
identity and the reflection `(x, y) ↦ (y, x)`. -/
def MirrorPlane : Type :=
  ℝ × ℝ

namespace MirrorPlane

instance : TopologicalSpace MirrorPlane :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ))

/-- The atlas of the mirrored plane: the identity and the reflection `(x, y) ↦ (y, x)`, both
defined everywhere. The chart at every point is the identity. -/
instance : ChartedSpace (ℝ × ℝ) MirrorPlane where
  atlas := {OpenPartialHomeomorph.refl (ℝ × ℝ),
    (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph}
  chartAt _ := OpenPartialHomeomorph.refl (ℝ × ℝ)
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

end MirrorPlane

end RibbonGraphB
