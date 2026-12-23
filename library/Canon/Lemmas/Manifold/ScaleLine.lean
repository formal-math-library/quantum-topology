/-
The real line with two global charts that differ by a dilation.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The line with a dilating chart

`Manifold.ScaleLine` is the real line with the atlas of two global charts, the identity and
`x ↦ 2 x`. The preferred chart is the identity at the points `x ≥ 0` and the dilation at the
points `x < 0`, so the change of tangent coordinates from the first half-line to the second is
multiplication by `2`, and by `1 / 2` in the other direction. Unlike a reflection, this change is
not its own inverse: the manifold tells a change of tangent coordinates from its inverse.

## Main definitions

* `Manifold.ScaleLine`: the line, with instances `ChartedSpace ℝ` and `IsManifold 𝓘(ℝ) ∞`.
* `Manifold.ScaleLine.coord`, `Manifold.ScaleLine.mk`: the coordinate of a point, and the point
  with a given coordinate.

## Main results

* `Manifold.ScaleLine.tangentCoordChange_apply`: the change of tangent coordinates from the
  preferred chart at `x` to the preferred chart at `y`.
-/

open scoped Manifold ContDiff

namespace Manifold

/-- The real line with two global charts, the identity, preferred around the points `x ≥ 0`, and
`x ↦ 2 x`, preferred around the points `x < 0`. -/
def ScaleLine : Type := ℝ

namespace ScaleLine

/-- `ScaleLine` carries the topology of the real line. -/
instance : TopologicalSpace ScaleLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The coordinate of a point of `ScaleLine`. -/
def coord (x : ScaleLine) : ℝ := x

/-- The point of `ScaleLine` with coordinate `t`. -/
def mk (t : ℝ) : ScaleLine := t

/-- The coordinate of the point `mk t` of `ScaleLine` is `t`. -/
@[simp] theorem coord_mk (t : ℝ) : (mk t).coord = t := rfl

/-- The identity chart of `ScaleLine`. -/
def idChart : OpenPartialHomeomorph ScaleLine ℝ := OpenPartialHomeomorph.refl ℝ

/-- The dilating chart `x ↦ 2 x` of `ScaleLine`. -/
noncomputable def doubleChart : OpenPartialHomeomorph ScaleLine ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph

/-- `ScaleLine` is a charted space over `ℝ`, with the identity chart around the points of
nonnegative coordinate and the dilating chart around the others. -/
noncomputable instance : ChartedSpace ℝ ScaleLine where
  atlas := {idChart, doubleChart}
  chartAt x := if 0 ≤ x.coord then idChart else doubleChart
  mem_chart_source x := by split_ifs <;> exact Set.mem_univ _
  chart_mem_atlas x := by split_ifs <;> simp

/-- Around a point with nonnegative coordinate the preferred chart is the identity. -/
theorem chartAt_of_nonneg {x : ScaleLine} (h : 0 ≤ x.coord) : chartAt ℝ x = idChart := if_pos h

/-- Around a point with negative coordinate the preferred chart is the dilation. -/
theorem chartAt_of_neg {x : ScaleLine} (h : x.coord < 0) : chartAt ℝ x = doubleChart :=
  if_neg (not_le.mpr h)

/-- Every preferred chart of `ScaleLine` is defined on the whole line. -/
theorem chartAt_source (x : ScaleLine) : (chartAt ℝ x).source = Set.univ := by
  rcases le_or_gt 0 x.coord with h | h
  · rw [chartAt_of_nonneg h]
    rfl
  · rw [chartAt_of_neg h]
    rfl

/-- `ScaleLine` is a smooth manifold: its two charts differ by a dilation. -/
instance : IsManifold 𝓘(ℝ) ∞ ScaleLine :=
  isManifold_of_contDiffOn 𝓘(ℝ) ∞ ScaleLine fun e e' he he' ↦ by
    refine ContDiff.contDiffOn ?_
    have he : e = idChart ∨ e = doubleChart := he
    have he' : e' = idChart ∨ e' = doubleChart := he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact contDiff_id
    · exact (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun x : ℝ ↦ 2 * x)
    · exact (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun x : ℝ ↦ 2⁻¹ * x)
    · exact (contDiff_const.mul (contDiff_const.mul contDiff_id) :
        ContDiff ℝ ∞ fun x : ℝ ↦ 2 * (2⁻¹ * x))

/-- The derivative of a dilation of the line. -/
private theorem fderiv_const_mul_apply (c p v : ℝ) : fderiv ℝ (fun t : ℝ ↦ c * t) p v = c * v := by
  have h : HasFDerivAt (fun t : ℝ ↦ c * t) (c • ContinuousLinearMap.id ℝ ℝ) p :=
    (hasFDerivAt_id p).const_mul c
  rw [h.fderiv]
  rfl

/-- The tangent coordinate change of `ScaleLine` from the preferred chart at `x` to the preferred
chart at `y`: the identity when `x` and `y` lie on the same side, multiplication by `2` from the
side `x ≥ 0` to the side `y < 0`, and by `1 / 2` from the side `x < 0` to the side `y ≥ 0`. -/
theorem tangentCoordChange_apply (x y z : ScaleLine) (v : ℝ) :
    tangentCoordChange 𝓘(ℝ) x y z v =
      if 0 ≤ x.coord then (if 0 ≤ y.coord then v else 2 * v)
      else (if 0 ≤ y.coord then 2⁻¹ * v else v) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, Set.range_id, fderivWithin_univ,
    OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  rcases le_or_gt 0 x.coord with hx | hx <;> rcases le_or_gt 0 y.coord with hy | hy
  · rw [chartAt_of_nonneg hx, chartAt_of_nonneg hy, if_pos hx, if_pos hy]
    show fderiv ℝ (fun t : ℝ ↦ t) z.coord v = v
    rw [fderiv_fun_id]
    rfl
  · rw [chartAt_of_nonneg hx, chartAt_of_neg hy, if_pos hx, if_neg (not_le.mpr hy)]
    exact fderiv_const_mul_apply 2 z.coord v
  · rw [chartAt_of_neg hx, chartAt_of_nonneg hy, if_neg (not_le.mpr hx), if_pos hy]
    exact fderiv_const_mul_apply 2⁻¹ (2 * z.coord) v
  · rw [chartAt_of_neg hx, chartAt_of_neg hy, if_neg (not_le.mpr hx), if_neg (not_le.mpr hy)]
    show fderiv ℝ (fun t : ℝ ↦ 2 * (2⁻¹ * t)) (2 * z.coord) v = v
    rw [show (fun t : ℝ ↦ 2 * (2⁻¹ * t)) = fun t ↦ t from funext fun t ↦ by ring, fderiv_fun_id]
    rfl

end ScaleLine

end Manifold
