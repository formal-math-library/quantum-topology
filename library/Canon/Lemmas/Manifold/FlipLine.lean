/-
The real line with two global charts that differ by a reflection.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The line with a reversing chart

`Manifold.FlipLine` is the real line with the atlas of two global charts, the identity and
`x ↦ -x`. The preferred chart is the identity at the points `x ≥ 0` and the reflection at the
points `x < 0`, so the change of tangent coordinates between the two half-lines is `-1`. It is
the smallest manifold on which tangent coordinates taken in different preferred charts disagree.

## Main definitions

* `Manifold.FlipLine`: the line, with instances `ChartedSpace ℝ` and `IsManifold 𝓘(ℝ) ∞`.
* `Manifold.FlipLine.coord`, `Manifold.FlipLine.mk`: the coordinate of a point, and the point
  with a given coordinate.

## Main results

* `Manifold.FlipLine.tangentCoordChange_apply`: the change of tangent coordinates between the
  preferred charts at `x` and `y` is the identity if `x` and `y` lie on the same side, and `-1`
  otherwise.
-/

open scoped Manifold ContDiff

namespace Manifold

/-- The real line with two global charts, the identity, preferred around the points `x ≥ 0`, and
`x ↦ -x`, preferred around the points `x < 0`. -/
def FlipLine : Type := ℝ

namespace FlipLine

/-- The space `FlipLine` carries the topology of the real line. -/
instance : TopologicalSpace FlipLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The coordinate of a point of `FlipLine`. -/
def coord (x : FlipLine) : ℝ := x

/-- The point of `FlipLine` with coordinate `t`. -/
def mk (t : ℝ) : FlipLine := t

/-- The point `mk t` has the coordinate `t`. -/
@[simp] theorem coord_mk (t : ℝ) : (mk t).coord = t := rfl

/-- The identity chart of `FlipLine`. -/
def idChart : OpenPartialHomeomorph FlipLine ℝ := OpenPartialHomeomorph.refl ℝ

/-- The reversing chart `x ↦ -x` of `FlipLine`. -/
def negChart : OpenPartialHomeomorph FlipLine ℝ := (Homeomorph.neg ℝ).toOpenPartialHomeomorph

/-- The space `FlipLine` is a charted space over the real line: its two charts are the identity and
the map `x ↦ -x`. -/
noncomputable instance : ChartedSpace ℝ FlipLine where
  atlas := {idChart, negChart}
  chartAt x := if 0 ≤ x.coord then idChart else negChart
  mem_chart_source x := by split_ifs <;> exact Set.mem_univ _
  chart_mem_atlas x := by split_ifs <;> simp

/-- Around a point with nonnegative coordinate the preferred chart is the identity. -/
theorem chartAt_of_nonneg {x : FlipLine} (h : 0 ≤ x.coord) : chartAt ℝ x = idChart := if_pos h

/-- Around a point with negative coordinate the preferred chart is the reflection. -/
theorem chartAt_of_neg {x : FlipLine} (h : x.coord < 0) : chartAt ℝ x = negChart :=
  if_neg (not_le.mpr h)

/-- Every preferred chart of `FlipLine` is defined on the whole line. -/
theorem chartAt_source (x : FlipLine) : (chartAt ℝ x).source = Set.univ := by
  rcases le_or_gt 0 x.coord with h | h
  · rw [chartAt_of_nonneg h]
    rfl
  · rw [chartAt_of_neg h]
    rfl

/-- The space `FlipLine` with its two charts is a smooth manifold. -/
instance : IsManifold 𝓘(ℝ) ∞ FlipLine :=
  isManifold_of_contDiffOn 𝓘(ℝ) ∞ FlipLine fun e e' he he' ↦ by
    refine ContDiff.contDiffOn ?_
    have he : e = idChart ∨ e = negChart := he
    have he' : e' = idChart ∨ e' = negChart := he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact contDiff_id
    · exact contDiff_neg
    · exact contDiff_neg
    · exact (contDiff_neg.comp contDiff_neg : ContDiff ℝ ∞ fun x : ℝ ↦ - -x)

/-- The tangent coordinate change of `FlipLine` between the preferred charts at `x` and at `y`
is the identity when `x` and `y` lie on the same side, and `-1` otherwise. -/
theorem tangentCoordChange_apply (x y z : FlipLine) (v : ℝ) :
    tangentCoordChange 𝓘(ℝ) x y z v = if (0 ≤ x.coord ↔ 0 ≤ y.coord) then v else -v := by
  rw [tangentCoordChange_def]
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, Set.range_id, fderivWithin_univ,
    OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  rcases le_or_gt 0 x.coord with hx | hx <;> rcases le_or_gt 0 y.coord with hy | hy
  · rw [chartAt_of_nonneg hx, chartAt_of_nonneg hy, if_pos (by tauto)]
    show fderiv ℝ (fun t : ℝ ↦ t) z.coord v = v
    rw [fderiv_fun_id]
    rfl
  · rw [chartAt_of_nonneg hx, chartAt_of_neg hy, if_neg (by simp [hx, not_le.mpr hy])]
    show fderiv ℝ (fun t : ℝ ↦ -t) z.coord v = -v
    rw [fderiv_fun_neg, fderiv_fun_id]
    rfl
  · rw [chartAt_of_neg hx, chartAt_of_nonneg hy, if_neg (by simp [hy, not_le.mpr hx])]
    show fderiv ℝ (fun t : ℝ ↦ -t) (-z.coord) v = -v
    rw [fderiv_fun_neg, fderiv_fun_id]
    rfl
  · rw [chartAt_of_neg hx, chartAt_of_neg hy,
      if_pos (by simp [not_le.mpr hx, not_le.mpr hy])]
    show fderiv ℝ (fun t : ℝ ↦ - -t) (-z.coord) v = v
    simp only [neg_neg, fderiv_fun_id]
    rfl

end FlipLine

end Manifold
