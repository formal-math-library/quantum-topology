/-
Vector fields read in a chart of a manifold without boundary.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Vector fields read in a chart

On a manifold without boundary the image of a chart is an open set of the model vector space,
and the inverse of the chart is a diffeomorphism from it onto the domain of the chart.  A vector
field `v` on the manifold is read in the chart at `x₀` as the vector field
`Manifold.chartVectorField v x₀` on the model space, its pull-back by the inverse of the chart.

## Main results

* `Manifold.isOpen_extChartAt_target_of_boundaryless`: the image of a chart is open.
* `Manifold.fderiv_comp_extChartAt_symm_chartVectorField`: derivatives along a field, read in
  the chart.
* `Manifold.tangentCoordChange_apply_eq_chartVectorField`: the coordinates in the chart of the
  values of a field are the field read in the chart.
* `Manifold.contDiffOn_chartVectorField`: a smooth field read in a chart is smooth.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- On a manifold without boundary the image of a chart is open in the model vector space. -/
theorem isOpen_extChartAt_target_of_boundaryless (x₀ : M) :
    IsOpen (extChartAt I x₀).target := by
  rw [← subset_interior_iff_isOpen]
  intro y hy
  have hx : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hy
    rwa [extChartAt_source] at this
  have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hx).1
    BoundarylessManifold.isInteriorPoint
  have hy' : (chartAt H x₀).extend I ((extChartAt I x₀).symm y) = y :=
    (extChartAt I x₀).right_inv hy
  rwa [hy'] at h

omit [FiniteDimensional ℝ E] in
/-- The derivative of the inverse of a chart at a point of its image is invertible. -/
theorem isInvertible_mfderiv_extChartAt_symm (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
  rwa [mfderivWithin_of_mem_nhds] at h
  exact Filter.mem_of_superset ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
    (extChartAt_target_subset_range x₀)

/-- The field `v` read in the preferred chart at `x₀`: its pull-back by the inverse of the
chart, a vector field on the model vector space. -/
def chartVectorField (v : (x : M) → TangentSpace I x) (x₀ : M) : E → E :=
  VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm v

omit [FiniteDimensional ℝ E] in
/-- The derivative of the inverse of the chart carries a field read in the chart back to the
field. -/
theorem mfderiv_extChartAt_symm_chartVectorField (v : (x : M) → TangentSpace I x) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (chartVectorField (E := E) v x₀ y) =
      v ((extChartAt I x₀).symm y) := by
  exact ((isInvertible_mfderiv_extChartAt_symm x₀ hy).inverse_apply_eq.mp rfl).symm

omit [FiniteDimensional ℝ E] in
/-- The derivative along a field of a function on the manifold is, in a chart, the derivative
of the function read in the chart along the field read in the chart. -/
theorem fderiv_comp_extChartAt_symm_chartVectorField (v : (x : M) → TangentSpace I x) (x₀ : M)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) {h : M → V}
    (hh : MDifferentiableAt I 𝓘(ℝ, V) h ((extChartAt I x₀).symm y)) :
    fderiv ℝ (h ∘ (extChartAt I x₀).symm) y (chartVectorField (E := E) v x₀ y) =
      mfderiv I 𝓘(ℝ, V) h ((extChartAt I x₀).symm y) (v ((extChartAt I x₀).symm y)) := by
  have hΦ : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm y :=
    (mdifferentiableOn_extChartAt_symm (I := I) (x := x₀)).mdifferentiableAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
  rw [← mfderiv_eq_fderiv, mfderiv_comp y hh hΦ]
  exact congrArg _ (mfderiv_extChartAt_symm_chartVectorField v x₀ hy)

omit [FiniteDimensional ℝ E] in
/-- A tangent vector at a point of the domain of a chart has, in the chart, the coordinates
given by the inverse of the derivative of the inverse chart. -/
theorem tangentCoordChange_extChartAt_symm (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y) =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y).inverse := by
  have hx : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hy
    rwa [extChartAt_source] at this
  have h1 : tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  have hw : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) y =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y :=
    mfderivWithin_of_mem_nhds (Filter.mem_of_superset
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
      (extChartAt_target_subset_range x₀))
  rw [h1]
  symm
  apply ContinuousLinearMap.inverse_eq
  · rw [← hw]
    exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hy
  · rw [← hw]
    exact mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy

omit [FiniteDimensional ℝ E] in
/-- The coordinates in a chart of the values of a vector field are the field read in the
chart. -/
theorem tangentCoordChange_apply_eq_chartVectorField (v : (x : M) → TangentSpace I x) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
      (v ((extChartAt I x₀).symm y)) = chartVectorField v x₀ y := by
  rw [tangentCoordChange_extChartAt_symm x₀ hy]
  rfl

/-- A smooth vector field read in a chart is smooth on the image of the chart. -/
theorem contDiffOn_chartVectorField {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M)) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartVectorField v x₀) (extChartAt I x₀).target := by
  intro y hy
  have hΦ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
  have h := ContMDiffAt.mpullback_vectorField_preimage (m := ∞) (n := ∞)
    (hv ((extChartAt I x₀).symm y)) hΦ (isInvertible_mfderiv_extChartAt_symm x₀ hy) (by simp)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 h).contDiffWithinAt

end Chart

end Manifold
