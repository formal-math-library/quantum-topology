/-
Orientation of a disjoint union of manifolds.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Orientation of a disjoint union

For two manifolds `M`, `M'` modelled on the same `I`, the disjoint union `M ⊕ M'` is a manifold
(Mathlib's `ChartedSpace.sum`) whose preferred chart at `Sum.inl x` is the preferred chart of `M`
at `x`, so that the tangent space at `Sum.inl x` is the tangent space of `M` at `x`.  An
orientation of each summand therefore gives an orientation of the union, `Manifold.Orientation.sum`.
An empty manifold has a unique orientation, `Manifold.Orientation.ofIsEmpty`.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- The inverse of the extended chart of `M ⊕ M'` at a point of the left summand is the inverse
of the extended chart of `M` followed by the inclusion. -/
theorem extChartAt_inl_symm (x : M) :
    ((extChartAt I (Sum.inl x : M ⊕ M')).symm : E → M ⊕ M') =
      Sum.inl ∘ (extChartAt I x).symm := by
  ext y
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

/-- The inverse of the extended chart of `M ⊕ M'` at a point of the right summand is the inverse
of the extended chart of `M'` followed by the inclusion. -/
theorem extChartAt_inr_symm (x : M') :
    ((extChartAt I (Sum.inr x : M ⊕ M')).symm : E → M ⊕ M') =
      Sum.inr ∘ (extChartAt I x).symm := by
  ext y
  simp [extChartAt, ChartedSpace.sum_chartAt_inr]

/-- The extended chart of `M ⊕ M'` at a point of the left summand restricts to the extended
chart of `M`. -/
theorem extChartAt_inl_comp_inl (x : M) :
    (extChartAt I (Sum.inl x : M ⊕ M') : M ⊕ M' → E) ∘ Sum.inl = extChartAt I x := by
  ext y
  simp

/-- The extended chart of `M ⊕ M'` at a point of the right summand restricts to the extended
chart of `M'`. -/
theorem extChartAt_inr_comp_inr (x : M') :
    (extChartAt I (Sum.inr x : M ⊕ M') : M ⊕ M' → E) ∘ Sum.inr = extChartAt I x := by
  ext y
  simp

variable [IsManifold I 1 M] [IsManifold I 1 M']

/-- The change of coordinates of the tangent bundle of `M ⊕ M'` between two preferred charts of
the left summand is that of `M`. -/
theorem tangentCoordChange_inl (x y z : M) :
    tangentCoordChange I (Sum.inl x : M ⊕ M') (Sum.inl y) (Sum.inl z) =
      tangentCoordChange I x y z := by
  rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_inl_symm, ← Function.comp_assoc,
    extChartAt_inl_comp_inl, extChartAt_inl_apply]

/-- The change of coordinates of the tangent bundle of `M ⊕ M'` between two preferred charts of
the right summand is that of `M'`. -/
theorem tangentCoordChange_inr (x y z : M') :
    tangentCoordChange I (Sum.inr x : M ⊕ M') (Sum.inr y) (Sum.inr z) =
      tangentCoordChange I x y z := by
  rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_inr_symm, ← Function.comp_assoc,
    extChartAt_inr_comp_inr, extChartAt_inr_apply]

namespace Orientation

/-- The orientation of the disjoint union `M ⊕ M'` which restricts to `o` on `M` and to `o'` on
`M'`. -/
def sum (o : Orientation I M) (o' : Orientation I M') : Orientation I (M ⊕ M') where
  toFun p := match p with
    | Sum.inl x => o.toFun x
    | Sum.inr x => o'.toFun x
  locally_const := by
    rintro (x₀ | x₀)
    · rw [nhds_inl, Filter.eventually_map]
      filter_upwards [o.locally_const x₀] with x ⟨A, hA, h⟩
      exact ⟨A, fun v ↦ by rw [tangentCoordChange_inl]; exact hA v, h⟩
    · rw [nhds_inr, Filter.eventually_map]
      filter_upwards [o'.locally_const x₀] with x ⟨A, hA, h⟩
      exact ⟨A, fun v ↦ by rw [tangentCoordChange_inr]; exact hA v, h⟩

@[simp]
theorem sum_toFun_inl (o : Orientation I M) (o' : Orientation I M') (x : M) :
    (o.sum o').toFun (Sum.inl x) = o.toFun x := rfl

@[simp]
theorem sum_toFun_inr (o : Orientation I M) (o' : Orientation I M') (x : M') :
    (o.sum o').toFun (Sum.inr x) = o'.toFun x := rfl

/-- The unique orientation of an empty manifold. -/
def ofIsEmpty [IsEmpty M] : Orientation I M where
  toFun x := isEmptyElim x
  locally_const x := isEmptyElim x

end Orientation

end Manifold
