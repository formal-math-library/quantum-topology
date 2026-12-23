import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The differential of the inclusion of an open subset

In the preferred charts the inclusion of an open subset of a manifold has the identity as its
differential.
-/

noncomputable section

open scoped Manifold

namespace Canon

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of the inclusion of an open subset of a manifold is the identity in the
preferred charts. -/
theorem mfderiv_subtypeVal_opens (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : ∀ v ∈ (extChartAt I x).target,
      writtenInExtChartAt I I x (Subtype.val : U → M) v = v := fun v hv ↦ by
    refine Eq.trans ?_ ((extChartAt I x).right_inv hv)
    simp [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq]
  exact ((hasFDerivAt_id _).hasFDerivWithinAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x) h)
    (h _ ((extChartAt I x).map_source (mem_extChartAt_source x)))

end Canon

end
