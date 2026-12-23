/-
The exterior derivative commutes with continuous linear maps of the values.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# Composing the values of a differential form with a linear map

For a continuous linear map `L : V → V₁` and a smooth form `η` with values in `V`, the exterior
derivative of the form `L ∘ η` is `L ∘ dη`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {k : ℕ}

/-- The exterior derivative commutes with composing the values of a smooth form with a
continuous linear map: `d (L ∘ η) = L ∘ dη`. -/
theorem extDeriv_comp_continuousLinearMap (L : V →L[ℝ] V₁)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm I η) (x : M) :
    extDeriv I (fun y => L.compContinuousAlternatingMap (η y)) x =
      L.compContinuousAlternatingMap (extDeriv I η x) := by
  have hs : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have hd : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x) :=
    h.differentiableWithinAt x
  have h1 : formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)) =
      fun z => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k) L
        (formInChartB I x η z) := by
    funext z
    ext v
    rfl
  have h2 := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k)
    L).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).fderivWithin hs
  change extDerivWithin (formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)))
      (range I) (extChartAt I x x) =
    L.compContinuousAlternatingMap (extDerivWithin (formInChartB I x η) (range I)
      (extChartAt I x x))
  rw [h1]
  ext v
  simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h3 := congrArg (fun T : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V₁ => T (v i) (Fin.removeNth i v)) h2
  exact h3

end Manifold
