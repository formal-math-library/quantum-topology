/-
The exterior derivative of a differential form on a manifold does not depend on the chart.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# Chart independence of the exterior derivative

The exterior derivative `Manifold.extDeriv I η` of a form on a manifold is defined at each point
`x` through the preferred chart at `x`.  This file proves that for a smooth form the same form is
obtained from the chart at any other point: read in the chart at `x₀`, the form `dη` is the
exterior derivative of `η` read in the chart at `x₀` (`Manifold.formInChart_extDeriv`).  It
follows that `dη` is smooth (`Manifold.IsSmoothForm.extDeriv`) and that `d (dη) = 0`
(`Manifold.extDeriv_extDeriv`).

The proof writes the form read in one chart as the pull-back, along the change of coordinates, of
the form read in another chart, and uses that the exterior derivative commutes with pull-backs.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Reading a form in the chart at `x₀` is, near a point `z` of the image of that chart, the
pull-back along the change of coordinates of the form read in the chart at the point `x` of
coordinates `z`. -/
theorem formInChart_eventuallyEq_pullback (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ η =ᶠ[𝓝[range I] z] fun z' =>
      (formInChartB I ((extChartAt I x₀).symm z) η
        ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) z')).compContinuousLinearMap
          (fderivWithin ℝ (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm)
            (range I) z') := by
  set x : M := (extChartAt I x₀).symm z with hx
  have hxs : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have h1 : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
    have := extChartAt_target_mem_nhdsWithin' (I := I) hxs
    rwa [hx, (extChartAt I x₀).right_inv hz] at this
  have h2 : (extChartAt I x₀).symm ⁻¹' (extChartAt I x).source ∈ 𝓝[range I] z := by
    have hc : ContinuousWithinAt (extChartAt I x₀).symm (range I) z :=
      (continuousOn_extChartAt_symm x₀ z hz).mono_of_mem_nhdsWithin h1
    exact hc.preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  filter_upwards [h1, h2] with z' hz' hz''
  set p : M := (extChartAt I x₀).symm z' with hp
  have hps₀ : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz'
  have hps : p ∈ (extChartAt I x).source := hz''
  have e1 : (extChartAt I x).symm ((extChartAt I x ∘ (extChartAt I x₀).symm) z') = p :=
    (extChartAt I x).left_inv hps
  have e2 : fderivWithin ℝ (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z' =
      tangentCoordChange I x₀ x p := by
    rw [tangentCoordChange_def, hp, (extChartAt I x₀).right_inv hz']
  ext v
  simp only [formInChart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [e1, e2]
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact (tangentCoordChange_comp ⟨⟨hps₀, hps⟩, mem_extChartAt_source p⟩).symm

/-- A smooth form read in a chart is differentiable at every point of the image of the chart,
within the range of the model with corners. -/
theorem IsSmoothForm.differentiableWithinAt_of_mem_target
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm I η) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    DifferentiableWithinAt ℝ (formInChartB I x₀ η) (range I) z := by
  have h1 : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
    have := extChartAt_target_mem_nhdsWithin' (I := I) ((extChartAt I x₀).map_target hz)
    rwa [(extChartAt I x₀).right_inv hz] at this
  exact ((h x₀ z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin h1

/-- **The exterior derivative does not depend on the chart.**  For a smooth form `η`, the
exterior derivative `dη` read in the chart at `x₀` is, on the image of that chart, the exterior
derivative of `η` read in the chart at `x₀`. -/
theorem formInChart_extDeriv {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (extDeriv I η) z = extDerivWithin (formInChartB I x₀ η) (range I) z := by
  set x : M := (extChartAt I x₀).symm z with hx
  have hxs : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  have hφz : (extChartAt I x ∘ (extChartAt I x₀).symm) z = extChartAt I x x := rfl
  have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, mem_extChartAt_source x⟩
  have hd : DifferentiableWithinAt ℝ (formInChartB I x η) (range I)
      ((extChartAt I x ∘ (extChartAt I x₀).symm) z) := h.differentiableWithinAt x
  have hpull := extDerivWithin_pullback (r := ∞) hd
    (contDiffWithinAt_ext_coord_change x x₀ hsrc)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    I.uniqueDiffOn (I.range_subset_closure_interior hzr) hzr
    (fun _ _ => mem_range_self _)
  rw [(formInChart_eventuallyEq_pullback η x₀ hz).extDerivWithin_eq_of_mem hzr, hpull]
  have e2 : fderivWithin ℝ (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z =
      tangentCoordChange I x₀ x x := by
    rw [tangentCoordChange_def, hx, (extChartAt I x₀).right_inv hz]
  rw [e2]
  rfl

/-- The exterior derivative of a smooth form is smooth. -/
theorem IsSmoothForm.extDeriv {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) : IsSmoothForm I (extDeriv I η) := by
  intro x₀
  have hu : UniqueDiffOn ℝ (extChartAt I x₀).target := uniqueDiffOn_extChartAt_target x₀
  have h1 : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (formInChartB I x₀ η) (extChartAt I x₀).target z)
      (extChartAt I x₀).target := (h x₀).fderivWithin hu (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun z => ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E V
      (fderivWithin ℝ (formInChartB I x₀ η) (extChartAt I x₀).target z)) (extChartAt I x₀).target :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E V).contDiff.comp_contDiffOn h1
  refine h2.congr fun z hz => ?_
  rw [formInChart_extDeriv h x₀ hz, extDerivWithin]
  have h3 : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
    have := extChartAt_target_mem_nhdsWithin' (I := I) ((extChartAt I x₀).map_target hz)
    rwa [(extChartAt I x₀).right_inv hz] at this
  rw [← fderivWithin_of_mem_nhdsWithin h3 (I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz))
    ((h x₀ z hz).differentiableWithinAt (by simp))]
  rfl

/-- **`d ∘ d = 0` on a manifold.**  The exterior derivative of the exterior derivative of a smooth
form vanishes. -/
theorem extDeriv_extDeriv {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm I η) : extDeriv I (extDeriv I η) = 0 := by
  funext x
  have hz : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hzr : extChartAt I x x ∈ range I := mem_range_self _
  have heq : formInChartB I x (extDeriv I η) =ᶠ[𝓝[range I] (extChartAt I x x)]
      extDerivWithin (formInChartB I x η) (range I) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz'
    exact formInChart_extDeriv h x hz'
  have hc : ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x) :=
    (h x _ hz).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
  change extDerivWithin (formInChartB I x (extDeriv I η)) (range I) (extChartAt I x x) = 0
  rw [heq.extDerivWithin_eq_of_mem hzr]
  exact extDerivWithin_extDerivWithin_apply hc
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    I.uniqueDiffOn (I.range_subset_closure_interior hzr) hzr

end Manifold
