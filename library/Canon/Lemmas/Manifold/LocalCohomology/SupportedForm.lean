/-
Forms with compact support in a chart.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.LocalCohomology.Forms

/-!
# Forms with compact support in a chart

The readings in a chart of the smooth forms with compact support in it are the smooth families of
alternating forms with compact support in the image of the chart.

## Main results

* `Manifold.LocalCohomology.exists_isSmoothForm_chartForm`: each such family is the reading of a
  form.
* `Manifold.LocalCohomology.contDiff_indicator_formInChartB`: the reading is smooth.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} {c : M}

open Classical in
/-- A smooth family with compact support in the image of a chart is the reading of a smooth
form, which is zero elsewhere. -/
theorem exists_isSmoothForm_chartForm {θ : E → E [⋀^Fin q]→L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ)
    {C : Set E} (hC : IsCompact C) (hCt : C ⊆ (extChartAt I c).target) (h0 : ∀ z ∉ C, θ z = 0) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, Manifold.IsSmoothForm I η ∧
      (∀ x ∈ (extChartAt I c).source, η x = chartForm I c θ x ∧
        Manifold.extDeriv I η x = chartForm I c (extDerivWithin θ (range I)) x) ∧
      ∀ x ∉ (extChartAt I c).source, η x = 0 ∧ Manifold.extDeriv I η x = 0 := by
  set e := extChartAt I c
  set K : Set M := e.symm '' C
  have hK : IsCompact K := hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)
  set η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ e.source then chartForm I c θ x else 0
  have hz : ∀ x ∉ K, η x = 0 := fun x hx => by
    by_cases hs : x ∈ e.source
    · have hz : e x ∉ C := fun h => hx ⟨_, h, e.left_inv hs⟩
      refine (if_pos hs).trans (ContinuousAlternatingMap.ext fun v => ?_)
      show θ (e x) _ = 0
      rw [h0 _ hz]
      rfl
    · exact if_neg hs
  have hin : ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, η y = chartForm I c θ y := fun x hx =>
    eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ e.source, ∀ᶠ y in 𝓝 x, η y = 0 := fun x hx =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => hx (by
      obtain ⟨z, hz, rfl⟩ := h
      exact e.map_target (hCt hz))) hz
  refine ⟨η, Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_,
    fun x hx => ⟨if_pos hx, ?_⟩, fun x hx => ⟨if_neg hx, ?_⟩⟩
  · by_cases hx : x ∈ e.source
    · have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
        (η' := chartForm I c θ) x (mem_extChartAt_target x)
        (by rw [extChartAt_to_inv]; exact hin x hx)
      exact (contDiffWithinAt_chartForm hx hθ.contDiffWithinAt).congr_of_eventuallyEq heq
        (heq.self_of_nhdsWithin (mem_range_self _))
    · have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
        (η' := (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)) x (mem_extChartAt_target x)
        (by rw [extChartAt_to_inv]; exact hout x hx)
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
        (heq.self_of_nhdsWithin (mem_range_self _))
      rw [Manifold.formInChart_zero]
      exact contDiffWithinAt_const
  · rw [Manifold.extDeriv_congr_of_eventuallyEq (hin x hx),
      extDeriv_chartForm hx hθ.contDiffWithinAt]
  · rw [Manifold.extDeriv_congr_of_eventuallyEq (hout x hx)]
    exact extDeriv_zero_apply x

omit [T2Space M] in
/-- The reading of a smooth form with compact support in a chart, extended by zero, is smooth. -/
theorem contDiff_indicator_formInChartB [I.Boundaryless]
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm I η) {K : Set M} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).source) (h0 : ∀ x ∉ K, η x = 0) :
    ContDiff ℝ ∞ (indicator (extChartAt I c).target (Manifold.formInChartB I c η)) := by
  set e := extChartAt I c
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ e.target
  · have ht : e.target ∈ 𝓝 z := (isOpen_extChartAt_target c).mem_nhds hz
    exact ((hη c).contDiffAt ht).congr_of_eventuallyEq
      (eventually_of_mem ht fun y hy => indicator_of_mem hy _)
  · have hKe : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
    refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq (eventually_of_mem
      (hKe.isClosed.isOpen_compl.mem_nhds fun h => hz ?_) fun y hy => ?_)
    · obtain ⟨x, hx, rfl⟩ := h
      exact e.map_source (hKc hx)
    · by_cases hyt : y ∈ e.target
      · rw [indicator_of_mem hyt]
        have h1 : η (e.symm y) = 0 := h0 _ fun h => hy ⟨_, h, e.right_inv hyt⟩
        refine ContinuousAlternatingMap.ext fun v => ?_
        rw [Manifold.formInChart_apply, h1]
        rfl
      · exact indicator_of_notMem hyt _

end Manifold.LocalCohomology
