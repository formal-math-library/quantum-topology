/-
Differential forms that are carried over by charts.
-/
import Canon.Lemmas.Manifold.CutAlongGluing
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.PullbackCongr
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart

/-!
# Forms and charts

## Main results

* `SeibergWitten.HeegaardPlug.IsSmoothChart.pullback_extDeriv`: the differential in a chart.
* `SeibergWitten.HeegaardPlug.exists_glued_form`: a form is determined by its values on charts.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {E H E' H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B]
  [ChartedSpace H' B] {f : OpenPartialHomeomorph A B} {k : ℕ}
  {η : (x : A) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

namespace IsSmoothChart

/-- The inverse of a chart. -/
theorem symm (hf : IsSmoothChart I I' f) : IsSmoothChart I' I f.symm :=
  ⟨hf.contMDiffOn_symm, hf.contMDiffOn⟩

/-- The composition of two charts. -/
theorem trans {C H'' E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace C]
    [ChartedSpace H'' C] {f' : OpenPartialHomeomorph B C} (hf : IsSmoothChart I I' f)
    (hf' : IsSmoothChart I' I'' f') : IsSmoothChart I I'' (f.trans f') :=
  ⟨hf'.contMDiffOn.comp' hf.contMDiffOn, hf.contMDiffOn_symm.comp' hf'.contMDiffOn_symm⟩

/-- The restriction of a chart to an open set. -/
theorem restrOpen (hf : IsSmoothChart I I' f) {s : Set A} (hs : IsOpen s) :
    IsSmoothChart I I' (f.restrOpen s hs) :=
  ⟨hf.contMDiffOn.mono inter_subset_left, hf.contMDiffOn_symm.mono inter_subset_left⟩

/-- A chart is smooth near each point. -/
theorem eventually_contMDiffAt (hf : IsSmoothChart I I' f) {x : A} (hx : x ∈ f.source) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt I I' ∞ f y := by
  filter_upwards [f.open_source.mem_nhds hx] with y hy
    using hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hy)

/-- The form that a chart carries over has the old form as its pull-back. -/
theorem pullback_pullback_symm (hf : IsSmoothChart I I' f) {x : A} (hx : x ∈ f.source) :
    pullback I I' f (pullback I' I f.symm η) x = η x := by
  have h1 := pullback_comp_apply (I := I) (I' := I') (I'' := I) (f := f) (g := f.symm) (x := x)
    ((hf.symm.eventually_contMDiffAt (f.map_source hx)).self_of_nhds.mdifferentiableAt (by simp))
    ((hf.eventually_contMDiffAt hx).self_of_nhds.mdifferentiableAt (by simp)) η
  exact h1.symm.trans ((pullback_eq_of_eventuallyEq η (f := f.symm ∘ f) (g := fun y => y)
    (f.eventually_left_inverse hx)).trans (pullback_id_at η x))

variable [IsManifold I ∞ A] [IsManifold I' ∞ B]

variable {θ : (y : B) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ}

/-- A form that is carried over by a chart is smooth. -/
theorem contDiffWithinAt_formInChart (hf : IsSmoothChart I I' f) (hη : IsSmoothForm I η)
    (hθ : ∀ y ∈ f.target, θ y = pullback I' I f.symm η y) {y : B} (hy : y ∈ f.target) :
    ContDiffWithinAt ℝ ∞ (formInChartB I' y θ) (range I') (extChartAt I' y y) := by
  have h1 : ∀ᶠ z in 𝓝 ((extChartAt I' y).symm (extChartAt I' y y)),
      θ z = pullback I' I f.symm η z := by
    rw [extChartAt_to_inv]
    filter_upwards [f.open_target.mem_nhds hy] with z hz using hθ z hz
  exact (contDiffWithinAt_formInChart_pullback (hf.symm.eventually_contMDiffAt hy)
    (hη.contDiffWithinAt (f.symm y))).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq y (mem_extChartAt_target y) h1)
      (mem_range_self _)

/-- The exterior derivative of a form that is carried over by a chart. -/
theorem pullback_extDeriv (hf : IsSmoothChart I I' f) (hη : IsSmoothForm I η)
    (hθ : ∀ y ∈ f.target, θ y = pullback I' I f.symm η y) {x : A} (hx : x ∈ f.source) :
    pullback I I' f (extDeriv I' θ) x = extDeriv I η x := by
  have h1 := f.map_source hx
  refine (pullback_apply_congr ((extDeriv_congr_of_eqOn f.open_target hθ h1).trans ?_)).trans
    (hf.pullback_pullback_symm hx)
  exact extDeriv_pullback_apply (hf.symm.eventually_contMDiffAt h1)
    ((hη.contDiffWithinAt (f.symm (f x))).differentiableWithinAt (by simp))

end IsSmoothChart

/-- A form given on a chart and on disjoint charts that agree with it. -/
theorem exists_glued_form {κ C H'' E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace C]
    [ChartedSpace H'' C] {σ : κ → OpenPartialHomeomorph C B} (hσ : ∀ i, IsSmoothChart I'' I' (σ i))
    (hd : Pairwise fun i j => Disjoint (σ i).target (σ j).target)
    {χ : (x : C) → TangentSpace I'' x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ i, ∀ q ∈ (σ i).source, σ i q ∈ f.target →
      pullback I'' I' (σ i) (pullback I' I f.symm η) q = χ q) :
    ∃ θ : (x : B) → TangentSpace I' x [⋀^Fin k]→L[ℝ] ℝ,
      (∀ x ∈ f.target, θ x = pullback I' I f.symm η x) ∧
      ∀ i, ∀ x ∈ (σ i).target, θ x = pullback I' I'' (σ i).symm χ x := by
  classical
  refine ⟨fun x => if x ∈ f.target then pullback I' I f.symm η x else
    if h : ∃ i, x ∈ (σ i).target then pullback I' I'' (σ h.choose).symm χ x else 0,
    fun x hx => if_pos hx, fun i x hx => ?_⟩
  by_cases hf : x ∈ f.target
  · refine (if_pos hf).trans ?_
    have h1 := h i ((σ i).symm x) ((σ i).map_target hx) (by rwa [(σ i).right_inv hx])
    refine ((hσ i).symm.pullback_pullback_symm (η := pullback I' I f.symm η) hx).symm.trans ?_
    exact pullback_apply_congr h1
  · have h1 : ∃ i, x ∈ (σ i).target := ⟨i, hx⟩
    have h2 : h1.choose = i := by
      by_contra h2
      exact disjoint_left.1 (hd h2) h1.choose_spec hx
    refine (if_neg hf).trans ((dif_pos h1).trans ?_)
    rw [h2]

end SeibergWitten.HeegaardPlug
