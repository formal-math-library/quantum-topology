/-
Pull-backs of forms along maps to and from a normed space.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Pull-backs of forms to and from domains with boundary in a normed space

A form on a normed space that is smooth on a set, which need not be open, has a smooth pull-back
along every smooth map from a manifold into the set.  A form on a manifold with corners pulled back
along a map to the manifold, given in a chart, is the pull-back of the form read in the chart.

## Main results

* `Manifold.isSmoothFormOn_pullback_of_contDiffOn`: pull-backs from a domain with boundary.
* `Manifold.pullback_extChartAt_symm_comp`: pull-backs along a map given in a chart.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [IsManifold J ∞ C]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q : ℕ}

/-- A form smooth on a subset of a normed space, which need not be open, has a smooth pull-back
along every map into the subset that is smooth on an open set. -/
theorem isSmoothFormOn_pullback_of_contDiffOn {W : Set C} (hW : IsOpen W) {s : C → P} {S : Set P}
    (hs : ∀ x ∈ W, ContMDiffAt J 𝓘(ℝ, P) ∞ s x) (hS : MapsTo s W S) {F : P → P [⋀^Fin q]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F S) : IsSmoothFormOn J W (pullback J 𝓘(ℝ, P) s F) := by
  intro x hx
  have heq := formInChart_pullback_eventuallyEq (I := J) (I' := 𝓘(ℝ, P))
    (eventually_of_mem (hW.mem_nhds hx) fun y hy => (hs y hy).mdifferentiableAt (by simp)) F
  have hzr : extChartAt J x x ∈ range J := mem_range_self _
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hc : ContDiffWithinAt ℝ ∞ (writtenInExtChartAt J 𝓘(ℝ, P) x s) (range J) (extChartAt J x x) :=
    (contMDiffAt_iff.1 (hs x hx)).2
  have hcx : writtenInExtChartAt J 𝓘(ℝ, P) x s (extChartAt J x x) = s x := by
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hmem : writtenInExtChartAt J 𝓘(ℝ, P) x s ⁻¹' S ∈ 𝓝[range J] (extChartAt J x x) := by
    have h1 : Tendsto (extChartAt J x).symm (𝓝[range J] (extChartAt J x x)) (𝓝 x) := by
      have := (continuousAt_extChartAt_symm (I := J) x).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (hW.mem_nhds hx)] with z hz
    simpa [writtenInExtChartAt, chartAt_self_eq] using hS hz
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => F (writtenInExtChartAt J 𝓘(ℝ, P) x s z)) (range J)
      (extChartAt J x x) :=
    (ContDiffWithinAt.comp (g := F) (t := S) _ (by rw [hcx]; exact hF _ (hS hx))
      (hc.mono inter_subset_left) inter_subset_right).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hmem)
  have h2 : ContDiffWithinAt ℝ ∞
      (fun z => fderivWithin ℝ (writtenInExtChartAt J 𝓘(ℝ, P) x s) (range J) z) (range J)
      (extChartAt J x x) := hc.fderivWithin_right J.uniqueDiffOn (by simp) hzr
  rw [show formInChartB 𝓘(ℝ, P) (s x) (V := ℝ) (k := q) F = F from formInChart_modelSpace _ _ _]
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt (h1.prodMk h2)

/-- A form pulled back along a map given in a chart is the pull-back of the form read in the
chart. -/
theorem pullback_extChartAt_symm_comp {c : C} {g : P → E} {a : P} (hg : DifferentiableAt ℝ g a)
    (ht : ∀ᶠ x in 𝓝 a, g x ∈ (extChartAt J c).target)
    (θ : (x : C) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ) :
    pullback 𝓘(ℝ, P) J ((extChartAt J c).symm ∘ g) θ a =
      (formInChartB J c θ (g a)).compContinuousLinearMap (fderiv ℝ g a) := by
  have hga : g a ∈ (extChartAt J c).target := ht.self_of_nhds
  have hsym := (mdifferentiableWithinAt_extChartAt_symm (I := J) hga).hasMFDerivWithinAt
  have hd : mfderiv 𝓘(ℝ, P) J ((extChartAt J c).symm ∘ g) a =
      (mfderivWithin 𝓘(ℝ, E) J (extChartAt J c).symm (range J) (g a)).comp (fderiv ℝ g a) :=
    ((hsym.comp a (hg.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      (s := {x | g x ∈ (extChartAt J c).target})) fun x hx =>
        extChartAt_target_subset_range c hx).hasMFDerivAt ht).mfderiv
  have hps : (extChartAt J c).symm (g a) ∈ (chartAt H c).source := by
    rw [← extChartAt_source (I := J)]
    exact (extChartAt J c).map_target hga
  have hm := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := J) hps
  rw [(extChartAt J c).right_inv hga] at hm
  ext v
  rw [pullback_apply, hd, hm]
  rfl

end Manifold

end
