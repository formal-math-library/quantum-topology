/-
The zeros of a function on a manifold are a null set if they are not critical.
-/
import Canon.Lemmas.Knot.RegularProjection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Null sets of zeros

If a function on a manifold with values in a normed space has no critical zeros, then the zeros are
a null set in each chart.  So is every set which lies in the zeros of such a function near each of
its points.

## Main results

* `Manifold.addHaar_eq_zero_of_zeros`
* `Manifold.addHaar_zeros`
-/

open MeasureTheory
open scoped Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A set is null** in the charts if near each of its points it lies in the zeros of a function
which is not critical there. -/
theorem addHaar_eq_zero_of_zeros (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set M}
    (h : ∀ y ∈ S, ∃ f : M → V, MDifferentiableAt I 𝓘(ℝ, V) f y ∧ (∀ᶠ z in 𝓝[S] y, f z = 0) ∧
      mvfderiv I f y ≠ 0) (c : M) :
    μ {z ∈ (extChartAt I c).target | (extChartAt I c).symm z ∈ S} = 0 := by
  set e := extChartAt I c
  have h0 (z : E) : ∃ l : E →L[ℝ] ℝ, z ∈ e.target → e.symm z ∈ S → l ≠ 0 ∧
      (fun u => l (u - z)) =o[𝓝[{z ∈ e.target | e.symm z ∈ S}] z] fun u => u - z := by
    by_cases hz : z ∈ e.target ∧ e.symm z ∈ S
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
    obtain ⟨f, hf, hf0, hf'⟩ := h _ hz.2
    have hc : MDifferentiableAt 𝓘(ℝ, E) I e.symm z := ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hz.1)).mdifferentiableAt one_ne_zero
    have hd : DifferentiableAt ℝ (f ∘ e.symm) z := (hf.comp z hc).differentiableAt
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (f ∘ e.symm) z v ≠ 0 := by
      by_contra! h1
      have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (f ∘ e.symm) (e (e.symm z)) (0 : E →L[ℝ] V) := by
        rw [e.right_inv hz.1, ← show fderiv ℝ (f ∘ e.symm) z = 0 from ContinuousLinearMap.ext h1]
        exact hd.hasFDerivAt.hasMFDerivAt
      have hy : e.symm z ∈ e.source := e.map_target hz.1
      have h3 := h2.comp _
        (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).hasMFDerivAt
      have h4 := (h3.congr_of_eventuallyEq (f₁ := f) (by
        filter_upwards [extChartAt_source_mem_nhds' hy] with u hu
        exact congrArg f (e.left_inv hu).symm)).mfderiv
      exact hf' (ContinuousLinearMap.ext fun v => congrArg (fun L : E →L[ℝ] V => L v) h4)
    obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hv)
    refine ⟨l.comp (fderiv ℝ (f ∘ e.symm) z), fun _ _ => ⟨fun h1 => hv (norm_eq_zero.1 ?_), ?_⟩⟩
    · exact_mod_cast hl.symm.trans (congrArg (fun L : E →L[ℝ] ℝ => L v) h1)
    refine ((l.isBigO_comp _ _).trans_isLittleO
      hd.hasFDerivAt.hasFDerivWithinAt.isLittleO).neg_left.congr' ?_ .rfl
    have h1 : Filter.Tendsto e.symm (𝓝[{z ∈ e.target | e.symm z ∈ S}] z) (𝓝[S] (e.symm z)) :=
      hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun u hu => hu.2
    filter_upwards [h1.eventually hf0] with u hu
    have hz0 : f (e.symm z) = 0 := hf0.self_of_nhdsWithin hz.2
    simp [hu, hz0]
  choose l hl using h0
  exact Measure.addHaar_eq_zero_of_isLittleO_functional _ l (fun z hz => (hl z hz.1 hz.2).1)
    fun z hz => (hl z hz.1 hz.2).2

/-- **The zeros of a function are a null set** in the charts if they are not critical. -/
theorem addHaar_zeros (μ : Measure E) [μ.IsAddHaarMeasure] {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (h : ∀ y, f y = 0 → mvfderiv I f y ≠ 0) (c : M) :
    μ {z ∈ (extChartAt I c).target | f ((extChartAt I c).symm z) = 0} = 0 :=
  addHaar_eq_zero_of_zeros (S := {y | f y = 0}) μ (fun y hy => ⟨f,
    (hf y).mdifferentiableAt one_ne_zero, eventually_mem_nhdsWithin, h y hy⟩) c

end Manifold
