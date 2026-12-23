/-
Almost every small parameter has regular zeros on a compact set.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Small regular parameters

Let a smooth family of maps of a space `W` have, for the parameter `0`, only zeros on a compact
set `K` at which the derivative of the family is onto.  Then for almost every small parameter all
zeros on `K` are regular.  In particular there are none if `W` has smaller dimension than the
target.

## Main results

* `Manifold3.SeifertIsotopy.Thin.neBot_ae_inf_nhds`: small parameters of full measure exist.
* `Manifold3.SeifertIsotopy.Thin.eventually_surjective_of_zero`
-/

open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace Manifold3.SeifertIsotopy.Thin

/-- A set of full measure meets every neighbourhood. -/
theorem neBot_ae_inf_nhds {P : Type*} [TopologicalSpace P] {m : MeasurableSpace P}
    (μ : Measure P) [μ.IsOpenPosMeasure] (x : P) : (ae μ ⊓ 𝓝 x).NeBot := by
  refine inf_neBot_iff.2 fun {s} hs {t} ht => ?_
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
  refine (Measure.measure_pos_of_mem_nhds μ ht).ne' (measure_mono_null ?_ hs)
  exact fun y hy hys => h.le_bot ⟨hys, hy⟩

/-- A linear map into a space of larger dimension is not onto. -/
theorem not_surjective_of_finrank_lt {V L : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup L] [Module ℝ L] {A : V →ₗ[ℝ] L}
    (h : Module.finrank ℝ V < Module.finrank ℝ L) : ¬ Surjective A := fun hA =>
  h.not_ge (LinearMap.finrank_le_finrank_of_surjective hA)

/-- A property which holds near each point of a compact set holds on the whole set. -/
theorem eventually_forall_of_locally {P W : Type*} [TopologicalSpace W] {l : Filter P}
    {K : Set W} (hK : IsCompact K) {Q : P → W → Prop}
    (h : ∀ w ∈ K, ∃ B ∈ 𝓝 w, ∀ᶠ v in l, ∀ w' ∈ B ∩ K, Q v w') :
    ∀ᶠ v in l, ∀ w ∈ K, Q v w := by
  refine hK.induction_on (p := fun S => ∀ᶠ v in l, ∀ w ∈ S, Q v w) (Eventually.of_forall
    fun v w hw => hw.elim)
    (fun S T hST hT => hT.mono fun v hv w hw => hv w (hST hw)) (fun S T hS hT => ?_) fun w hw => ?_
  · filter_upwards [hS, hT] with v h1 h2 w hw
    exact hw.elim (h1 w) (h2 w)
  · obtain ⟨B, hB, hev⟩ := h w hw
    exact ⟨B ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin, hev⟩

variable {P W L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Small regular parameters.** -/
theorem eventually_surjective_of_zero (μ : Measure P) [μ.IsAddHaarMeasure] {U : Set (P × W)}
    (hU : IsOpen U) {F : P × W → L} (hF : ContDiffOn ℝ ∞ F U) {K : Set W} (hK : IsCompact K)
    (hKU : ∀ w ∈ K, ((0 : P), w) ∈ U)
    (hsurj : ∀ w ∈ K, F (0, w) = 0 → Surjective (fderiv ℝ F (0, w))) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ w ∈ K, F (v, w) = 0 →
      Surjective ((fderiv ℝ F (v, w)).comp (ContinuousLinearMap.inr ℝ P W)) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  refine eventually_forall_of_locally hK fun w hw => ?_
  by_cases h0 : F (0, w) = 0
  · obtain ⟨N, hN, hwN, -, hnull⟩ :=
      FloerAnalysis.exists_nhds_null_singular_parameters μ hU hF (hKU w hw) (hsurj w hw h0)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hN.mem_nhds hwN)
    refine ⟨B, hB, ?_⟩
    filter_upwards [mem_inf_of_right hA, mem_inf_of_left (measure_eq_zero_iff_ae_notMem.1 hnull)]
      with v hvA hv w' hw' hzero
    by_contra hns
    exact hv ⟨(v, w'), ⟨hAB ⟨hvA, hw'.1⟩, hzero, hns⟩, rfl⟩
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
      ((hF.continuousOn.continuousAt (hU.mem_nhds (hKU w hw))).eventually_ne h0)
    refine ⟨B, hB, ?_⟩
    filter_upwards [mem_inf_of_right hA] with v hvA w' hw' hzero
    exact absurd hzero (hAB ⟨hvA, hw'.1⟩)

end Manifold3.SeifertIsotopy.Thin
