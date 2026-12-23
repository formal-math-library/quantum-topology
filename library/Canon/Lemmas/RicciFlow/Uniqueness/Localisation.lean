/-
Passing between the localised energies of several charts.
-/
import Canon.Lemmas.RicciFlow.Uniqueness.EnergyInequality
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Localised energies and changes of coordinates

* `Riemannian.RicciFlowUniqueness.continuousOn_energy`: the localised energy is continuous in time
  up to the initial time.
* `Riemannian.RicciFlowUniqueness.eq_zero_of_energy_eq_zero`: if it vanishes, the integrand
  vanishes wherever the cut-off does not.
* `Riemannian.RicciFlowUniqueness.exists_setIntegral_le_integral`: an integral over a compact set
  carried into another chart is bounded by the integral there.
* `Riemannian.RicciFlowUniqueness.setIntegral_le_sum`: an integral over a finite union is at most
  the sum of the integrals.
-/

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Riemannian

namespace RicciFlowUniqueness

open Coord

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {V K L : Set (Space n)}
  {ψ : Space n → ℝ} {u : ι → ℝ → Space n → ℝ} {s : κ → ℝ → Space n → ℝ} {a b : ℝ}

/-- The cut-off integrand is continuous up to the ends of the interval of time. -/
theorem continuousOn_cutoff_density (hV : IsOpen V) (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ V)
    (hu : ∀ i, ContinuousOn (fun p : ℝ × Space n => u i p.1 p.2) (Icc a b ×ˢ V))
    (hs : ∀ j, ContinuousOn (fun p : ℝ × Space n => s j p.1 p.2) (Icc a b ×ˢ V)) :
    ContinuousOn (fun p : ℝ × Space n => ψ p.2 ^ 2 * density u s p.1 p.2) (Icc a b ×ˢ univ) := by
  intro p hp
  by_cases hy : p.2 ∈ V
  · have h : ContinuousOn (fun p : ℝ × Space n => ψ p.2 ^ 2 * density u s p.1 p.2)
        (Icc a b ×ˢ V) :=
      ((hψ.comp continuous_snd).continuousOn.pow 2).mul
        ((continuousOn_finsetSum _ fun i _ => (hu i).pow 2).add
          (continuousOn_finsetSum _ fun j _ => (hs j).pow 2))
    refine (h p ⟨hp.1, hy⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hV.preimage continuous_snd).mem_nhds hy)] with z hz hzV
    exact ⟨hz.1, hzV⟩
  · refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (show _ = (0 : ℝ) by simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)])
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (((isClosed_tsupport ψ).isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hy (hsupp h))] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- The localised energy is continuous in time. -/
theorem continuousOn_energy (hV : IsOpen V) (hψ : Continuous ψ) (hK : IsCompact K)
    (hsupp : tsupport ψ ⊆ K) (hKV : K ⊆ V)
    (hu : ∀ i, ContinuousOn (fun p : ℝ × Space n => u i p.1 p.2) (Icc a b ×ˢ V))
    (hs : ∀ j, ContinuousOn (fun p : ℝ × Space n => s j p.1 p.2) (Icc a b ×ˢ V)) :
    ContinuousOn (energy ψ u s) (Icc a b) := by
  have hc := continuousOn_cutoff_density hV hψ (hsupp.trans hKV) hu hs
  have heq : ∀ t, energy ψ u s t = ∫ y in K, ψ y ^ 2 * density u s t y := fun t =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)]).symm
  refine ContinuousOn.congr ?_ fun t _ => heq t
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_parametric_integral_of_continuous
    (f := fun (t : Icc a b) y => ψ y ^ 2 * density u s (t : ℝ) y)
    (hc.comp_continuous (f := fun p : Icc a b × Space n => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩) hK

/-- The localised energy is nonnegative. -/
theorem energy_nonneg (ψ : Space n → ℝ) (u : ι → ℝ → Space n → ℝ) (s : κ → ℝ → Space n → ℝ)
    (t : ℝ) : 0 ≤ energy ψ u s t :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (density_nonneg _ _ _ _)

/-- Where the cut-off does not vanish, vanishing of the energy forces vanishing of the
integrand. -/
theorem eq_zero_of_energy_eq_zero (hV : IsOpen V) (hψ : Continuous ψ) (hK : IsCompact K)
    (hsupp : tsupport ψ ⊆ K) (hKV : K ⊆ V)
    (hu : ∀ i, ContinuousOn (fun p : ℝ × Space n => u i p.1 p.2) (Icc a b ×ˢ V))
    (hs : ∀ j, ContinuousOn (fun p : ℝ × Space n => s j p.1 p.2) (Icc a b ×ˢ V))
    {t : ℝ} (ht : t ∈ Icc a b) (he : energy ψ u s t = 0) {y : Space n} (hy : ψ y ≠ 0) :
    (∀ i, u i t y = 0) ∧ ∀ j, s j t y = 0 := by
  have hc : Continuous fun y => ψ y ^ 2 * density u s t y :=
    (continuousOn_cutoff_density hV hψ (hsupp.trans hKV) hu hs).comp_continuous
      (f := fun y => (t, y)) (by fun_prop) fun y => ⟨ht, mem_univ _⟩
  have hcs : HasCompactSupport fun y => ψ y ^ 2 * density u s t y :=
    HasCompactSupport.intro hK fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)]
  have h0 := (integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (sq_nonneg _) (density_nonneg u s t y))
    (hc.integrable_of_hasCompactSupport hcs)).1 he
  have h1 : ψ y ^ 2 * density u s t y = 0 :=
    congrFun ((Continuous.ae_eq_iff_eq volume hc continuous_const).1 h0) y
  have h2 : density u s t y = 0 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hy)
  rw [density, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h2
  exact ⟨fun i => pow_eq_zero_iff two_ne_zero |>.1 (h2.1 i (Finset.mem_univ i)),
    fun j => pow_eq_zero_iff two_ne_zero |>.1 (h2.2 j (Finset.mem_univ j))⟩

/-- The integral over a compact set of a function that is bounded, after a change of coordinates,
by a nonnegative function on the other chart is bounded by the integral of the latter. The
constant depends only on the change of coordinates. -/
theorem exists_setIntegral_le_integral {τ : Space n → Space n}
    {τ' : Space n → Space n →L[ℝ] Space n} (hL : IsCompact L)
    (hd : ∀ y ∈ L, HasFDerivAt τ (τ' y) y) (hτ' : ContinuousOn τ' L)
    (hdet : ∀ y ∈ L, (τ' y).det ≠ 0) (hinj : InjOn τ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q F : Space n → ℝ, ContinuousOn q L → Integrable F → (∀ y, 0 ≤ F y) →
      (∀ y ∈ L, q y ≤ F (τ y)) → ∫ y in L, q y ≤ C * ∫ y, F y := by
  have hc : ContinuousOn (fun y => |(τ' y).det|) L :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hτ').abs
  obtain ⟨c, hc0, hcL⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ L, c ≤ |(τ' y).det| :=
    hL.exists_forall_le' hc (a := 0) fun y hy => abs_pos.2 (hdet y hy)
  refine ⟨c⁻¹, by positivity, fun q F hq hF hF0 hle => ?_⟩
  have hf' : ∀ y ∈ L, HasFDerivWithinAt τ (τ' y) L y := fun y hy => (hd y hy).hasFDerivWithinAt
  have hint : IntegrableOn (fun y => |(τ' y).det| • F (τ y)) L :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hL.measurableSet hf' hinj F).1
      hF.integrableOn
  calc ∫ y in L, q y ≤ ∫ y in L, c⁻¹ * (|(τ' y).det| • F (τ y)) := by
        refine setIntegral_mono_on (hq.integrableOn_compact hL) (hint.const_mul _)
          hL.measurableSet fun y hy => (hle y hy).trans ?_
        rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcL y hy) (hF0 _)
    _ = c⁻¹ * ∫ y in τ '' L, F y := by
        rw [integral_const_mul,
          integral_image_eq_integral_abs_det_fderiv_smul volume hL.measurableSet hf' hinj F]
    _ ≤ c⁻¹ * ∫ y, F y :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hF (Eventually.of_forall hF0))
          (by positivity)

/-- The integral of a nonnegative continuous function over a finite union of compact sets is at
most the sum of its integrals over them. -/
theorem setIntegral_le_sum {γ : Type*} (S : Finset γ) (P : γ → Set (Space n))
    (hP : ∀ i, IsCompact (P i)) {q : Space n → ℝ} (hK : K = ⋃ i ∈ S, P i)
    (hq : ContinuousOn q K) (hq0 : ∀ y, 0 ≤ q y) :
    ∫ y in K, q y ≤ ∑ i ∈ S, ∫ y in P i, q y := by
  have hKc : IsCompact K := hK ▸ S.isCompact_biUnion fun i _ => hP i
  have hsub : ∀ i ∈ S, P i ⊆ K := fun i hi => hK ▸ subset_biUnion_of_mem (u := P) hi
  have hint : ∀ i ∈ S, Integrable ((P i).indicator q) := fun i hi =>
    ((hq.mono (hsub i hi)).integrableOn_compact (hP i)).integrable_indicator (hP i).measurableSet
  calc ∫ y in K, q y = ∫ y, K.indicator q y := (integral_indicator hKc.measurableSet).symm
    _ ≤ ∫ y, ∑ i ∈ S, (P i).indicator q y := by
        refine integral_mono ((hq.integrableOn_compact hKc).integrable_indicator hKc.measurableSet)
          (integrable_finsetSum _ hint) fun y => ?_
        by_cases hy : y ∈ K
        · obtain ⟨i, hi, hyi⟩ : ∃ i ∈ S, y ∈ P i := by
            rw [hK] at hy
            simpa using hy
          refine le_trans ?_ (Finset.single_le_sum
            (fun j _ => indicator_nonneg (fun z _ => hq0 z) y) hi)
          rw [indicator_of_mem hy, indicator_of_mem hyi]
        · rw [indicator_of_notMem hy]
          exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun z _ => hq0 z) y
    _ = ∑ i ∈ S, ∫ y in P i, q y := by
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl fun i _ => integral_indicator (hP i).measurableSet

end RicciFlowUniqueness

end Riemannian
