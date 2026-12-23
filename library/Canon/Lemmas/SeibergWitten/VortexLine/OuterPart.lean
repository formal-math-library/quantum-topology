/-
The zero modes of a vortex outside a large disc.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate
import Mathlib.Algebra.Order.Chebyshev

/-!
# The zero modes of a vortex outside a large disc

Only a small part of a zero mode lies outside a large disc, so fields that vanish in the disc are
nearly orthogonal to the zero modes.

## Main definition

* `SeibergWitten.VortexLine.outerPart`: the largest part of a zero mode outside a disc.

## Main results

* `SeibergWitten.VortexLine.tendsto_outerPart`: it tends to zero.
* `SeibergWitten.VortexLine.sq_mul_norm_integral_inner_le`: fields that vanish in a disc.
-/

open Complex MeasureTheory Set SeibergWitten.PlaneVortex
open scoped Pointwise Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ ρ R : ℝ} {q α : ℂ → ℂ} {e : ℂ → EuclideanSpace ℂ (Fin 2)} {n : ℕ}

/-- The largest part of the square mean of a zero mode outside the disc of radius `R`. -/
def outerPart (κ : ℝ) (q α : ℂ → ℂ) (R : ℝ) : ℝ :=
  ⨆ e : zeroModes κ q α, (∫ z in {z | R ≤ ‖z‖}, ‖e.1 z‖ ^ 2) / ∫ z, ‖e.1 z‖ ^ 2

theorem measurableSet_outside (R : ℝ) : MeasurableSet {z : ℂ | R ≤ ‖z‖} :=
  (isClosed_le continuous_const continuous_norm).measurableSet

theorem integrable_norm_sq_of_mem_zeroModes (he : e ∈ zeroModes κ q α) :
    Integrable fun z => ‖e z‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm he.2.1.1).1 he.2.1

theorem outerPart_nonneg (R : ℝ) : 0 ≤ outerPart κ q α R :=
  Real.iSup_nonneg fun _ => div_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem outerPart_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ e ∈ zeroModes κ q α,
    ∫ z in {z | R ≤ ‖z‖}, ‖e z‖ ^ 2 ≤ c * ∫ z, ‖e z‖ ^ 2) : outerPart κ q α R ≤ c :=
  ciSup_le fun e => div_le_of_le_mul₀ (integral_nonneg fun _ => sq_nonneg _) hc (h e.1 e.2)

theorem setIntegral_norm_sq_le (he : e ∈ zeroModes κ q α) (R : ℝ) :
    ∫ z in {z | R ≤ ‖z‖}, ‖e z‖ ^ 2 ≤ outerPart κ q α R * ∫ z, ‖e z‖ ^ 2 := by
  have h1 : ∀ {e}, e ∈ zeroModes κ q α → ∫ z in {z | R ≤ ‖z‖}, ‖e z‖ ^ 2 ≤ ∫ z, ‖e z‖ ^ 2 :=
    fun he => setIntegral_le_integral (integrable_norm_sq_of_mem_zeroModes he)
      (ae_of_all _ fun _ => sq_nonneg _)
  rcases (integral_nonneg fun z => sq_nonneg ‖e z‖ : 0 ≤ ∫ z, ‖e z‖ ^ 2).eq_or_lt with h2 | h2
  · exact (h1 he).trans_eq (by rw [← h2, mul_zero])
  · refine (div_le_iff₀ h2).1 (le_ciSup (f := fun e : zeroModes κ q α =>
      (∫ z in {z | R ≤ ‖z‖}, ‖e.1 z‖ ^ 2) / ∫ z, ‖e.1 z‖ ^ 2) ⟨1, ?_⟩ ⟨e, he⟩)
    rintro _ ⟨e, rfl⟩
    exact div_le_one_of_le₀ (h1 e.2) (integral_nonneg fun _ => sq_nonneg _)

/-- **Zero modes are small outside a large disc.** -/
theorem tendsto_outerPart (m : Module.Basis (Fin n) ℂ (zeroModes κ q α)) :
    Filter.Tendsto (outerPart κ q α) Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM, h1, -⟩ := exists_le_integral_norm_sq_sum m
  have h2 : ∀ j, Filter.Tendsto (fun R => ∫ z in {z | R ≤ ‖z‖},
      ‖(m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ ^ 2) Filter.atTop (𝓝 0) := fun j => by
    have h3 : ⋂ R : ℝ, {z : ℂ | R ≤ ‖z‖} = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (lt_add_one ‖z‖).not_ge (mem_iInter.1 hz (‖z‖ + 1))
    have h4 := tendsto_setIntegral_of_antitone (μ := volume) (fun R => measurableSet_outside R)
      (fun a b hab z hz => le_trans hab hz)
        ⟨0, (integrable_norm_sq_of_mem_zeroModes (m j).2).integrableOn⟩
    rwa [h3, Measure.restrict_empty, integral_zero_measure] at h4
  have h3 := (tendsto_finsetSum Finset.univ fun j _ => h2 j).const_mul (n / M : ℝ)
  rw [Finset.sum_const_zero, mul_zero] at h3
  refine squeeze_zero (fun R => outerPart_nonneg R) (fun R => outerPart_le (mul_nonneg
    (by positivity) (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _))
      fun e he => ?_) h3
  set w := m.equivFun ⟨e, he⟩
  have h4 : ∀ z, e z = ∑ j, w j • (m j : ℂ → EuclideanSpace ℂ (Fin 2)) z := fun z => by
    refine (congrFun (congrArg Subtype.val (m.sum_equivFun ⟨e, he⟩)) z).symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, w]
  have h5 : ∀ z, ‖e z‖ ^ 2 ≤ ‖w‖ ^ 2 * n * ∑ j, ‖(m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ ^ 2 :=
    fun z => by
    have h6 : ‖e z‖ ≤ ‖w‖ * ∑ j, ‖(m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ := by
      rw [h4, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans_eq ?_) (sq_nonneg _)
    rw [Finset.card_univ, Fintype.card_fin]
  have h6 : ∀ j, Integrable (fun z => ‖(m j : ℂ → EuclideanSpace ℂ (Fin 2)) z‖ ^ 2)
      (volume.restrict {z | R ≤ ‖z‖}) := fun j =>
    (integrable_norm_sq_of_mem_zeroModes (m j).2).integrableOn
  have h7 := setIntegral_mono_on (μ := volume) (integrable_norm_sq_of_mem_zeroModes he).integrableOn
    ((integrable_finsetSum _ fun j _ => h6 j).const_mul (‖w‖ ^ 2 * n)) (measurableSet_outside R)
      fun z _ => h5 z
  rw [integral_const_mul, integral_finsetSum _ fun j _ => h6 j] at h7
  have h8 : ‖w‖ ^ 2 ≤ (∫ z, ‖e z‖ ^ 2) / M := by
    rw [le_div_iff₀' hM]
    simpa only [h4] using h1 w
  refine h7.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 n.cast_nonneg)
    (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _)).trans_eq ?_)
  ring

/-- The square mean in other lengths. -/
theorem sq_mul_setIntegral_norm_sq (he : e ∈ zeroModes κ q α) (hρ : 0 < ρ) (R : ℝ) :
    IntegrableOn (fun z => ‖e (ρ * z)‖ ^ 2) {z | R / ρ ≤ ‖z‖} ∧
      ρ ^ 2 * ∫ z in {z | R / ρ ≤ ‖z‖}, ‖e (ρ * z)‖ ^ 2 = ∫ z in {z | R ≤ ‖z‖}, ‖e z‖ ^ 2 := by
  refine ⟨((integrable_norm_sq_of_mem_zeroModes he).comp_smul hρ.ne').integrableOn, ?_⟩
  have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun z => ‖e z‖ ^ 2) {z | R / ρ ≤ ‖z‖} hρ
  have h2 : ρ • {z : ℂ | R / ρ ≤ ‖z‖} = {z | R ≤ ‖z‖} := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hρ.ne', mem_ofPred_eq, mem_ofPred_eq, norm_smul, norm_inv,
      Real.norm_of_nonneg hρ.le, inv_mul_eq_div, div_le_div_iff_of_pos_right hρ]
  simp only [h2, real_smul, finrank_real_complex, smul_eq_mul] at h1
  rw [h1, mul_inv_cancel_left₀ (by positivity)]

/-- **The part along the zero modes of a field that vanishes in a disc.** -/
theorem sq_mul_norm_integral_inner_le (he : e ∈ zeroModes κ q α) (hρ : 0 < ρ)
    {g : ℂ → EuclideanSpace ℂ (Fin 2)} (hg : MemLp g 2) (hg0 : ∀ z, ‖z‖ < R / ρ → g z = 0) :
    ρ ^ 2 * ‖∫ z, inner ℂ (e (ρ * z)) (g z)‖ ^ 2 ≤
      outerPart κ q α R * (∫ z, ‖g z‖ ^ 2) * ∫ z, ‖e z‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := sq_mul_setIntegral_norm_sq he hρ R
  set f := {z : ℂ | R / ρ ≤ ‖z‖}.indicator fun z => e (ρ * z) with hf
  have h3 : ∀ z, ‖f z‖ ^ 2 = {z : ℂ | R / ρ ≤ ‖z‖}.indicator (fun z => ‖e (ρ * z)‖ ^ 2) z :=
    fun z => by
    by_cases hz : z ∈ {z : ℂ | R / ρ ≤ ‖z‖}
    · rw [hf, indicator_of_mem hz, indicator_of_mem hz]
    · rw [hf, indicator_of_notMem hz, indicator_of_notMem hz, norm_zero, zero_pow two_ne_zero]
  have h4 : AEStronglyMeasurable f := (he.1.continuous.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable.indicator (measurableSet_outside _)
  have h5 : MemLp f 2 := (memLp_two_iff_integrable_sq_norm h4).2 (by
    simp only [h3]
    exact h1.integrable_indicator (measurableSet_outside _))
  have h6 : ∫ z, inner ℂ (e (ρ * z)) (g z) = ∫ z, inner ℂ (f z) (g z) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ {z : ℂ | R / ρ ≤ ‖z‖}
    · simp only [hf, indicator_of_mem hz]
    · simp only [hg0 z (not_le.1 hz), inner_zero_right]
  have h7 : ∫ z, ‖f z‖ ^ 2 = ∫ z in {z | R / ρ ≤ ‖z‖}, ‖e (ρ * z)‖ ^ 2 := by
    simp only [h3]
    exact integral_indicator (measurableSet_outside _)
  have h8 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (h5.toLp f) (hg.toLp g)) 2
  rw [mul_pow, inner_toLp, norm_toLp_sq, norm_toLp_sq, h7] at h8
  rw [h6]
  refine (mul_le_mul_of_nonneg_left h8 (sq_nonneg ρ)).trans ?_
  rw [← mul_assoc, h2, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (setIntegral_norm_sq_le he R)
    (integral_nonneg fun _ => sq_nonneg _)

end SeibergWitten.VortexLine
