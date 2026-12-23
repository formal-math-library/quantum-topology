/-
Products of Schwinger representations under an integral.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Schwinger.CutOff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products over the edges of a cluster

Let `r_e` be measurable functions on a measure space, almost nowhere zero, and let
`(∏ e, (1 / r_e²) ^ p Γ p) P` be integrable.  With every edge cut off its integral tends to the
uncut one, and the cut integral is the integral over `s ∈ [δ, 1/δ] ^ ι` of the Gaussian integrals
`∫ (∏ e, s_e ^ (p - 1) exp (-r_e² s_e)) P`.  So the integral vanishes as soon as all Gaussian
integrals `∫ exp (-∑ e, r_e² s_e) P` with positive `s` do.

## Main results

* `QuantisationTheory.BVBFV.Schwinger.tendsto_integral_prod_cutOff`: dominated convergence.
* `QuantisationTheory.BVBFV.Schwinger.integral_prod_cutOff`: Fubini for a fixed cut.
* `QuantisationTheory.BVBFV.Schwinger.integral_eq_zero_of_gaussian`: the vanishing criterion.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.Schwinger

variable {X ι E : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} {r : ι → X → ℝ} {P : X → E}

/-- Cutting off every edge converges under the integral. -/
theorem tendsto_integral_prod_cutOff (hp : 0 < p) (hr : ∀ e, Measurable (r e))
    (hne : ∀ᵐ x ∂μ, ∀ e, r e x ≠ 0) {F : X → E} (hF : Integrable F μ) :
    Tendsto (fun δ => ∫ x, (∏ e, cutOff p δ (r e x)) • F x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, F x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖) ?_ ?_ hF.norm ?_
  · exact Eventually.of_forall fun δ => ((Finset.measurable_prod _
      fun e _ => (measurable_cutOff p δ).comp (hr e)).aestronglyMeasurable.smul hF.1)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine Eventually.of_forall fun x => ?_
    rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun e _ => (cutOff_mem_Icc hδ _).1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one
      (fun e _ => (cutOff_mem_Icc hδ _).1) fun e _ => (cutOff_mem_Icc hδ _).2)
  · filter_upwards [hne] with x hx
    have h : Tendsto (fun δ => ∏ e, cutOff p δ (r e x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_finsetProd Finset.univ fun e _ => tendsto_cutOff hp (hx e)
    simpa using h.smul_const (F x)

/-- A Gaussian is bounded by the negative power. -/
theorem exp_neg_le (hp : 0 < p) {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : r ≠ 0) :
    Real.exp (-(δ * r ^ 2)) ≤ (p / δ) ^ p * (1 / r ^ 2) ^ p := by
  set t := δ * r ^ 2 with ht
  have h0 : 0 < t := by positivity
  have h1 : t ^ p ≤ p ^ p * Real.exp t := by
    have h : t ≤ p * Real.exp (t / p) := by
      have := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (t / p))) hp.le
      rwa [mul_div_cancel₀ _ hp.ne'] at this
    calc t ^ p ≤ (p * Real.exp (t / p)) ^ p := Real.rpow_le_rpow h0.le h hp.le
      _ = p ^ p * Real.exp t := by
        rw [Real.mul_rpow hp.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hp.ne']
  have h2 : (p / δ) ^ p * (1 / r ^ 2) ^ p = p ^ p / t ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.div_rpow hp.le h0.le]
    congr 1
    rw [ht]
    field_simp
  rw [h2, le_div_iff₀ (Real.rpow_pos_of_pos h0 p), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    mul_comm]
  exact h1

/-- A Gaussian in the edges makes `P` integrable. -/
theorem integrable_gaussian_smul (hp : 0 < p) (hr : ∀ e, Measurable (r e))
    (hne : ∀ᵐ x ∂μ, ∀ e, r e x ≠ 0)
    (hF : Integrable (fun x => (∏ e, (1 / r e x ^ 2) ^ p * Real.Gamma p) • P x) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x => Real.exp (-(∑ e, δ * r e x ^ 2)) • P x) μ := by
  set A : X → ℝ := fun x => ∏ e, (1 / r e x ^ 2) ^ p * Real.Gamma p with hA
  set B : X → ℝ := fun x => Real.exp (-(∑ e, δ * r e x ^ 2)) * (A x)⁻¹
  have hpos : ∀ᵐ x ∂μ, 0 < A x := hne.mono fun x hx => Finset.prod_pos fun e _ => by
    have h : 0 < 1 / r e x ^ 2 := by have := hx e; positivity
    exact mul_pos (Real.rpow_pos_of_pos h _) (Real.Gamma_pos_of_pos hp)
  have hm : Measurable B := by
    simp only [B, hA]
    fun_prop
  have hb : Integrable (fun x => B x • A x • P x) μ := by
    refine hF.bdd_smul (((p / δ) ^ p / Real.Gamma p) ^ Fintype.card ι)
      hm.aestronglyMeasurable ?_
    filter_upwards [hne, hpos] with x hx hA0
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 hA0.le)),
      ← div_eq_mul_inv, div_le_iff₀ hA0, hA, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun e _ => (Real.exp_pos _).le) fun e _ => ?_
    calc Real.exp (-(δ * r e x ^ 2)) ≤ (p / δ) ^ p * (1 / r e x ^ 2) ^ p := exp_neg_le hp hδ (hx e)
      _ = _ := by have := (Real.Gamma_pos_of_pos hp).ne'; field_simp
  refine hb.congr ?_
  filter_upwards [hpos] with x hx
  simp only [B, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]

variable [SFinite μ]

/-- For a fixed cut the integrals over the parameters and over the space may be exchanged. -/
theorem integral_prod_cutOff [CompleteSpace E] (hp : 0 < p) (hr : ∀ e, Measurable (r e))
    (hne : ∀ᵐ x ∂μ, ∀ e, r e x ≠ 0)
    (hF : Integrable (fun x => (∏ e, (1 / r e x ^ 2) ^ p * Real.Gamma p) • P x) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, (∏ e, cutOff p δ (r e x)) • (∏ e, (1 / r e x ^ 2) ^ p * Real.Gamma p) • P x ∂μ =
      ∫ s in Set.pi univ fun _ : ι => Icc δ δ⁻¹, ∫ x, (∏ e, kernel p (r e x) (s e)) • P x ∂μ := by
  set ν : Measure (ι → ℝ) := Measure.pi fun _ => volume.restrict (Icc δ δ⁻¹) with hν
  have hbox : (volume : Measure (ι → ℝ)).restrict (Set.pi univ fun _ : ι => Icc δ δ⁻¹) = ν := by
    rw [hν, volume_pi]
    exact Measure.restrict_pi_pi _ _
  rw [hbox]
  have hgauss := integrable_gaussian_smul hp hr hne hF hδ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s : ℝ => s ^ (p - 1)) (s := Icc δ δ⁻¹)
    (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (hδ.trans_le hs.1).ne')
  have hK : Measurable fun z : (ι → ℝ) × X => ∏ e, kernel p (r e z.2) (z.1 e) := by
    unfold kernel
    fun_prop
  have hint : Integrable (Function.uncurry fun (s : ι → ℝ) x =>
      (∏ e, kernel p (r e x) (s e)) • P x) (ν.prod μ) := by
    have hQ : Integrable (fun z : (ι → ℝ) × X =>
        (1 : ℝ) • Real.exp (-(∑ e, δ * r e z.2 ^ 2)) • P z.2) (ν.prod μ) :=
      (integrable_const (1 : ℝ)).smul_prod hgauss
    simp only [one_smul] at hQ
    have hB : Measurable fun z : (ι → ℝ) × X =>
        (∏ e, kernel p (r e z.2) (z.1 e)) * Real.exp (∑ e, δ * r e z.2 ^ 2) :=
      hK.mul (by fun_prop)
    have hmem : ∀ᵐ z ∂ν.prod μ, ∀ e, z.1 e ∈ Icc δ δ⁻¹ := by
      refine Measure.quasiMeasurePreserving_fst.ae (p := fun s : ι → ℝ => ∀ e, s e ∈ Icc δ δ⁻¹) ?_
      rw [ae_all_iff]
      exact fun e => (Measure.quasiMeasurePreserving_eval (fun _ : ι => _) e).ae
        (ae_restrict_mem measurableSet_Icc)
    refine (hQ.bdd_smul (∏ _e : ι, C) hB.aestronglyMeasurable ?_).congr ?_
    · filter_upwards [hmem] with z hz
      rw [Real.exp_sum, ← Finset.prod_mul_distrib, norm_prod]
      refine Finset.prod_le_prod (fun e _ => norm_nonneg _) fun e _ => ?_
      rw [kernel, mul_assoc, ← Real.exp_add, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖z.1 e ^ (p - 1)‖ * Real.exp (-(r e z.2 ^ 2 * z.1 e) + δ * r e z.2 ^ 2)
          ≤ ‖z.1 e ^ (p - 1)‖ * 1 := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_) (norm_nonneg _)
            nlinarith [sq_nonneg (r e z.2), (hz e).1]
        _ ≤ C := by rw [mul_one]; exact hC _ (hz e)
    · refine Eventually.of_forall fun z => ?_
      simp only [Function.uncurry, Pi.smul_apply', smul_smul]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hne] with x hx
  rw [smul_smul, ← Finset.prod_mul_distrib, integral_smul_const, hν,
    integral_fintype_prod_eq_prod (fun e s => kernel p (r e x) s)]
  exact congrArg (· • P x) (Finset.prod_congr rfl fun e _ => cutOff_mul hp (hx e) δ)

/-- **The vanishing criterion.**  If all Gaussian integrals vanish, so does the uncut integral. -/
theorem integral_eq_zero_of_gaussian [CompleteSpace E] (hp : 0 < p) (hr : ∀ e, Measurable (r e))
    (hne : ∀ᵐ x ∂μ, ∀ e, r e x ≠ 0)
    (hF : Integrable (fun x => (∏ e, (1 / r e x ^ 2) ^ p * Real.Gamma p) • P x) μ)
    (h0 : ∀ s : ι → ℝ, (∀ e, 0 < s e) →
      ∫ x, Real.exp (-(∑ e, r e x ^ 2 * s e)) • P x ∂μ = 0) :
    ∫ x, (∏ e, (1 / r e x ^ 2) ^ p * Real.Gamma p) • P x ∂μ = 0 := by
  refine tendsto_nhds_unique (tendsto_integral_prod_cutOff hp hr hne hF)
    (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [integral_prod_cutOff hp hr hne hF hδ]
  symm
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have hker : ∀ x, (∏ e, kernel p (r e x) (s e)) • P x =
      (∏ e, s e ^ (p - 1)) • Real.exp (-(∑ e, r e x ^ 2 * s e)) • P x := fun x => by
    rw [smul_smul, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    rfl
  simp only [hker, integral_smul, h0 s fun e => hδ.trans_le (hs e (mem_univ e)).1, smul_zero]

end QuantisationTheory.BVBFV.Schwinger
