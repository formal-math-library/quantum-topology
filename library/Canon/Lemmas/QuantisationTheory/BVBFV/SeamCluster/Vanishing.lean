/-
The integral of the round forms over a seam cluster is zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamCluster.Extraction
import Canon.Lemmas.QuantisationTheory.BVBFV.Schwinger.Dominated

/-!
# Seam clusters integrate to zero

A cluster at a seam of a surface has two horizontal coordinates `u₀`, `u₁` for each of its free
vertices and any normal coordinates `t`.  The edge `e` carries the round two-form at
`v_e = ((B u₀)_e, (B u₁)_e, τ_e t)`, that is the form `ρ_e` over `|v_e| ^ 3`.  If the cluster has
a cycle and the top coefficient of the product over the edges is integrable, its integral is
zero, whatever the normal functions and their differentials are.

## Main definitions

* `QuantisationTheory.BVBFV.SeamCluster.edgeLength`: the number `|v_e|`.

## Main results

* `QuantisationTheory.BVBFV.SeamCluster.integral_gaussian_twoForms_eq_zero`: with Gaussian weights.
* `QuantisationTheory.BVBFV.SeamCluster.integral_roundForms_eq_zero`: the round forms.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Matrix
open QuantisationTheory.BVBFV.GaussianSector QuantisationTheory.BVBFV.Schwinger

noncomputable section

namespace QuantisationTheory.BVBFV.SeamCluster

variable {E : Type*} [Ring E] [Algebra ℝ E] {m l : ℕ}

/-- The length of the vector of an edge. -/
def edgeLength (B : Matrix (Fin (m + l)) (Fin m) ℝ) (u₀ u₁ : Fin m → ℝ) (τ : Fin (m + l) → ℝ)
    (e : Fin (m + l)) : ℝ :=
  √((B *ᵥ u₀) e ^ 2 + (B *ᵥ u₁) e ^ 2 + τ e ^ 2)

/-- The Gaussian exponent of one component. -/
theorem dotProduct_mulVec_weights (B : Matrix (Fin (m + l)) (Fin m) ℝ) (s : Fin (m + l) → ℝ)
    (u : Fin m → ℝ) : u ⬝ᵥ (Bᵀ * diagonal s * B) *ᵥ u = ∑ e, s e * (B *ᵥ u) e ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- **The Gaussian integral over the horizontal coordinates vanishes.** -/
theorem integral_gaussian_twoForms_eq_zero {G : Gen m l → E} (hG : ∀ x y, G x * G y = -(G y * G x))
    {B : Matrix (Fin (m + l)) (Fin m) ℝ} {C : Matrix (Fin (m + l)) (Fin l) ℝ}
    {s : Fin (m + l) → ℝ} (hs : ∀ e, 0 < s e) (hB : Function.Injective B.mulVec)
    (hC : Function.Injective C.mulVec) (hBC : Bᵀ * C = 0)
    (hspan : ∀ y, Bᵀ *ᵥ y = 0 → ∃ x, C *ᵥ x = y) (hl : 0 < l) {φ : E →ₗ[ℝ] ℝ}
    (hdu : ∀ c a, ∀ x ∈ avoiding G {Sum.inl (c, a)}, φ x = 0)
    (hω : ∀ e, ∀ x ∈ avoiding G {Sum.inr (Sum.inr e)}, φ x = 0) (τ : Fin (m + l) → ℝ) :
    ∫ u₀, ∫ u₁, Real.exp (-(∑ e, edgeLength B u₀ u₁ τ e ^ 2 * s e)) *
      φ ((List.ofFn (parameterDiff G)).prod * (List.ofFn (twoForm B G u₀ u₁ τ)).prod) = 0 := by
  obtain ⟨φ', hφ'⟩ := exists_functional_twoForms hG hs hB hC hBC hspan hdu hω τ
  have hA : (Bᵀ * diagonal s * B).PosDef := by
    simpa using (PosDef.diagonal hs).conjTranspose_mul_mul_same hB
  set Φ := horizontalSector (gaussianFunctional hA) (clusterForm B C s (parameterDiff G))
  set c := Real.exp (-(∑ e, τ e ^ 2 * s e))
  have hexp : ∀ u₀ u₁, Real.exp (-(∑ e, edgeLength B u₀ u₁ τ e ^ 2 * s e)) =
      c * (Real.exp (-(u₀ ⬝ᵥ (Bᵀ * diagonal s * B) *ᵥ u₀)) *
        Real.exp (-(u₁ ⬝ᵥ (Bᵀ * diagonal s * B) *ᵥ u₁))) := fun u₀ u₁ => by
    rw [← Real.exp_add, ← Real.exp_add, dotProduct_mulVec_weights, dotProduct_mulVec_weights,
      ← neg_add, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg (fun z => Real.exp (-z)) (Finset.sum_congr rfl fun e _ => ?_)
    rw [edgeLength, Real.sq_sqrt (by positivity)]
    ring
  have hin : ∀ u₀, (∫ u₁, Real.exp (-(∑ e, edgeLength B u₀ u₁ τ e ^ 2 * s e)) *
      φ ((List.ofFn (parameterDiff G)).prod * (List.ofFn (twoForm B G u₀ u₁ τ)).prod)) =
      c * ((φ' ∘ₗ LinearMap.mulRight ℝ Φ) (cycleProduct B C s G u₀) *
        Real.exp (-(u₀ ⬝ᵥ (Bᵀ * diagonal s * B) *ᵥ u₀))) := fun u₀ => by
    have h := apply_horizontalSector hA (clusterForm B C s (parameterDiff G))
      (φ' ∘ₗ LinearMap.mulLeft ℝ (cycleProduct B C s G u₀))
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
    simp only [hexp, hφ', LinearMap.comp_apply, LinearMap.mulRight_apply, Φ, h,
      ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
    simp only [cycleProduct]
    ring
  have hout := apply_horizontalSector hA (clusterForm B C s (parameterDiff G))
    (φ' ∘ₗ LinearMap.mulRight ℝ Φ)
  simp only [hin, integral_const_mul]
  refine mul_eq_zero_of_right _ (hout.symm.trans ?_)
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply,
    horizontalSector_cluster_mul_self hs hB hC hBC hspan hl
      (ω := parameterDiff G) (fun _ _ => hG _ _) hA, map_zero]

/-- **A seam cluster integrates to zero.**  The normal coordinates range over any measure space,
with the differentials of the `τ_e` at each point among the generators there. -/
theorem integral_roundForms_eq_zero {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {G : T → Gen m l → E} (hG : ∀ t x y, G t x * G t y = -(G t y * G t x))
    {B : Matrix (Fin (m + l)) (Fin m) ℝ} {C : Matrix (Fin (m + l)) (Fin l) ℝ}
    (hB : Function.Injective B.mulVec) (hC : Function.Injective C.mulVec) (hBC : Bᵀ * C = 0)
    (hspan : ∀ y, Bᵀ *ᵥ y = 0 → ∃ x, C *ᵥ x = y) (hl : 0 < l) {φ : T → E →ₗ[ℝ] ℝ}
    (hdu : ∀ t c a, ∀ x ∈ avoiding (G t) {Sum.inl (c, a)}, φ t x = 0)
    (hω : ∀ t e, ∀ x ∈ avoiding (G t) {Sum.inr (Sum.inr e)}, φ t x = 0)
    {τ : T → Fin (m + l) → ℝ} (hτ : Measurable τ)
    (hne : ∀ᵐ z : T × ((Fin m → ℝ) × (Fin m → ℝ)) ∂ν.prod volume,
      ∀ e, edgeLength B z.2.1 z.2.2 (τ z.1) e ≠ 0)
    (hint : Integrable (fun z : T × ((Fin m → ℝ) × (Fin m → ℝ)) =>
      (∏ e, (edgeLength B z.2.1 z.2.2 (τ z.1) e)⁻¹ ^ 3) *
        φ z.1 ((List.ofFn (parameterDiff (G z.1))).prod *
          (List.ofFn (twoForm B (G z.1) z.2.1 z.2.2 (τ z.1))).prod)) (ν.prod volume)) :
    ∫ z : T × ((Fin m → ℝ) × (Fin m → ℝ)), (∏ e, (edgeLength B z.2.1 z.2.2 (τ z.1) e)⁻¹ ^ 3) *
      φ z.1 ((List.ofFn (parameterDiff (G z.1))).prod *
        (List.ofFn (twoForm B (G z.1) z.2.1 z.2.2 (τ z.1))).prod) ∂ν.prod volume = 0 := by
  set r : Fin (m + l) → T × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ :=
    fun e z => edgeLength B z.2.1 z.2.2 (τ z.1) e with hr
  set P : T × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ := fun z =>
    φ z.1 ((List.ofFn (parameterDiff (G z.1))).prod *
      (List.ofFn (twoForm B (G z.1) z.2.1 z.2.2 (τ z.1))).prod)
  have hrm : ∀ e, Measurable (r e) := fun e => by
    simp only [hr, edgeLength, mulVec, dotProduct]
    fun_prop
  set γ : ℝ := ∏ _e : Fin (m + l), Real.Gamma (3 / 2)
  have hpow : ∀ z, (∏ e, (1 / r e z ^ 2) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) • P z =
      γ * ((∏ e, (r e z)⁻¹ ^ 3) * P z) := fun z => by
    rw [Finset.prod_mul_distrib, smul_eq_mul]
    have : ∀ e, (1 / r e z ^ 2 : ℝ) ^ (3 / 2 : ℝ) = (r e z)⁻¹ ^ 3 := fun e => by
      rw [one_div, ← inv_pow, ← Real.rpow_natCast_mul (inv_nonneg.2 (show 0 ≤ r e z from Real.sqrt_nonneg _))]
      rw [show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [this]
    ring
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hF : Integrable (fun z => (∏ e, (1 / r e z ^ 2) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) • P z)
      (ν.prod volume) := by
    simp only [hpow]
    exact hint.const_mul γ
  have key := integral_eq_zero_of_gaussian h32 hrm hne hF fun s hs => by
    have hpos : ∀ e, 0 < s e := hs
    obtain ⟨δ, hδ, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e, δ ≤ s e := by
      rcases isEmpty_or_nonempty (Fin (m + l)) with h | h
      · exact ⟨1, one_pos, fun e => h.elim e⟩
      · obtain ⟨e₀, he₀⟩ := Finite.exists_min s
        exact ⟨s e₀, hs e₀, he₀⟩
    have hgauss : Integrable
        (fun z => Real.exp (-(∑ e, r e z ^ 2 * s e)) • P z) (ν.prod volume) := by
      have hb : Measurable fun z =>
          Real.exp (-(∑ e, r e z ^ 2 * s e)) * Real.exp (∑ e, δ * r e z ^ 2) := by fun_prop
      refine ((integrable_gaussian_smul h32 hrm hne hF hδ).bdd_smul 1 hb.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)).congr (Filter.Eventually.of_forall fun z => ?_)
      · rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, Real.exp_le_one_iff,
          neg_add_nonpos_iff]
        exact Finset.sum_le_sum fun e _ => by nlinarith [sq_nonneg (r e z), hδs e]
      · simp only [Pi.smul_apply', smul_smul]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [integral_prod _ hgauss]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgauss.prod_right_ae] with t ht
    rw [Measure.volume_eq_prod] at ht ⊢
    rw [Pi.zero_apply, integral_prod _ ht]
    simp only [r, P, smul_eq_mul]
    exact integral_gaussian_twoForms_eq_zero (hG t) hpos hB hC hBC hspan hl (hdu t) (hω t) (τ t)
  simp only [hpow, integral_const_mul] at key
  exact (mul_eq_zero.1 key).resolve_left
    (Finset.prod_pos fun e _ => Real.Gamma_pos_of_pos h32).ne'

end QuantisationTheory.BVBFV.SeamCluster
