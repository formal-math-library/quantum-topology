import Canon.Models.QuantumSl2H.RibbonABSl2
import Canon.Models.QuantumSl2H.PBW

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAB

theorem sep_hU_tmul_eU_ne : hU ⊗ₜ[ℚ] eU ≠ eU ⊗ₜ[ℚ] hU := by
  intro h
  have ph : pbwBasis (0, 1, 0) = hU := by simp [pbwBasis_apply]
  have pe : pbwBasis (0, 0, 1) = eU := by simp [pbwBasis_apply]
  rw [← ph, ← pe, ← Module.Basis.tensorProduct_apply,
    ← Module.Basis.tensorProduct_apply] at h
  have := (pbwBasis.tensorProduct pbwBasis).injective h
  simp at this

theorem coeff_one_tensorEquiv (a b : UU) :
    coeff 1 (tensorEquiv (ιc _ (a ⊗ₜ b))) =
      coeff 0 a ⊗ₜ[ℚ] coeff 1 b + coeff 1 a ⊗ₜ[ℚ] coeff 0 b := by
  rw [coeff_tensorEquiv_of]
  simp [Finset.Nat.sum_antidiagonal_succ]

theorem coeff_zero_Kinv : coeff 0 Kinv = 1 := by simp [expH]

theorem coeff_one_Kinv : coeff 1 Kinv = (-1 / 8 : ℚ) • hU := by simp [expH]

theorem coeff_zero_KinvE : coeff 0 (Kinv * E) = eU := by
  rw [show E = C eU from rfl, coeff_mul_C, coeff_zero_Kinv, one_mul]

theorem coeff_one_KinvE : coeff 1 (Kinv * E) = (-1 / 8 : ℚ) • (hU * eU) := by
  rw [show E = C eU from rfl, coeff_mul_C, coeff_one_Kinv, smul_mul_assoc]

variable {𝓗 : TopologicalHopfAlgebra ℚ UU}

/-- Separation: `Δ(S E) ≠ (S ⊗ S)(Δ E)` at `𝕌`. -/
theorem comul_antipode_E_ne (hC : ComulGen 𝓗) (hS : RibbonAlg.AntipodeHyp 𝓗) :
    𝓗.comul (𝓗.antipode E) ≠ map (sS 𝓗) (𝓗.comul E) := by
  intro h
  rw [comul_antipode_E hC hS, hC.E, map_of', map_of', map_of', ← sub_eq_zero, ← map_sub] at h
  have e : sS 𝓗 ((TensorProduct.comm ℚ⟦X⟧ UU UU).toLinearMap (E ⊗ₜ 1 + K ⊗ₜ E)) -
      sS 𝓗 (E ⊗ₜ 1 + K ⊗ₜ E) =
      (-(Kinv * E)) ⊗ₜ (Kinv - 1) + (1 - Kinv) ⊗ₜ (-(Kinv * E)) := by
    simp only [map_add, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul]
    rw [antipode_one', hS.gen.2.1, antipode_K hS, tmul_sub, sub_tmul]
    abel
  rw [e, map_add] at h
  have h1 := congrArg (fun z => coeff 1 (tensorEquiv z)) h
  simp only [map_add, coeff_one_tensorEquiv, map_zero] at h1
  simp only [map_neg, map_sub, coeff_zero_Kinv, coeff_one_Kinv, coeff_zero_KinvE,
    coeff_one_KinvE, coeff_one, if_true, one_ne_zero, if_false, sub_self, zero_sub, sub_zero,
    tmul_zero, zero_tmul, add_zero, zero_add, tmul_neg, neg_tmul, neg_neg, tmul_smul,
    smul_zero, neg_zero] at h1
  rw [← smul_tmul', smul_neg, ← sub_eq_neg_add] at h1
  have h2 : (-1 / 8 : ℚ) • (hU ⊗ₜ[ℚ] eU - eU ⊗ₜ[ℚ] hU) = 0 := by
    rw [smul_sub]
    exact h1
  rw [smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · exact sep_hU_tmul_eU_ne (sub_eq_zero.mp h2)

end RibbonAB

end UhSl2
