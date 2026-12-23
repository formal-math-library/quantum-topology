import Canon.Models.QuantumSl2H.Fields
import Canon.Models.QuantumSl2H.PBW
import Canon.Models.QuantumSl2H.DeformSep
import Canon.Models.QuantumSl2H.RibbonABSep

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace Witness

theorem pbw_h : pbwBasis (0, 1, 0) = hU := by simp [pbwBasis_apply]

theorem pbw_e : pbwBasis (0, 0, 1) = eU := by simp [pbwBasis_apply]

theorem pbw_f : pbwBasis (1, 0, 0) = fU := by simp [pbwBasis_apply]

/-- `H ⊗ E ≠ E ⊗ H` in `U ⊗ U`. -/
theorem hU_tmul_eU_ne : hU ⊗ₜ[ℚ] eU ≠ eU ⊗ₜ[ℚ] hU := by
  intro h
  rw [← pbw_h, ← pbw_e, ← Module.Basis.tensorProduct_apply,
    ← Module.Basis.tensorProduct_apply] at h
  have := (pbwBasis.tensorProduct pbwBasis).injective h
  simp at this

/-- `t = Σ aᵢ ⊗ bᵢ ≠ 0` in `U ⊗ U`: its `H ⊗ H` coordinate is `1/8`. -/
theorem casimir_ne_zero :
    ∑ i, ι ℚ (casimirLeft i) ⊗ₜ[ℚ] ι ℚ (casimirRight i) ≠ 0 := by
  have e : ∑ i, ι ℚ (casimirLeft i) ⊗ₜ[ℚ] ι ℚ (casimirRight i) =
      (1 / 8 : ℚ) • (pbwBasis.tensorProduct pbwBasis) ((0, 1, 0), (0, 1, 0)) +
        (1 / 4 : ℚ) • (pbwBasis.tensorProduct pbwBasis) ((0, 0, 1), (1, 0, 0)) +
        (1 / 4 : ℚ) • (pbwBasis.tensorProduct pbwBasis) ((1, 0, 0), (0, 0, 1)) := by
    simp [Fin.sum_univ_three, casimirLeft, casimirRight, pbw_h, pbw_e, pbw_f, tmul_smul]
  rw [e]
  intro h
  have := congrArg (fun z => (pbwBasis.tensorProduct pbwBasis).repr z ((0, 1, 0), (0, 1, 0))) h
  simp at this

theorem coeff_one_comul_E :
    coeff 1 (tensorEquiv (ιc _ (E ⊗ₜ[ℚ⟦X⟧] (1 : UU) + K ⊗ₜ E))) =
      (1 / 8 : ℚ) • (hU ⊗ₜ[ℚ] eU) := by
  rw [map_add, map_add, map_add, coeff_tensorEquiv_of, coeff_tensorEquiv_of]
  simp [Finset.Nat.sum_antidiagonal_succ, expH, gen, coeff_C, coeff_one, smul_tmul']

end Witness

open Witness

/-- `Δ` is not cocommutative and `R₂₁ R ≠ 1`. -/
theorem separation :
    map (TensorProduct.comm _ UU UU).toLinearMap (hopf.comul E) ≠ hopf.comul E ∧
      rr ≠ AdicCompletion.of 𝔥 _ (1 : UU ⊗[ℚ⟦X⟧] UU) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun z => coeff 1 (tensorEquiv z)) h
    simp only [tensorEquiv_map_comm, coeff_map] at h1
    change (Algebra.TensorProduct.comm ℚ U U).toRingHom (coeff 1 (tensorEquiv (comul E))) =
      coeff 1 (tensorEquiv (comul E)) at h1
    rw [comul_E, Witness.coeff_one_comul_E] at h1
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, map_smul, Algebra.TensorProduct.comm_tmul] at h1
    exact Witness.hU_tmul_eU_ne
      (smul_right_injective _ (by norm_num : (1 / 8 : ℚ) ≠ 0) h1).symm
  · have h2 := rMatrix_classical
    rw [h, eval_eq_iff_coeff] at h2
    have h3 := h2 1 (by norm_num)
    rw [Algebra.TensorProduct.one_def, ← map_one (C (R := U)), tensorEquiv_of_C, map_add,
      map_add, map_smul, map_smul, tensorEquiv_of_C, map_sum, map_sum, map_add] at h3
    simp only [tensorEquiv_of_C, coeff_C] at h3
    erw [Completed.smul_def'] at h3
    simp only [map_X, coeff_succ_X_mul, map_sum, coeff_C, if_true, one_ne_zero, if_false,
      zero_add] at h3
    exact Witness.casimir_ne_zero h3.symm

end UhSl2
