import Canon.Models.QuantumSl2H.HopfComul

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

open HopfAux

/-- The Drinfeld–Jimbo coproduct, transported to `U(sl₂)⟦h⟧`. Through
`𝕌 ⊗̂ 𝕌 ≅ (U ⊗ U)⟦h⟧`. -/
def comul : UU →ₗ[ℚ⟦X⟧] UU ⊗̂[ℚ] UU :=
  tensorEquiv.symm.toLinearMap ∘ₗ (liftU2 comulU).toLinearMap

namespace HopfAux

theorem tensorEquiv_comul (x : UU) : tensorEquiv (comul x) = liftU2 comulU x := by
  simp [comul]

theorem comul_eq_iff (x : UU) (t : UU ⊗[ℚ⟦X⟧] UU) :
    comul x = ιc _ t ↔ liftU2 comulU x = tau t := by
  rw [← tensorEquiv.injective.eq_iff, tensorEquiv_comul, tensorEquiv_of']

end HopfAux

/-- `Δ H = H ⊗ 1 + 1 ⊗ H`. -/
theorem comul_H : comul H = ιc _ (prim H) := by
  rw [comul_eq_iff, tau_prim_H, H, gen, liftU2_C, comulU, Triple.toAlg_h]
  rfl

/-- `Δ E = E ⊗ 1 + K ⊗ E`. -/
theorem comul_E : comul E = ιc _ (E ⊗ₜ 1 + K ⊗ₜ E) := by
  rw [comul_eq_iff, E, gen, liftU2_C, comulU, Triple.toAlg_e]
  rfl

theorem comul_one : comul 1 = ιc _ (1 ⊗ₜ 1) := by
  rw [show (1 : UU) = C 1 from (map_one _).symm, comul_eq_iff, liftU2_C, map_one, tau_tmul,
    Completed.conv_C, ← Algebra.TensorProduct.one_def, map_one]

theorem comul_mul (x y : UU) : comul (x * y) =
    map (LinearMap.mul' ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) (tensor _ _ (comul x ⊗ₜ comul y)) := by
  apply tensorEquiv.injective
  change _ = tensorEquiv (completedMul _ (comul x) (comul y))
  rw [tensorEquiv_completedMul, tensorEquiv_comul, tensorEquiv_comul, tensorEquiv_comul,
    map_mul]

namespace HopfAux

open Deform

/-- Evaluation `R2 → U(sl₂)` at `(H, μ)`, `μ = 4c + 1`. -/
def ev0 : R2 →ₐ[ℚ] U := ev2 hU muU commute_hU_muU

theorem phiScalar_eq : phiScalar = sig2⁻¹ ^ 2 := by
  rw [phiScalar, sig2, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
    PowerSeries.mul_inv_rev, PowerSeries.C_inv, mul_pow, ← map_pow]
  norm_num
  ring

theorem phiSeries_eq :
    phiSeries muU (nu (-1)) = PowerSeries.map (ev0 : R2 →+* U) (Scalar.dq m2 ((x2 - 1) ^ 2)) := by
  ext n
  rw [phiSeries, coeff_mk, coeff_map, Scalar.dq, Scalar.evenSer, coeff_mk, phiCoeff]
  by_cases hn : Even n
  · rw [if_pos hn, if_pos hn]
    obtain ⟨k, rfl⟩ := hn
    rw [show (k + k) / 2 = k by omega]
    simp only [RingHom.coe_coe, map_mul, map_sum, map_pow, map_sub, map_one, AlgHom.commutes]
    rw [Algebra.smul_def, show (8 : ℚ) ^ (k + k) = 64 ^ k by rw [pow_add, ← mul_pow]; norm_num,
      show 2 * k + 2 = k + k + 2 by ring]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev0, ev2_x2, ev2_m2, nu, hA, Nat.add_sub_cancel, map_neg, map_one, ← sub_eq_add_neg]
  · rw [if_neg hn, if_neg hn, map_zero]

/-- `Φ = Φ(H, μ)` is the evaluation of `phi` at `(H, μ)`. -/
theorem Phi_eq : Phi = PowerSeries.map (ev0 : R2 →+* U) (phi x2 m2) := by
  rw [Phi, phi, map_mul, map_map', AlgHom.comp_algebraMap, phiSeries_eq, ← phiScalar_eq,
    Algebra.smul_def]
  rfl

theorem comulU_muU :
    comulU muU = 4 * (dData.f * dData.E) + (dData.Hc + 1) ^ 2 := by
  rw [muU, map_add, map_mul, map_mul, map_ofNat, comulU, Triple.toAlg_f, Triple.toAlg_e, nu, hA,
    map_pow, map_add, Triple.toAlg_h, AlgHom.commutes, map_one]
  rfl

end HopfAux

/-- `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem comul_Fq : comul Fq = ιc _ (Fq ⊗ₜ Kinv + 1 ⊗ₜ Fq) := by
  rw [comul_eq_iff]
  conv_lhs => rw [Fq, map_mul, Fc, gen, liftU2_C, HopfAux.Phi_eq]
  change comulU fU * evR comulU.toRingHom (PowerSeries.map (ev0 : R2 →+* U) (phi x2 m2)) =
    dData.F
  rw [evR_map, comulU, Triple.toAlg_f]
  exact dData.rigF_phi (dTriple.toAlg.comp ev0) (by
    rw [AlgHom.comp_apply, ev0, ev2_x2, Triple.toAlg_h]; rfl) (by
    rw [AlgHom.comp_apply, ev0, ev2_m2, ← comulU, comulU_muU])

/-- The counit `U(sl₂) → ℚ⟦h⟧`, zero on `sl₂`. -/
def HopfAux.counitU : U →ₐ[ℚ] ℚ⟦X⟧ :=
  Triple.toAlg { e := 0, f := 0, h := 0, he := by simp, hf := by simp, ef := by simp }

/-- The counit, `ε(E) = ε(F) = ε(H) = 0`. -/
def counit : UU →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ := liftUQ counitU

/-- `ε` kills the generators. -/
theorem counit_gen : counit E = 0 ∧ counit Fq = 0 ∧ counit H = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [counit, E, gen, liftUQ_C, counitU, Triple.toAlg_e]
  · rw [counit, Fq, map_mul, Fc, gen, liftUQ_C, counitU, Triple.toAlg_f, zero_mul]
  · rw [counit, H, gen, liftUQ_C, counitU, Triple.toAlg_h]

end UhSl2
