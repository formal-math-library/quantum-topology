import Canon.Models.QuantumSl2H.HopfAntipodeSq

noncomputable section

open TensorProduct PowerSeries MulOpposite

namespace UhSl2

namespace HopfAux

open Completed Scalar Deform

theorem phiSeries_eq_one :
    phiSeries muU (nu 1) = PowerSeries.map (ev0 : R2 →+* U) (Scalar.dq m2 ((x2 + 1) ^ 2)) := by
  ext n
  rw [phiSeries, coeff_mk, coeff_map, Scalar.dq, Scalar.evenSer, coeff_mk, phiCoeff]
  by_cases hn : Even n
  · rw [if_pos hn, if_pos hn]
    obtain ⟨k, rfl⟩ := hn
    rw [show (k + k) / 2 = k by omega]
    simp only [RingHom.coe_coe, map_mul, map_sum, map_pow, map_add, map_one,
      AlgHom.commutes]
    rw [Algebra.smul_def, show (8 : ℚ) ^ (k + k) = 64 ^ k by rw [pow_add, ← mul_pow]; norm_num,
      show 2 * k + 2 = k + k + 2 by ring]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev0, ev2_x2, ev2_m2, nu, hA, Nat.add_sub_cancel, map_one]
  · rw [if_neg hn, if_neg hn, map_zero]

/-- `Φ(H + 2, μ)`, the series with `Φ E = E Φ(H + 2, μ)`. -/
theorem Phi2_eq :
    phiScalar • phiSeries muU (nu 1) = PowerSeries.map (ev0 : R2 →+* U) (phi (x2 + 2) m2) := by
  rw [phi, show (x2 + 2 - 1 : R2) = x2 + 1 by ring, map_mul, map_map',
    AlgHom.comp_algebraMap, phiSeries_eq_one, ← phiScalar_eq, Algebra.smul_def]
  rfl

theorem Fq_mul_E :
    Fq * E = C (fU * eU) * PowerSeries.map (ev0 : R2 →+* U) (phi (x2 + 2) m2) := by
  rw [Fq, mul_assoc, Phi_mul_E, ← mul_assoc, Phi2_eq, map_mul]
  rfl

theorem ev0_aeval (y : R2) (z : U) (h : ev0 y = z) (p : Polynomial ℚ) :
    ev0 (Polynomial.aeval y p) = Polynomial.aeval z p := by
  rw [← AlgHom.comp_apply,
    show ev0.comp (Polynomial.aeval y) = Polynomial.aeval z from
      Polynomial.algHom_ext (by simp [h])]

theorem map_aeval_sqP (p : Polynomial ℚ) :
    PowerSeries.map ((Polynomial.aeval (aH p) : Polynomial ℚ →ₐ[ℚ] U) : Polynomial ℚ →+* U)
      sqP = PowerSeries.map (aH : Polynomial ℚ →+* U) (sq p) := by
  rw [sq_eq_map p, map_map', Polynomial.aeval_algHom]
  rfl

/-- The quantum Casimir is `G(μ)`: `F E + s(H + 1)² = G(μ)`. -/
theorem casimir_G :
    Fq * E + PowerSeries.map (aH : Polynomial ℚ →+* U) (sq (Polynomial.X + 1)) =
      substP gPol (C muU) := by
  have h := congrArg (PowerSeries.map (ev0 : R2 →+* U)) (casimir_scalar x2 m2)
  rw [map_add, map_mul, map_C] at h
  have e1 : (ev0 : R2 →+* U) (algebraMap ℚ R2 4⁻¹ * (m2 - (x2 + 1) ^ 2)) = fU * eU := by
    rw [four_fe, RingHom.coe_coe, map_mul, AlgHom.commutes, map_sub, map_pow, map_add, map_one,
      ev0, ev2_x2, ev2_m2, nu, hA, map_one, Algebra.smul_def]
    norm_num
  have e2 : PowerSeries.map (ev0 : R2 →+* U) (sq (x2 + 1)) =
      PowerSeries.map (aH : Polynomial ℚ →+* U) (sq (Polynomial.X + 1)) := by
    rw [← map_aeval_sqP, sq_eq_map (x2 + 1)]
    ext n
    rw [coeff_map, coeff_map, coeff_map]
    exact ev0_aeval _ _ (by simp [ev0, ev2_x2]) _
  have e3 : PowerSeries.map (ev0 : R2 →+* U) (gSer m2) = substP gPol (C muU) := by
    rw [substP_C_right, gPol, ← Polynomial.aeval_X (R := ℚ) m2, ← map_gSer]
    ext n
    rw [coeff_map, coeff_map, coeff_map]
    exact ev0_aeval _ _ (by simp [ev0, ev2_m2]) _
  rw [e1, e2, e3] at h
  rw [Fq_mul_E]
  exact h

theorem sq_one_sub : sq (-Polynomial.X + 1 : Polynomial ℚ) = sq (Polynomial.X - 1) := by
  rw [sq, sq, show (-Polynomial.X + 1 : Polynomial ℚ) ^ 2 = (Polynomial.X - 1) ^ 2 by ring]

theorem map_sq_sub :
    PowerSeries.map (aH : Polynomial ℚ →+* U) (sq (Polynomial.X + 1)) =
      PowerSeries.map (aH : Polynomial ℚ →+* U) (sq (Polynomial.X - 1)) + cartanQuotient := by
  rw [← map_cqP_eq, cqP, ← sq_sub_sq, map_sub]
  abel

theorem unopS_cas : unopS sData.cas = substP gPol (C muU) := by
  have hE : unopS sData.E = -(Kinv * E) := unopS_opS _
  have hF : unopS sData.F = -(Fq * K) := unopS_opS _
  have hH : unopS sData.Hc = -H := unopS_Cneg
  have hs : -H + 1 = C (aH (-Polynomial.X + 1)) := by
    rw [map_add, map_neg, Polynomial.aeval_X, map_one, map_add, map_neg, map_one]; rfl
  have hEF : E * Fq = Fq * E + cartanQuotient := by rw [← E_mul_Fq]; abel
  rw [QData.cas, QData.sqv, unopS_add, unopS_mul, unopS_substP, unopS_add, unopS_one, hE, hF, hH,
    hs, substP_C_right, map_aeval_sqP, sq_one_sub, ← casimir_G, map_sq_sub, neg_mul_neg,
    show Kinv * E * (Fq * K) = Kinv * (E * Fq) * K by noncomm_ring, Kinv_EF_K, hEF]
  abel

end HopfAux

open HopfAux Deform

/-- `S(μ) = μ` for `μ = 4fe + (H + 1)²`. -/
theorem antipode_muU : antipode (C muU) = C muU := by
  rw [antipode_apply, antipodeAlg_C, antipodeU_muU, sData.rigF_mu, QData.mu, unopS_substP,
    unopS_cas, gInv_gPol]

/-- `S(c) = c` for the classical Casimir `c = fe + H(H + 2)/4 = (μ - 1)/4` (`cU`). -/
theorem antipode_cU :
    antipode (C ((1 / 4 : ℚ) • (muU - 1))) = C ((1 / 4 : ℚ) • (muU - 1)) := by
  have e : (C ((1 / 4 : ℚ) • (muU - 1)) : UU) = (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (C muU - 1) := by
    rw [Algebra.smul_def (1 / 4 : ℚ), map_mul, map_sub, map_one, Algebra.smul_def]
    congr 1
    change _ = PowerSeries.map (algebraMap ℚ U) (C (1 / 4 : ℚ))
    rw [map_C]
  rw [e, map_smul, map_sub, antipode_muU, antipode_one]

end UhSl2
