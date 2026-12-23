import Canon.Models.QuantumSl2H.HopfAntipodeOp

noncomputable section

open TensorProduct PowerSeries MulOpposite

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace HopfAux

open Completed Scalar

theorem expQ_eq (c : ℚ) : expQ c = rescale c (exp ℚ) := by
  ext n
  simp [expQ, coeff_rescale, coeff_exp, div_eq_mul_inv]

theorem expQ_mul_expQ (a b : ℚ) : expQ a * expQ b = expQ (a + b) := by
  rw [expQ_eq, expQ_eq, expQ_eq, exp_mul_exp_eq_exp_add]

theorem expQ_zero : expQ 0 = 1 := by
  ext n
  rcases n with _ | n <;> simp [expQ, coeff_one]

theorem divX_neg {R : Type*} [Ring R] (p : R⟦X⟧) : divX (-p) = -divX p := by
  ext n; simp [divX]

/-- `cq` is odd. -/
theorem cq_neg {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) : cq (-x) = -cq x := by
  have h : sh (-x) = -sh x := by
    simp only [sh, mul_neg, neg_neg, neg_sub]
  rw [cq, cq, h, divX_neg, mul_neg]

/-- `cq(-H) = -(K - K⁻¹)/(v - v⁻¹)`. -/
theorem map_cqP_neg :
    PowerSeries.map ((Polynomial.aeval (-hU) : Polynomial ℚ →ₐ[ℚ] U) : Polynomial ℚ →+* U) cqP =
      -cartanQuotient := by
  have h := map_cq (Polynomial.aeval (-hU)) (-Polynomial.X) (by simp)
  rw [cq_neg, map_neg] at h
  rw [← h, neg_neg]

theorem K_mul_E : K * E = E * K * algebraMap ℚ⟦X⟧ UU (expQ (1 / 4)) := by
  have h := expH_mul_E (1 / 8)
  rw [show (2 : ℚ) * (1 / 8) = 1 / 4 by norm_num] at h
  exact h

theorem K_mul_Kinv : K * Kinv = 1 := by
  rw [expH_mul_expH]; norm_num [expH_zero]

theorem Kinv_mul_K : Kinv * K = 1 := by
  rw [expH_mul_expH]; norm_num [expH_zero]

theorem K_mul_EF : K * (E * Fq) = E * Fq * K := by
  have hc : algebraMap ℚ⟦X⟧ UU (expQ (-1 / 4)) * algebraMap ℚ⟦X⟧ UU (expQ (1 / 4)) = 1 := by
    rw [← map_mul, expQ_mul_expQ]; norm_num [expQ_zero]
  calc K * (E * Fq) = E * (K * Fq) * algebraMap ℚ⟦X⟧ UU (expQ (1 / 4)) := by
        rw [← mul_assoc, K_mul_E, mul_assoc (E * K), Algebra.commutes, ← mul_assoc,
          mul_assoc E K Fq]
    _ = E * Fq * K * (algebraMap ℚ⟦X⟧ UU (expQ (-1 / 4)) *
          algebraMap ℚ⟦X⟧ UU (expQ (1 / 4))) := by
        rw [K_mul_Fq]; simp only [mul_assoc]
    _ = E * Fq * K := by rw [hc, mul_one]

theorem Kinv_EF_K : Kinv * (E * Fq) * K = E * Fq := by
  rw [mul_assoc, ← K_mul_EF, ← mul_assoc, Kinv_mul_K, one_mul]

theorem H_eq : H = C hU := rfl

theorem unopS_Cneg : unopS (C (op (-hU))) = -H := by
  rw [unopS_C, unop_op, map_neg]; rfl

theorem rel_sE : -(Kinv * E) * -H = (-H + 2) * -(Kinv * E) := by
  have h1 : Kinv * H = H * Kinv := (commute_H_expH _).eq.symm
  have h2 : H * E = E * H + 2 * E := by rw [← H_mul_E]; abel
  calc -(Kinv * E) * -H = Kinv * (E * H) := by noncomm_ring
    _ = Kinv * (H * E - 2 * E) := by rw [h2]; abel_nf
    _ = (-H + 2) * -(Kinv * E) := by
        rw [mul_sub, ← mul_assoc, h1]; noncomm_ring

theorem rel_sF : -(Fq * K) * -H = (-H - 2) * -(Fq * K) := by
  have h1 : K * H = H * K := (commute_H_expH _).eq.symm
  have h2 : Fq * H = H * Fq + 2 * Fq := by
    have := H_mul_Fq; rw [sub_eq_iff_eq_add] at this; rw [this]; noncomm_ring
  calc -(Fq * K) * -H = Fq * (K * H) := by noncomm_ring
    _ = (Fq * H) * K := by rw [h1]; noncomm_ring
    _ = (-H - 2) * -(Fq * K) := by rw [h2]; noncomm_ring

theorem rel_sEF : Fq * K * (Kinv * E) - Kinv * E * (Fq * K) = -cartanQuotient := by
  have h1 : Fq * K * (Kinv * E) = Fq * E := by
    rw [mul_assoc, ← mul_assoc K, K_mul_Kinv, one_mul]
  have h2 : Kinv * E * (Fq * K) = E * Fq := by
    rw [← Kinv_EF_K]; noncomm_ring
  rw [h1, h2, ← E_mul_Fq]; abel

section Rigid

attribute [local instance] Completed.psAlgebra Completed.isAdicComplete

/-- The relations of `U_h(sl₂)` for `H' = -H`, `E' = -K⁻¹E`, `F' = -FK` in `Uᵐᵒᵖ⟦h⟧`. -/
def sData : QData Uᵐᵒᵖ where
  h0 := op (-hU)
  E := opS (-(Kinv * E))
  F := opS (-(Fq * K))
  hE := unopS_injective (by
    rw [unopS_mul, unopS_mul, unopS_add, unopS_opS, unopS_Cneg, unopS_ofNat]; exact rel_sE)
  hF := unopS_injective (by
    rw [unopS_mul, unopS_mul, unopS_sub, unopS_opS, unopS_Cneg, unopS_ofNat]; exact rel_sF)
  hEF := unopS_injective (by
    rw [unopS_sub, unopS_mul, unopS_mul, unopS_opS, unopS_opS, unopS_substP, unopS_Cneg,
      H_eq, ← map_neg, substP_C_right, map_cqP_neg, neg_mul, mul_neg, neg_mul, mul_neg,
      neg_neg, neg_neg, rel_sEF])

/-- The `sl₂`-triple `(S e, S f, S h)` in `Uᵐᵒᵖ⟦h⟧`. -/
def sTriple : Triple UUo where
  e := sData.E
  f := sData.f
  h := C (op (-hU))
  he := by
    have := sData.hE
    change C (op (-hU)) * sData.E = sData.E * (C (op (-hU)) + 2) at this
    rw [this, mul_add]; noncomm_ring
  hf := sData.rigF_hf
  ef := sData.rigF_ef

/-- `S` on `U(sl₂)`, as a `ℚ`-algebra map `U → Uᵐᵒᵖ⟦h⟧`. -/
def antipodeU : U →ₐ[ℚ] UUo := sTriple.toAlg

theorem antipodeU_apply_algebraMap (q : ℚ) :
    antipodeU (algebraMap ℚ U q) = algebraMap ℚ⟦X⟧ UUo (C q) := by
  rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
  change _ = PowerSeries.map (algebraMap ℚ Uᵐᵒᵖ) (C q)
  rw [map_C]

/-- `S` as a `ℚ⟦h⟧`-algebra map `𝕌 → Uᵐᵒᵖ⟦h⟧`. -/
def antipodeAlg : UU →ₐ[ℚ⟦X⟧] UUo :=
  liftU antipodeU.toRingHom antipodeU_apply_algebraMap

theorem antipodeAlg_C (u : U) : antipodeAlg (C u) = antipodeU u :=
  liftU_C _ _ u

/-- `S = unopS ∘ antipodeAlg`, a `ℚ⟦h⟧`-linear map `𝕌 → 𝕌`. -/
def antipodeLin : UU →ₗ[ℚ⟦X⟧] UU := unopL ∘ₗ antipodeAlg.toLinearMap

theorem antipodeU_muU :
    antipodeU Deform.muU = 4 * (sData.f * sData.E) + (sData.Hc + 1) ^ 2 := by
  rw [Deform.muU, map_add, map_mul, map_mul, map_ofNat, antipodeU, Triple.toAlg_f,
    Triple.toAlg_e, Deform.nu, Deform.hA, map_pow, map_add, Triple.toAlg_h, AlgHom.commutes,
    map_one]
  rfl

theorem antipodeAlg_Fq : antipodeAlg Fq = sData.F := by
  conv_lhs => rw [Fq, map_mul, Fc, gen, antipodeAlg_C, HopfAux.Phi_eq]
  change antipodeU fU * evR antipodeU.toRingHom
    (PowerSeries.map (ev0 : R2 →+* U) (phi x2 m2)) = sData.F
  rw [evR_map, antipodeU, Triple.toAlg_f]
  exact sData.rigF_phi (sTriple.toAlg.comp ev0) (by
    rw [AlgHom.comp_apply, ev0, ev2_x2, Triple.toAlg_h]; rfl) (by
    rw [AlgHom.comp_apply, ev0, ev2_m2, ← antipodeU, antipodeU_muU])

end Rigid

end HopfAux

open HopfAux

/-- The antipode of `U_h(sl₂)`: the anti-automorphism with `S(H) = -H`, `S(E) = -K⁻¹E`,
`S(F) = -FK`. -/
def antipode : UU →ₗ[ℚ⟦X⟧] UU := antipodeLin

theorem antipode_apply (x : UU) : antipode x = unopS (antipodeAlg x) := rfl

/-- `S(xy) = S(y) S(x)`. -/
theorem antipode_mul (x y : UU) : antipode (x * y) = antipode y * antipode x := by
  rw [antipode_apply, map_mul, unopS_mul]; rfl

/-- `S(1) = 1`. -/
theorem antipode_one : antipode 1 = 1 := by
  rw [antipode_apply, map_one, unopS_one]

/-- `S(H) = -H`, `S(E) = -K⁻¹E`, `S(F) = -FK`. -/
theorem antipode_gen :
    antipode H = -H ∧ antipode E = -(Kinv * E) ∧ antipode Fq = -(Fq * K) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [antipode_apply, H_eq, antipodeAlg_C, antipodeU, Triple.toAlg_h]
    exact unopS_Cneg
  · rw [antipode_apply, E, gen, antipodeAlg_C, antipodeU, Triple.toAlg_e]
    exact unopS_opS _
  · rw [antipode_apply, antipodeAlg_Fq]
    exact unopS_opS _

end UhSl2
