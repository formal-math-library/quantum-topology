import Canon.Models.QuantumSl2H.HopfTriple
import Canon.Models.QuantumSl2H.HopfRigid
import Canon.Models.QuantumSl2H.Deform

noncomputable section

open TensorProduct PowerSeries

namespace UhSl2

namespace HopfAux

open Completed Deform

theorem commute_of_coeff {A : Type*} [Ring A] {a b : A⟦X⟧}
    (h : ∀ i j, Commute (coeff i a) (coeff j b)) : Commute a b := by
  change _ = _
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => (h p.2 p.1).eq

theorem commute_hU_coeff_expH (s : ℚ) (n : ℕ) : Commute hU (coeff n (expH s)) := by
  rw [expH, coeff_mk]
  exact ((Commute.refl hU).pow_right n).smul_right _

theorem commute_hU_coeff_Phi (n : ℕ) : Commute hU (coeff n Phi) := by
  have h := congrArg (coeff n) H_mul_Phi
  rwa [H, gen, coeff_C_mul, coeff_mul_C] at h

theorem commute_H_expH (s : ℚ) : Commute H (expH s) :=
  commute_of_coeff fun i j => by
    rw [H, gen, coeff_C]
    split_ifs
    · exact commute_hU_coeff_expH s j
    · exact Commute.zero_left _

theorem commute_expH_Phi (s : ℚ) : Commute (expH s) Phi :=
  commute_of_coeff fun i j => by
    rw [expH, coeff_mk]
    exact ((commute_hU_coeff_Phi j).pow_left i).smul_left _

/-- `K F = v⁻² F K`. -/
theorem K_mul_Fq : K * Fq = Fq * K * algebraMap ℚ⟦X⟧ UU (expQ (-1 / 4)) := by
  have h := expH_mul_Fc (1 / 8)
  rw [show (-2 : ℚ) * (1 / 8) = -1 / 4 by norm_num] at h
  rw [Fq, ← mul_assoc, h, mul_assoc (Fc * K), Algebra.commutes, ← mul_assoc,
    mul_assoc Fc K Phi, (commute_expH_Phi _).eq, ← mul_assoc]

/-- `K⁻¹ E = v⁻² E K⁻¹`. -/
theorem Kinv_mul_E : Kinv * E = E * Kinv * algebraMap ℚ⟦X⟧ UU (expQ (-1 / 4)) := by
  have h := expH_mul_E (-1 / 8)
  rw [show (2 : ℚ) * (-1 / 8) = -1 / 4 by norm_num] at h
  exact h

/-- `E ⊗ 1 + K ⊗ E`. -/
def dE2 : UU ⊗[ℚ⟦X⟧] UU := E ⊗ₜ 1 + K ⊗ₜ E

/-- `F ⊗ K⁻¹ + 1 ⊗ F`. -/
def dF2 : UU ⊗[ℚ⟦X⟧] UU := Fq ⊗ₜ Kinv + 1 ⊗ₜ Fq

theorem H_mul_E' : H * E = E * H + E + E := by
  rw [add_assoc, ← two_mul, ← H_mul_E]; abel

theorem H_mul_Fq' : H * Fq + Fq + Fq = Fq * H := by
  have h := H_mul_Fq
  rw [sub_eq_iff_eq_add] at h
  rw [add_assoc, ← two_mul, h]; abel

theorem rel_HE : prim H * dE2 = dE2 * prim H + dE2 + dE2 := by
  simp only [prim, dE2, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, H_mul_E', (commute_H_expH _).eq, add_tmul, tmul_add]
  abel

theorem rel_HF : prim H * dF2 + dF2 + dF2 = dF2 * prim H := by
  simp only [prim, dF2, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, ← H_mul_Fq', (commute_H_expH _).eq, add_tmul, tmul_add]
  abel

theorem rel_EF : dE2 * dF2 - dF2 * dE2 = cartanQuotient ⊗ₜ Kinv + K ⊗ₜ cartanQuotient := by
  have hEF : E * Fq = Fq * E + cartanQuotient := by rw [← E_mul_Fq]; abel
  simp only [dE2, dF2, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, hEF, K_mul_Fq, Kinv_mul_E, add_tmul, tmul_add]
  rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def,
    smul_tmul]
  abel

/-- `τ : 𝕌 ⊗ 𝕌 → (U ⊗ U)⟦h⟧`, `a ⊗ b ↦ Σ hⁱ⁺ʲ aᵢ ⊗ bⱼ` (`approx2`). -/
def tau : UU ⊗[ℚ⟦X⟧] UU →ₗ[ℚ⟦X⟧] UU2 := approx2.toFun

theorem tau_tmul (a b : UU) : tau (a ⊗ₜ b) = conv U U a b := rfl

theorem tau_mul (s t : UU ⊗[ℚ⟦X⟧] UU) : tau (s * t) = tau s * tau t := approx2_toFun_mul s t

theorem tensorEquiv_of' (t : UU ⊗[ℚ⟦X⟧] UU) : tensorEquiv (AdicCompletion.of _ _ t) = tau t :=
  Approx.equiv_of _ t

/-- `H ⊗ 1 + 1 ⊗ H ∈ U ⊗ U`. -/
abbrev h2 : U ⊗[ℚ] U := hU ⊗ₜ 1 + 1 ⊗ₜ hU

theorem tau_prim_H : tau (prim H) = C h2 := by
  rw [prim, map_add, tau_tmul, tau_tmul, H, gen, ← map_one (C (R := U)), conv_C, conv_C,
    map_add]

section Bridge

open Scalar

theorem cq_mul_sh_one {R : Type*} [CommRing R] [Algebra ℚ R] (z : R) :
    cq z * sh 1 = sh z := by
  have hd : (divX vDiff)⁻¹ * divX vDiff = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_divX_vDiff]; norm_num)
  have hv : vDiff = X * divX vDiff :=
    (Scalar.X_mul_divX _ (by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact Deform.coeff_zero_vDiff)).symm
  rw [← map_vDiff, hv, cq, map_mul, map_X]
  calc PowerSeries.map (algebraMap ℚ R) (divX vDiff)⁻¹ * divX (sh z) *
        (X * PowerSeries.map (algebraMap ℚ R) (divX vDiff)) =
      PowerSeries.map (algebraMap ℚ R) ((divX vDiff)⁻¹ * divX vDiff) * (X * divX (sh z)) := by
        rw [map_mul]; ring
    _ = sh z := by rw [hd, map_one, one_mul, Scalar.X_mul_divX _ (constantCoeff_sh z)]

theorem cq_add {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) :
    cq x * ex (-(algebraMap ℚ R 8⁻¹ * y)) + ex (algebraMap ℚ R 8⁻¹ * x) * cq y = cq (x + y) := by
  set a := algebraMap ℚ R 8⁻¹
  have hu : IsUnit (PowerSeries.map (algebraMap ℚ R) (divX vDiff)) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_divX_vDiff]
    exact (isUnit_iff_ne_zero.2 (by norm_num)).map _
  have hs : sh (1 : R) = X * PowerSeries.map (algebraMap ℚ R) (divX vDiff) := by
    rw [← map_vDiff, ← map_X (algebraMap ℚ R), ← map_mul, Scalar.X_mul_divX _ (by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact Deform.coeff_zero_vDiff)]
  have key : (cq x * ex (-(a * y)) + ex (a * x) * cq y) * sh 1 = cq (x + y) * sh 1 := by
    rw [add_mul, mul_right_comm, cq_mul_sh_one, mul_assoc, cq_mul_sh_one, cq_mul_sh_one]
    simp only [sh, sub_mul, mul_sub, ex_mul_ex]
    rw [show a * x + a * y = a * (x + y) by ring,
      show -(a * x) + -(a * y) = -(a * (x + y)) by ring]
    ring
  rw [hs, ← mul_assoc, ← mul_assoc] at key
  have := hu.mul_left_inj.1 key
  exact X_mul_cancel (by rw [mul_comm X, this, mul_comm])

theorem cq_add' {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) :
    cq x * ex (algebraMap ℚ R (-1 / 8) * y) + ex (algebraMap ℚ R (1 / 8) * x) * cq y =
      cq (x + y) := by
  rw [show (-1 / 8 : ℚ) = -8⁻¹ by norm_num, show (1 / 8 : ℚ) = 8⁻¹ by norm_num, map_neg,
    neg_mul]
  exact cq_add x y

theorem map_map' {A B D : Type*} [Semiring A] [Semiring B] [Semiring D] (f : A →+* B)
    (g : B →+* D) (P : A⟦X⟧) :
    PowerSeries.map g (PowerSeries.map f P) = PowerSeries.map (g.comp f) P := by
  rw [PowerSeries.map_comp]; rfl

/-- `aeval H : ℚ[X] → U(sl₂)`. -/
abbrev aH : Polynomial ℚ →ₐ[ℚ] U := Polynomial.aeval hU

/-- `aeval H ⊗ aeval H : ℚ[x] ⊗ ℚ[m] → U ⊗ U`. -/
def psiU : R2 →ₐ[ℚ] U ⊗[ℚ] U := Algebra.TensorProduct.map aH aH

theorem map_ex_eq_expH (c : ℚ) :
    PowerSeries.map (aH : Polynomial ℚ →+* U)
      (ex (algebraMap ℚ (Polynomial ℚ) c * Polynomial.X)) = expH c := by
  ext n
  rw [coeff_map, coeff_ex, expH, coeff_mk]
  simp only [AlgHom.coe_toRingHom, map_mul, map_pow, AlgHom.commutes, Polynomial.aeval_X]
  rw [← Algebra.smul_def, smul_pow, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  congr 1
  ring

theorem map_cqP_eq : PowerSeries.map (aH : Polynomial ℚ →+* U) cqP = cartanQuotient :=
  map_cq aH Polynomial.X (by simp)

theorem conv_map (P Q : (Polynomial ℚ)⟦X⟧) :
    conv U U (PowerSeries.map (aH : Polynomial ℚ →+* U) P)
      (PowerSeries.map (aH : Polynomial ℚ →+* U) Q) =
    PowerSeries.map (psiU : R2 →+* U ⊗[ℚ] U)
      (PowerSeries.map (Algebra.TensorProduct.includeLeft : Polynomial ℚ →ₐ[ℚ] R2).toRingHom P *
        PowerSeries.map (Algebra.TensorProduct.includeRight : Polynomial ℚ →ₐ[ℚ] R2).toRingHom
          Q) := by
  have e1 : Algebra.TensorProduct.includeLeftRingHom.comp (aH : Polynomial ℚ →+* U) =
      (psiU : R2 →+* U ⊗[ℚ] U).comp
        (Algebra.TensorProduct.includeLeft : Polynomial ℚ →ₐ[ℚ] R2).toRingHom :=
    RingHom.ext fun p => by simp [psiU]
  have e2 : (Algebra.TensorProduct.includeRight : U →ₐ[ℚ] U ⊗[ℚ] U).toRingHom.comp
      (aH : Polynomial ℚ →+* U) = (psiU : R2 →+* U ⊗[ℚ] U).comp
        (Algebra.TensorProduct.includeRight : Polynomial ℚ →ₐ[ℚ] R2).toRingHom :=
    RingHom.ext fun p => by simp [psiU]
  rw [conv_apply, map_mul]
  simp only [mapL, mapR]
  rw [map_map', map_map', map_map', map_map', e1,
    e2]

theorem tau_cartan' :
    tau (cartanQuotient ⊗ₜ Kinv + K ⊗ₜ cartanQuotient) = substP cqP (C h2) := by
  have hKi : PowerSeries.map (aH : Polynomial ℚ →+* U)
      (ex (algebraMap ℚ (Polynomial ℚ) (-1 / 8) * Polynomial.X)) = Kinv := map_ex_eq_expH _
  have hK : PowerSeries.map (aH : Polynomial ℚ →+* U)
      (ex (algebraMap ℚ (Polynomial ℚ) (1 / 8) * Polynomial.X)) = K := map_ex_eq_expH _
  rw [map_add, tau_tmul, tau_tmul, ← map_cqP_eq, ← hKi, ← hK, conv_map, conv_map, ← map_add]
  have h1 : PowerSeries.map (Algebra.TensorProduct.includeLeft :
      Polynomial ℚ →ₐ[ℚ] R2).toRingHom cqP = cq x2 := by
    rw [cqP, show (Algebra.TensorProduct.includeLeft : Polynomial ℚ →ₐ[ℚ] R2).toRingHom =
      ((Algebra.TensorProduct.includeLeft : Polynomial ℚ →ₐ[ℚ] R2) : Polynomial ℚ →+* R2)
      from rfl, cq_natural]
    rfl
  have h2' : PowerSeries.map (Algebra.TensorProduct.includeRight :
      Polynomial ℚ →ₐ[ℚ] R2).toRingHom cqP = cq m2 := by
    rw [cqP, show (Algebra.TensorProduct.includeRight : Polynomial ℚ →ₐ[ℚ] R2).toRingHom =
      ((Algebra.TensorProduct.includeRight : Polynomial ℚ →ₐ[ℚ] R2) : Polynomial ℚ →+* R2)
      from rfl, cq_natural]
    rfl
  have h3 : ∀ (c : ℚ) (f : Polynomial ℚ →ₐ[ℚ] R2),
      PowerSeries.map f.toRingHom (ex (algebraMap ℚ (Polynomial ℚ) c * Polynomial.X)) =
        ex (algebraMap ℚ R2 c * f Polynomial.X) := fun c f => by
    rw [show f.toRingHom = (f : Polynomial ℚ →+* R2) from rfl, map_ex, map_mul, f.commutes]
  rw [h1, h2', h3, h3,
    show Algebra.TensorProduct.includeRight (Polynomial.X : Polynomial ℚ) = m2 from rfl,
    show Algebra.TensorProduct.includeLeft (Polynomial.X : Polynomial ℚ) = x2 from rfl,
    cq_add', cq_eq_map, map_map', substP_C_right]
  congr 1
  have : psiU.comp (Polynomial.aeval (x2 + m2)) = Polynomial.aeval h2 :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, Polynomial.aeval_X, map_add, psiU, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Polynomial.aeval_X, map_one, Polynomial.aeval_X])
  rw [← this]; rfl

end Bridge

theorem tau_cartan :
    tau (cartanQuotient ⊗ₜ Kinv + K ⊗ₜ cartanQuotient) = substP cqP (C h2) :=
  tau_cartan'

/-- The Drinfeld–Jimbo relations for `Δ E`, `Δ F`, `Δ H` in `(U ⊗ U)⟦h⟧`. -/
def dData : QData (U ⊗[ℚ] U) where
  h0 := h2
  E := tau dE2
  F := tau dF2
  hE := by
    have e := congrArg tau rel_HE
    rw [map_add, map_add, tau_mul, tau_mul, tau_prim_H] at e
    rw [e, mul_add]; noncomm_ring
  hF := by
    have e := congrArg tau rel_HF
    rw [map_add, map_add, tau_mul, tau_mul, tau_prim_H] at e
    rw [mul_sub, ← e]; noncomm_ring
  hEF := by rw [← tau_mul, ← tau_mul, ← map_sub, rel_EF, tau_cartan]

/-- The `sl₂`-triple `(Δe, Δf, Δh)` in `(U ⊗ U)⟦h⟧`. -/
def dTriple : Triple UU2 where
  e := dData.E
  f := dData.f
  h := C h2
  he := by
    have := dData.hE
    change C h2 * dData.E = dData.E * (C h2 + 2) at this
    rw [this, mul_add]; noncomm_ring
  hf := dData.rigF_hf
  ef := dData.rigF_ef

/-- `Δ` on `U(sl₂)`, as a `ℚ`-algebra map `U → (U ⊗ U)⟦h⟧`. -/
def comulU : U →ₐ[ℚ] UU2 := dTriple.toAlg

end HopfAux

end UhSl2
