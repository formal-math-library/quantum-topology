import Canon.Models.QuantumSl2H.RMatSeries

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

/-- `R = exp(h H ⊗ H/16) Σₘ θₘ Fᵐ ⊗ Eᵐ ∈ 𝕌 ⊗̂ 𝕌` (Cauchy by `RTrunc`). -/
def rMat : UU ⊗̂[ℚ] UU := AdicCompletion.mk 𝔥 _ ⟨rTrunc Fq, rTrunc_isAdicCauchy Fq⟩

namespace RMatTwo

attribute [local instance] Completed.psAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B]

theorem pair_trunc (φ ψ : UU →+* B⟦X⟧) (hc : ∀ x y, Commute (φ x) (ψ y)) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
      sc (X ^ j * C ((1 / 16 : ℚ) ^ j / j.factorial) * thetaCoeff m) *
        (φ (H ^ j * Fq ^ m) * ψ (H ^ j * E ^ m)) =
    trunc (expCoeff (1 / 16)) (φ H * ψ H) N * trunc thetaCoeff (φ Fq * ψ E) N := by
  rw [trunc, trunc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : φ Fq ^ m * ψ H ^ j = ψ H ^ j * φ Fq ^ m := ((hc Fq H).pow_pow m j).eq
  rw [(hc H H).mul_pow, (hc Fq E).mul_pow, map_mul φ, map_mul ψ, map_pow φ, map_pow φ,
    map_pow ψ, map_pow ψ, show X ^ j * C ((1 / 16 : ℚ) ^ j / j.factorial) = expCoeff (1 / 16) j
      from rfl, map_mul]
  calc _ = sc (expCoeff (1 / 16) j) * sc (thetaCoeff m) *
        (φ H ^ j * ψ H ^ j * (φ Fq ^ m * ψ E ^ m)) := by
          congr 1
          simp only [mul_assoc]
          rw [← mul_assoc (φ Fq ^ m), h1, mul_assoc]
    _ = _ := by
          rw [mul_assoc (sc _), mul_assoc (sc _), ← mul_assoc (sc (thetaCoeff m)),
            sc_comm (thetaCoeff m) (φ H ^ j * ψ H ^ j), mul_assoc]

/-- `Ψ(R) = exp(h φ(H) ψ(H)/16) Σₘ θₘ (φ(F) ψ(E))ᵐ` for `Ψ(a ⊗ b) = φ(a) ψ(b)`. -/
theorem eval_rMat (Ψ : (UU ⊗̂[ℚ] UU) →ₗ[ℚ⟦X⟧] B⟦X⟧) (φ ψ : UU →+* B⟦X⟧)
    (hc : ∀ x y, Commute (φ x) (ψ y)) (hΨ : ∀ a b : UU, Ψ (ιc _ (a ⊗ₜ b)) = φ a * ψ b) :
    Ψ rMat = gsum (expCoeff (1 / 16)) (φ H * ψ H) * qexp (φ Fq * ψ E) := by
  refine eq_of_cong fun N => ?_
  have h1 : Cong (N + 1) (Ψ rMat) (Ψ (ιc _ (rTrunc Fq (N + 1)))) := by
    have hm := Completed.sub_of_mem (x := rMat) (n := N + 1) (m := rTrunc Fq (N + 1)) rfl
    have := Completed.map_mem_pow_smul_top Ψ hm
    rw [map_sub] at this
    exact fun k hk => Completed.coeff_eq_of_sub_mem this hk
  have h2 : Ψ (ιc _ (rTrunc Fq (N + 1))) = trunc (expCoeff (1 / 16)) (φ H * ψ H) (N + 1) *
      trunc thetaCoeff (φ Fq * ψ E) (N + 1) := by
    rw [← pair_trunc φ ψ hc, rTrunc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_smul, hΨ, Completed.smul_def']
  refine h1.trans ((Cong.of_eq h2).trans (Cong.mono (Cong.symm (Cong.mul
    (gsum_cong (X_pow_dvd_expCoeff _) _ (N + 1)) (gsum_cong X_pow_dvd_thetaCoeff _ (N + 1))))
    (by omega)))

/-- `u ↦ (u ⊗ 1) ⊗ 1`. -/
def s1 : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U :=
  (Algebra.TensorProduct.includeLeft : U ⊗[ℚ] U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U).comp
    Algebra.TensorProduct.includeLeft

/-- `u ↦ (1 ⊗ u) ⊗ 1`. -/
def s2 : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U :=
  (Algebra.TensorProduct.includeLeft : U ⊗[ℚ] U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U).comp
    Algebra.TensorProduct.includeRight

/-- `u ↦ (1 ⊗ 1) ⊗ u`. -/
def s3 : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U := Algebra.TensorProduct.includeRight

/-- The first slot `𝕌 → ((U ⊗ U) ⊗ U)⟦h⟧`, coefficientwise. -/
abbrev ι1 : UU →+* UU3 := PowerSeries.map s1.toRingHom

/-- The second slot. -/
abbrev ι2 : UU →+* UU3 := PowerSeries.map s2.toRingHom

/-- The third slot. -/
abbrev ι3 : UU →+* UU3 := PowerSeries.map s3.toRingHom

theorem commute_s12 (a b : U) : Commute (s1 a) (s2 b) := by
  change _ = _
  simp [s1, s2, Algebra.TensorProduct.tmul_mul_tmul]

theorem commute_s13 (a b : U) : Commute (s1 a) (s3 b) := by
  change _ = _
  simp [s1, s3, Algebra.TensorProduct.tmul_mul_tmul]

theorem commute_s23 (a b : U) : Commute (s2 a) (s3 b) := by
  change _ = _
  simp [s2, s3, Algebra.TensorProduct.tmul_mul_tmul]

theorem commute_12 (x y : UU) : Commute (ι1 x) (ι2 y) := map_commute _ _ commute_s12 x y
theorem commute_13 (x y : UU) : Commute (ι1 x) (ι3 y) := map_commute _ _ commute_s13 x y
theorem commute_23 (x y : UU) : Commute (ι2 x) (ι3 y) := map_commute _ _ commute_s23 x y

theorem mapL_mapL (x : UU) : Completed.mapL (U ⊗[ℚ] U) U (Completed.mapL U U x) = ι1 x := by
  ext n
  simp [s1]

theorem mapL_mapR (x : UU) : Completed.mapL (U ⊗[ℚ] U) U (Completed.mapR U U x) = ι2 x := by
  ext n
  simp [s2]

theorem mapR_eq (x : UU) : Completed.mapR (U ⊗[ℚ] U) U x = ι3 x := rfl

theorem map_sc {B' : Type*} [Ring B'] [Algebra ℚ B'] (f : B →ₐ[ℚ] B') (c : ℚ⟦X⟧) :
    PowerSeries.map f.toRingHom (sc c) = sc c := by
  ext n
  simp

theorem algebraMap_UU (c : ℚ⟦X⟧) : algebraMap ℚ⟦X⟧ UU c = sc c := rfl

/-- `exp(s h H) = gsum (expCoeff s) H`. -/
theorem expH_eq_gsum (s : ℚ) : expH s = gsum (expCoeff s) H := by
  have key : ∀ m, sc (expCoeff s m) * H ^ m =
      X ^ m * C ((s ^ m / m.factorial : ℚ) • hU ^ m) := by
    intro m
    have h1 : (H : UU) ^ m = C (hU ^ m) := by rw [H, gen, ← map_pow]
    have h2 : (sc (expCoeff s m) : UU) = X ^ m * C (algebraMap ℚ U (s ^ m / m.factorial)) := by
      simp [expCoeff]
    rw [h1, h2, mul_assoc, ← map_mul, Algebra.smul_def]
  ext n
  rw [gsum, coeff_mk, trunc, map_sum, Finset.sum_eq_single n]
  · rw [key, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_C, expH, coeff_mk]
  · intro m _ hmn
    rw [key, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_C, if_neg (by omega)]
    · rfl
  · simp

/-- `exp(s h w) Z = Z exp(s h w) e^{sch}` when `w Z = Z (w + c)`. -/
theorem gsum_exp_shift (s c : ℚ) {w Z : B⟦X⟧} (h : w * Z = Z * (w + sc (C c))) :
    gsum (expCoeff s) w * Z = Z * gsum (expCoeff s) w * sc (expQ (s * c)) := by
  rw [gsum_mul_of_mul (X_pow_dvd_expCoeff s) h, gsum_exp_add s (sc_comm (C c) w).symm,
    ← mul_one (sc (C c)), gsum_exp_smul, gsum_exp_one, mul_assoc]

theorem eq_sc_mul_of {x y : B⟦X⟧} {t : ℚ} (h : y = x * sc (expQ t)) :
    x = sc (expQ (-t)) * y := by
  rw [h, sc_comm, mul_assoc, ← map_mul, expQ_mul_expQ, add_neg_cancel, expQ_zero, map_one,
    mul_one]

theorem two_eq_sc : (2 : UU) = sc (C (2 : ℚ)) := by
  simp only [map_ofNat]

theorem Kinv_mul_Fq : Kinv * Fq = Fq * Kinv * sc (expQ (1 / 4)) := by
  have h : H * Fq = Fq * (H + sc (C (-2 : ℚ))) := by
    have := H_mul_Fq
    rw [sub_eq_iff_eq_add] at this
    rw [this, map_neg, map_neg, ← two_eq_sc, mul_add, mul_neg, (Commute.ofNat_right Fq 2).eq]
    abel
  have := gsum_exp_shift (-1 / 8) (-2) h
  rw [← expH_eq_gsum] at this
  rw [Kinv, this]
  norm_num

theorem Fq_mul_Kinv : Fq * Kinv = sc (expQ (-1 / 4)) * (Kinv * Fq) := by
  rw [eq_sc_mul_of Kinv_mul_Fq]
  norm_num

theorem K_mul_E : K * E = E * K * sc (expQ (1 / 4)) := by
  rw [K, expH_mul_E, algebraMap_UU]
  norm_num

theorem E_mul_K : E * K = sc (expQ (-1 / 4)) * (K * E) := by
  rw [eq_sc_mul_of K_mul_E]
  norm_num

theorem E_mul_H : E * H = H * E - 2 * E := by
  rw [← H_mul_E]; abel

theorem Fq_mul_H : Fq * H = H * Fq + 2 * Fq := by
  have := H_mul_Fq
  rw [sub_eq_iff_eq_add] at this
  rw [this]; abel

end RMatTwo

end UhSl2
