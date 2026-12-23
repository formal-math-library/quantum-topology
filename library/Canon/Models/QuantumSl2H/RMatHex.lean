import Canon.Models.QuantumSl2H.RMatEval

noncomputable section

open TensorProduct PowerSeries

namespace UhSl2

namespace RMatTwo

variable {B : Type*} [Ring B] [Algebra ℚ B]

theorem sc_left_comm (c : ℚ⟦X⟧) (x y : B⟦X⟧) : x * (sc c * y) = sc c * (x * y) := by
  rw [← mul_assoc, ← sc_comm, mul_assoc]

theorem sc_two : (sc (C (2 : ℚ)) : B⟦X⟧) = 2 := by simp only [map_ofNat]

theorem commute_sc (c : ℚ⟦X⟧) (z : B⟦X⟧) : Commute (sc c) z := sc_comm c z

theorem ι2_Kinv : ι2 Kinv = gsum (expCoeff (1 / 16 * -2)) (ι2 H) := by
  rw [Kinv, expH_eq_gsum, map_gsum]
  norm_num
  rfl

theorem ι2_K : ι2 K = gsum (expCoeff (1 / 16 * 2)) (ι2 H) := by
  rw [K, expH_eq_gsum, map_gsum]
  norm_num
  rfl

theorem ι_sc (f : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U) (c : ℚ⟦X⟧) :
    PowerSeries.map f.toRingHom (sc c) = sc c := map_sc f c

/-- `E₃ D₂₃ = D₂₃ K₂⁻¹ E₃`. -/
theorem E3_mul_D23 : ι3 E * gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) =
    gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) * (ι2 Kinv * ι3 E) := by
  have h3' : ι3 E * ι3 H = ι3 H * ι3 E + sc (C (-2 : ℚ)) * ι3 E := by
    have hn : ∀ x : UU3, sc (C (-2 : ℚ)) * x = -(sc (C (2 : ℚ)) * x) := by
      intro x
      rw [show (C (-2 : ℚ) : ℚ⟦X⟧) = -C 2 by simp, map_neg]
      exact neg_mul (sc (C (2 : ℚ)) : UU3) x
    rw [hn, ← sub_eq_add_neg, ← map_mul, E_mul_H, two_eq_sc, map_sub, map_mul, map_mul, ι_sc]
  have hw : (ι2 H * ι3 H + sc (C (-2 : ℚ)) * ι2 H) * ι3 E = ι3 E * (ι2 H * ι3 H) := by
    rw [← mul_assoc, ← (commute_23 H E).eq, mul_assoc, h3']
    simp only [add_mul, mul_add, mul_assoc, sc_left_comm]
  have hc : Commute (ι2 H * ι3 H) (sc (C (-2 : ℚ)) * ι2 H) :=
    ((commute_sc _ _).mul_left ((Commute.refl (ι2 H)).mul_right (commute_23 H H))).symm
  have := gsum_mul_of_mul (X_pow_dvd_expCoeff (1 / 16)) hw
  rw [gsum_exp_add _ hc, gsum_exp_smul, ← ι2_Kinv] at this
  rw [← this, mul_assoc]

/-- `F₁ D₁₂ = D₁₂ K₂ F₁`. -/
theorem F1_mul_D12 : ι1 Fq * gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) =
    gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) * (ι2 K * ι1 Fq) := by
  have h1' : ι1 Fq * ι1 H = ι1 H * ι1 Fq + sc (C (2 : ℚ)) * ι1 Fq := by
    rw [← map_mul, Fq_mul_H, two_eq_sc, map_add, map_mul, map_mul, ι_sc]
  have hw : (ι1 H * ι2 H + sc (C (2 : ℚ)) * ι2 H) * ι1 Fq = ι1 Fq * (ι1 H * ι2 H) := by
    rw [← mul_assoc (ι1 Fq), h1']
    simp only [add_mul, mul_assoc, (commute_12 Fq H).eq]
  have hc : Commute (ι1 H * ι2 H) (sc (C (2 : ℚ)) * ι2 H) :=
    ((commute_sc _ _).mul_left ((commute_12 H H).symm.mul_right (Commute.refl _))).symm
  have := gsum_mul_of_mul (X_pow_dvd_expCoeff (1 / 16)) hw
  rw [gsum_exp_add _ hc, gsum_exp_smul, ← ι2_K] at this
  rw [← this, mul_assoc]

/-- `(Δ ⊗ id) R = R₁₃ R₂₃` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem hex_left_alg :
    gsum (expCoeff (1 / 16)) ((ι1 H + ι2 H) * ι3 H) *
        qexp ((ι1 Fq * ι2 Kinv + ι2 Fq) * ι3 E) =
      gsum (expCoeff (1 / 16)) (ι1 H * ι3 H) * qexp (ι1 Fq * ι3 E) *
        (gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) * qexp (ι2 Fq * ι3 E)) := by
  have cH : Commute (ι1 H * ι3 H) (ι2 H * ι3 H) :=
    ((commute_12 H H).mul_right (commute_13 H H)).mul_left
      ((commute_23 H H).symm.mul_right (Commute.refl _))
  have hFK : ι2 Fq * ι2 Kinv = sc (expQ (-1 / 4)) * (ι2 Kinv * ι2 Fq) := by
    rw [← map_mul, Fq_mul_Kinv, map_mul, map_mul, ι_sc]
  have hba : ι2 Fq * ι3 E * (ι1 Fq * ι2 Kinv * ι3 E) =
      sc (expQ (-1 / 4)) * (ι1 Fq * ι2 Kinv * ι3 E * (ι2 Fq * ι3 E)) := by
    simp only [mul_assoc]
    rw [(commute_13 Fq E).symm.left_comm, (commute_12 Fq Fq).symm.left_comm,
      (commute_23 Kinv E).symm.left_comm, ← mul_assoc (ι2 Fq), hFK,
      (commute_23 Fq E).symm.left_comm]
    simp only [mul_assoc, sc_left_comm]
  have hF : ι1 Fq * gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) =
      gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) * ι1 Fq :=
    (gsum_mul_of_mul (X_pow_dvd_expCoeff _)
      ((commute_12 Fq H).symm.mul_left (commute_13 Fq H).symm).eq).symm
  have h : ι1 Fq * ι3 E * gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) =
      gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) * (ι1 Fq * ι2 Kinv * ι3 E) := by
    rw [mul_assoc, E3_mul_D23, ← mul_assoc, hF]
    simp only [mul_assoc]
  have hΘ := gsum_mul_of_mul X_pow_dvd_thetaCoeff h
  rw [add_mul (ι1 H), gsum_exp_add _ cH, add_mul (ι1 Fq * ι2 Kinv), qexp_add hba]
  conv_rhs => rw [mul_assoc, ← mul_assoc (qexp (ι1 Fq * ι3 E)), hΘ]
  simp only [mul_assoc]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem hex_right_alg :
    gsum (expCoeff (1 / 16)) (ι1 H * (ι2 H + ι3 H)) *
        qexp (ι1 Fq * (ι2 E + ι2 K * ι3 E)) =
      gsum (expCoeff (1 / 16)) (ι1 H * ι3 H) * qexp (ι1 Fq * ι3 E) *
        (gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) * qexp (ι1 Fq * ι2 E)) := by
  have cH : Commute (ι1 H * ι3 H) (ι1 H * ι2 H) :=
    ((Commute.refl (ι1 H)).mul_right (commute_12 H H)).mul_left
      ((commute_13 H H).symm.mul_right (commute_23 H H).symm)
  have hEK : ι2 E * ι2 K = sc (expQ (-1 / 4)) * (ι2 K * ι2 E) := by
    rw [← map_mul, E_mul_K, map_mul, map_mul, ι_sc]
  have hyx : ι1 Fq * ι2 E * (ι1 Fq * (ι2 K * ι3 E)) =
      sc (expQ (-1 / 4)) * (ι1 Fq * (ι2 K * ι3 E) * (ι1 Fq * ι2 E)) := by
    simp only [mul_assoc]
    rw [(commute_12 Fq E).symm.left_comm, ← mul_assoc (ι2 E), hEK,
      (commute_13 Fq E).symm.left_comm, (commute_12 Fq K).symm.left_comm,
      (commute_23 E E).symm.eq]
    simp only [mul_assoc, sc_left_comm]
  have hE : ι3 E * gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) =
      gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) * ι3 E :=
    (gsum_mul_of_mul (X_pow_dvd_expCoeff _)
      ((commute_13 H E).mul_left (commute_23 H E)).eq).symm
  have h : ι1 Fq * ι3 E * gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) =
      gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) * (ι1 Fq * (ι2 K * ι3 E)) := by
    rw [mul_assoc, hE, ← mul_assoc, F1_mul_D12, ← (commute_12 Fq K).eq]
    simp only [mul_assoc]
  have hΘ := gsum_mul_of_mul X_pow_dvd_thetaCoeff h
  rw [mul_add (ι1 H), add_comm (ι1 H * ι2 H), gsum_exp_add _ cH, mul_add (ι1 Fq),
    add_comm (ι1 Fq * ι2 E), qexp_add hyx]
  conv_rhs => rw [mul_assoc, ← mul_assoc (qexp (ι1 Fq * ι3 E)), hΘ]
  simp only [mul_assoc]

end RMatTwo

end UhSl2
