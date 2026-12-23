import Canon.Models.QuantumSl2H.QE
import Canon.Models.QuantumSl2H.ExpRel

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UhSl2.CMul

namespace UhSl2

namespace RMat

theorem G_zero : G 0 = 1 := by simp [G, expQ_zero]

theorem E_mul_expH (s : ℚ) : E * expH s = expH s * E * G (-2 * s) := by
  have e : 2 * s + -2 * s = 0 := by ring
  rw [expH_mul_E, mul_assoc (E * expH s), G_mul_G, e, G_zero, mul_one]

theorem E_mul_K : E * K = K * E * G (-1 / 4) := by
  rw [E_mul_expH]; norm_num

theorem E_mul_Kinv : E * Kinv = Kinv * E * G (1 / 4) := by
  have e : (-2 : ℚ) * (-1 / 8) = 1 / 4 := by norm_num
  rw [E_mul_expH, e]

theorem E_pow_mul_Kinv (k : ℕ) : E ^ k * Kinv = Kinv * E ^ k * G (k / 4) := by
  induction k with
  | zero => simp [G_zero]
  | succ k ih =>
    have c1 : Commute (G (k / 4)) E := Algebra.commute_algebraMap_left _ _
    have e : (k : ℚ) / 4 + 1 / 4 = ((k + 1 : ℕ) : ℚ) / 4 := by push_cast; ring
    calc E ^ (k + 1) * Kinv = E ^ k * (E * Kinv) := by rw [pow_succ, mul_assoc]
      _ = Kinv * E ^ k * G (k / 4) * E * G (1 / 4) := by
        rw [E_mul_Kinv, ← mul_assoc, ← mul_assoc, ih]
      _ = Kinv * E ^ (k + 1) * (G (k / 4) * G (1 / 4)) := by
        rw [pow_succ, mul_assoc (Kinv * E ^ k) (G _) E, c1.eq]; noncomm_ring
      _ = Kinv * E ^ (k + 1) * G ((k + 1 : ℕ) / 4) := by rw [G_mul_G, e]

/-- `(v - v⁻¹) [Eᵏ⁺¹, F] = (K αₖ - K⁻¹ βₖ) Eᵏ`. -/
theorem vDiff_smul_comm_pow' {F : UU} (hEF : E * F - F * E = cartanQuotient) (k : ℕ) :
    vDiff • (E ^ (k + 1) * F - F * E ^ (k + 1)) =
      (K * algebraMap ℚ⟦X⟧ UU (alphaS k) - Kinv * algebraMap ℚ⟦X⟧ UU (betaS k)) * E ^ k := by
  induction k with
  | zero =>
    simp [alphaS, betaS, expQ_zero, vDiff_smul_comm hEF]
  | succ k ih =>
    have split : E ^ (k + 1 + 1) * F - F * E ^ (k + 1 + 1) =
        E * (E ^ (k + 1) * F - F * E ^ (k + 1)) + (E * F - F * E) * E ^ (k + 1) := by
      rw [pow_succ' E (k + 1)]; noncomm_ring
    have cA : Commute E (algebraMap ℚ⟦X⟧ UU (alphaS k)) :=
      (Algebra.commute_algebraMap_left _ _).symm
    have cB : Commute E (algebraMap ℚ⟦X⟧ UU (betaS k)) :=
      (Algebra.commute_algebraMap_left _ _).symm
    rw [split, smul_add, ← mul_smul_comm, ← smul_mul_assoc, ih, vDiff_smul_comm hEF, alphaS_succ,
      betaS_succ, map_add, map_add, map_mul, map_mul, map_one, ← mul_assoc, mul_sub,
      ← mul_assoc E K, ← mul_assoc E Kinv, E_mul_K, E_mul_Kinv]
    have cG : Commute E (G (-1 / 4)) := (Algebra.commute_algebraMap_left _ _).symm
    have cG' : Commute E (G (1 / 4)) := (Algebra.commute_algebraMap_left _ _).symm
    have c2 : Commute (G (-1 / 4)) (algebraMap ℚ⟦X⟧ UU (alphaS k)) :=
      Algebra.commute_algebraMap_left _ _
    have c3 : Commute (G (1 / 4)) (algebraMap ℚ⟦X⟧ UU (betaS k)) :=
      Algebra.commute_algebraMap_left _ _
    simp only [mul_assoc, cG.left_comm, cG'.left_comm, cA.left_comm, cB.left_comm, pow_succ',
      sub_mul, mul_add, add_mul, mul_one]
    noncomm_ring

/-- `θₖ₊₁ [Eᵏ⁺¹, F] = θₖ (K Eᵏ - Eᵏ K⁻¹)` for `F` with `[E, F] = (K - K⁻¹)/(v - v⁻¹)`. -/
theorem q_F_of {F : UU} (hEF : E * F - F * E = cartanQuotient) (k : ℕ) :
    thetaCoeff (k + 1) • (E ^ (k + 1) * F - F * E ^ (k + 1)) =
      thetaCoeff k • (K * E ^ k - E ^ k * Kinv) := by
  have hβ : algebraMap ℚ⟦X⟧ UU (betaS k) = G (k / 4) * algebraMap ℚ⟦X⟧ UU (alphaS k) := by
    rw [betaS_eq, map_mul]
  rw [thetaCoeff_succ, mul_smul, vDiff_smul_comm_pow' hEF, E_pow_mul_Kinv,
    ← thetaPrime_mul_alphaS k, Algebra.smul_def, Algebra.smul_def, map_mul, hβ]
  set t := algebraMap ℚ⟦X⟧ UU (thetaPrime k)
  set a := algebraMap ℚ⟦X⟧ UU (alphaS k)
  have ht : ∀ z, t * z = z * t := fun z => Algebra.commutes _ z
  have ha : ∀ z, a * z = z * a := fun z => Algebra.commutes _ z
  have hg : Commute (G (k / 4)) (E ^ k) := Algebra.commute_algebraMap_left _ _
  have hg' : Commute a (E ^ k) := Algebra.commute_algebraMap_left _ _
  rw [ht, mul_assoc t a, ht (a * _), ha (K * E ^ k - _)]
  simp only [sub_mul, mul_assoc, hg.left_comm, hg'.eq]

end RMat

open RMat in
/-- `Δ^op(F) R = R Δ(F)`. -/
theorem comul_op_Fq (P : DJComul) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul P.Fq)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul P.Fq) :=
  comul_op_Fq_of P (q_F_of P.E_mul_Fq)

end UhSl2
