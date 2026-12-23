import Canon.Models.QuantumSl2H.RibbonScalarTele
import Canon.Models.QuantumSl2H.Scalar

noncomputable section

open PowerSeries

namespace UhSl2

namespace RibbonScalar

open RibbonAlg

local notation "am" => algebraMap ℚ PR

theorem sh_eq (y : PR) : Scalar.sh y = shR y := by
  rw [Scalar.sh, shR, one_div]
  rfl

theorem phiScalar_eq : Deform.phiScalar = sig2⁻¹ ^ 2 := by
  have hd : constantCoeff (divX vDiff) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Deform.coeff_zero_divX_vDiff]
    norm_num
  have hs : constantCoeff sig2 ≠ 0 := by
    rw [constantCoeff_sig2]
    exact one_ne_zero
  have h1 : Deform.phiScalar * sig2 ^ 2 = 1 := by
    rw [Deform.phiScalar, sig2]
    calc _ = C (1 / 16 : ℚ) * C 16 * ((divX vDiff)⁻¹ * divX vDiff) ^ 2 := by
            rw [map_ofNat C 16]
            ring
      _ = 1 := by
        rw [PowerSeries.inv_mul_cancel _ hd, ← map_mul]
        norm_num
  have h2 : sig2⁻¹ ^ 2 * sig2 ^ 2 = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ hs, one_pow]
  linear_combination (sig2⁻¹ ^ 2) * h1 - Deform.phiScalar * h2

theorem phiR_eq : phiR = phi (Polynomial.X : PR) (Polynomial.C Polynomial.X) := by
  rw [phiR, phi, phiScalar_eq]
  refine congrArg₂ (· * ·) rfl (PowerSeries.ext fun n => ?_)
  simp only [coeff_mk, phiCoeffR, Scalar.dq, Scalar.evenSer]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hk : (k + k) / 2 = k := by omega
    have hc : (2 / (8 ^ (k + k) * ((k + k + 2).factorial : ℚ))) =
        2 / (64 ^ k * ((2 * k + 2).factorial : ℚ)) := by
      rw [← two_mul, pow_mul]
      norm_num
    have hx : ((Polynomial.X : PR) + Polynomial.C (Polynomial.C (-1))) = Polynomial.X - 1 := by
      rw [map_neg, map_neg, map_one, map_one, sub_eq_add_neg]
    rw [hk, Algebra.smul_def, hc, hx]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [show k + 1 - 1 - i = k - i by omega]
  · rfl

theorem shiftS_phi (a : ℚ) (x m : PR) : shiftS a (phi x m) = phi (shift a x) (shift a m) := by
  refine PowerSeries.ext fun n => ?_
  simp only [phi, shiftS, coeff_map, coeff_mul, map_mul, Scalar.dq, Scalar.evenSer, coeff_mk,
    shift_am]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  split_ifs
  · simp only [map_mul, map_sum, map_pow, shift_am, map_sub, map_one]
  · exact map_zero _

theorem shift_muP (a : ℚ) : shift a (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X := by
  rw [shift_apply, Polynomial.C_comp]

theorem feR_eq : feR = am (1 / 4) * (Polynomial.C Polynomial.X - (Polynomial.X + 1) ^ 2) := by
  simp only [feR, Algebra.smul_def, map_one]

theorem vDiff_mul_cq (y : PR) : scR vDiff * cq y = shR y := by
  have hd : constantCoeff (divX vDiff) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Deform.coeff_zero_divX_vDiff]
    norm_num
  have hv := (Deform.X_mul_divX vDiff Deform.coeff_zero_vDiff).symm
  rw [cq, ← sh_eq]
  generalize divX vDiff = d at hd hv ⊢
  rw [hv, show scR (X * d) * (PowerSeries.map am d⁻¹ * divX (Scalar.sh y)) =
      X * divX (Scalar.sh y) * scR (d * d⁻¹) by
    rw [map_mul, map_mul, map_X]; ring]
  rw [PowerSeries.mul_inv_cancel _ hd, map_one, mul_one,
    Scalar.X_mul_divX _ (Scalar.constantCoeff_sh y)]

theorem shiftS_C (a : ℚ) (p : PR) : shiftS a (C p) = C (shift a p) := by
  rw [shiftS, map_C]

/-- `(v - v⁻¹)(ψ(x) - ψ(x + 2)) = v^{x+2} - v^{-x-2}`. -/
theorem psi_step : scR vDiff * (psiR - shiftS 2 psiR) = shR (Polynomial.X + 2) := by
  have h := phi_sub_phi ((Polynomial.X : PR) + 2) (Polynomial.C Polynomial.X)
  have e1 : shiftS 2 phiR = phi ((Polynomial.X : PR) + 2) (Polynomial.C Polynomial.X) := by
    rw [phiR_eq, shiftS_phi, shift_X, shift_muP, map_ofNat]
  have e2 : shiftS 2 (shiftS 2 phiR) =
      phi ((Polynomial.X : PR) + 2 + 2) (Polynomial.C Polynomial.X) := by
    rw [e1, shiftS_phi, map_add, shift_X, shift_muP, map_ofNat, map_ofNat]
  have e3 : shift 2 feR =
      am (1 / 4) * (Polynomial.C Polynomial.X - ((Polynomial.X : PR) + 2 + 1) ^ 2) := by
    rw [feR_eq, map_mul, shift_am, map_sub, shift_muP, map_pow, map_add, shift_X, map_one,
      map_ofNat]
  rw [psiR, map_mul, shiftS_C, e2, e1, e3, feR_eq, ← vDiff_mul_cq]
  have e4 : (4 : PR⟦X⟧) * C (am (1 / 4)) = 1 := by
    rw [← map_ofNat (C (R := PR)) 4, ← map_mul, ← map_ofNat am 4, ← map_mul]
    norm_num
  rw [show ((Polynomial.X : PR) + 2 - 1) = Polynomial.X + 1 by ring] at h
  rw [map_mul C, map_mul C]
  linear_combination (scR vDiff * C (am (1 / 4))) * h + (scR vDiff * cq (Polynomial.X + 2)) * e4

theorem shiftS_shR (a : ℚ) (y : PR) : shiftS a (shR y) = shR (shift a y) := by
  rw [shR, shR, map_sub, shiftS_exS, shiftS_exS, map_neg, map_mul, shift_am]

theorem shR_zero : shR 0 = 0 := by
  simp [shR]

theorem scR_vDiff : scR vDiff = shR 1 := by
  rw [scR, Scalar.map_vDiff, sh_eq]

theorem psiDiff : PsiDiff := by
  intro n
  induction n with
  | zero => simp [shiftS_zero, shR_zero]
  | succ n ih =>
    have h := congrArg (shiftS (2 * n)) psi_step
    rw [map_mul, shiftS_scR, map_sub, shiftS_shiftS, shiftS_shR, map_add, shift_X,
      map_ofNat] at h
    have e : psiR - shiftS (2 * ((n + 1 : ℕ) : ℚ)) psiR =
        (psiR - shiftS (2 * (n : ℚ)) psiR) + (shiftS (2 * n) psiR - shiftS (2 * n + 2) psiR) := by
      rw [show 2 * ((n + 1 : ℕ) : ℚ) = 2 * n + 2 by push_cast; ring]
      ring
    rw [e, mul_add, ih, pow_two, mul_assoc, h, scR_vDiff]
    simp only [shR, sub_mul, mul_sub, exp_mul_exp_eq_exp_add, map_mul, map_ofNat, am_natCast]
    push_cast
    ring_nf

end RibbonScalar

end UhSl2
