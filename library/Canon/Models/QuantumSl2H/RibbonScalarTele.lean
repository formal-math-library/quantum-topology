import Canon.Models.QuantumSl2H.RibbonScalarShift
import Canon.Models.QuantumSl2H.RMatHex


noncomputable section

open PowerSeries

namespace UhSl2

namespace RibbonScalar

open RibbonAlg

local notation "am" => algebraMap ℚ PR

def shR (y : PR) : PR⟦X⟧ := exS (am (1 / 8) * y) - exS (-(am (1 / 8) * y))

def PsiDiff : Prop := ∀ n : ℕ,
  scR vDiff ^ 2 * (psiR - shiftS (2 * n) psiR) =
    shR (n : PR) * shR ((Polynomial.X : PR) + ((n : PR) + 1))

theorem scR_expQ (c : ℚ) : scR (expQ c) = exS (am c) := by
  refine PowerSeries.ext fun n => ?_
  simp only [scR, expQ, exS, coeff_map, coeff_mk, coeff_rescale, coeff_exp, div_eq_mul_inv,
    map_mul, map_pow, one_mul]

theorem qInt_mul_vDiff (n : ℤ) : qInt n * vDiff = expQ (n / 8) - expQ (-n / 8) := by
  have h0 : constantCoeff (divX vDiff) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Deform.coeff_zero_divX_vDiff]
    norm_num
  have hA : coeff 0 (expQ (n / 8) - expQ (-n / 8)) = 0 := by
    simp [expQ]
  have hv := (Deform.X_mul_divX vDiff Deform.coeff_zero_vDiff).symm
  rw [qInt]
  generalize divX vDiff = d at h0 hv ⊢
  rw [hv, show divX (expQ (n / 8) - expQ (-n / 8)) * d⁻¹ * (X * d) =
    X * divX (expQ (n / 8) - expQ (-n / 8)) * (d⁻¹ * d) by ring,
    PowerSeries.inv_mul_cancel _ h0, mul_one, Deform.X_mul_divX _ hA]

theorem scR_qInt_mul_vDiff (n : ℕ) : scR (qInt n) * scR vDiff = shR n := by
  rw [← map_mul, qInt_mul_vDiff, map_sub, scR_expQ, scR_expQ, shR]
  congr 2
  · rw [div_eq_mul_inv, map_mul, map_intCast, mul_comm, one_div]
    push_cast
    rfl
  · rw [neg_div, map_neg, div_eq_mul_inv, map_mul, map_intCast, mul_comm, one_div]
    push_cast
    rfl

theorem shiftS_exS (a : ℚ) (q : PR) : shiftS a (exS q) = exS (shift a q) := map_exS _ _

theorem shift_X (a : ℚ) : shift a Polynomial.X = Polynomial.X + am a := by
  rw [shift_apply, Polynomial.X_comp, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem shift_am (a c : ℚ) : shift a (am c) = am c := by
  rw [shift_apply, Polynomial.algebraMap_apply, Polynomial.C_comp]

theorem shift_natCast (a : ℚ) (n : ℕ) : shift a (n : PR) = n := map_natCast _ _

theorem am_eight : am (1 / 8) = 2 * am (1 / 16) := by
  rw [← map_ofNat am 2, ← map_mul]
  norm_num

theorem am_natCast (n : ℕ) : am (n : ℚ) = n := map_natCast _ _

def qm (m : ℕ) : PR :=
  -((Polynomial.X : PR) ^ 2 + 2 * Polynomial.X + 2 * (m : PR) * (Polynomial.X + (m : PR) + 1))

theorem kProdR_eq (m : ℕ) :
    kProdR m = exS (am (1 / 16) *
      (2 * (m : PR) * Polynomial.X + 2 * (m : PR) * ((m : PR) + 1))) := by
  induction m with
  | zero =>
    simp [kProdR, exS, rescale_zero]
  | succ m ih =>
    rw [kProdR, Finset.prod_range_succ, ← kProdR, ih, expX_eq, shiftS_exS, map_mul, shift_am,
      shift_X, exp_mul_exp_eq_exp_add]
    refine congrArg (fun q => rescale q (exp PR)) ?_
    simp only [am_eight, map_mul, map_ofNat, map_add, map_one, am_natCast, Nat.cast_add,
      Nat.cast_one]
    ring

theorem eR_eq (m : ℕ) : eR m = scR (thetaCoeff m) * ((-1) ^ m * exS (am (1 / 16) * qm m)) := by
  rw [eR, kProdR_eq, gaussX_eq, expX_eq, exp_mul_exp_eq_exp_add, shiftS_exS, map_add, map_mul,
    map_mul, shift_am, shift_am, map_pow, shift_X, exp_mul_exp_eq_exp_add]
  have e : am (1 / 16) * (2 * (m : PR) * Polynomial.X + 2 * (m : PR) * ((m : PR) + 1)) +
      (am (-1 / 16) * (Polynomial.X + am (2 * m)) ^ 2 + am (-1 / 8) * (Polynomial.X + am (2 * m)))
      = am (1 / 16) * qm m := by
    rw [map_mul, map_ofNat, am_natCast, qm,
      show (am (-1 / 16)) = -am (1 / 16) by rw [← map_neg]; norm_num,
      show (am (-1 / 8)) = -(2 * am (1 / 16)) by rw [← am_eight, ← map_neg]; norm_num]
    ring
  rw [e]

theorem shiftS_scR (a : ℚ) (c : ℚ⟦X⟧) : shiftS a (scR c) = scR c := by
  refine PowerSeries.ext fun n => ?_
  simp only [shiftS, scR, coeff_map, shift_am]

theorem exp_step (m : ℕ) :
    exS (am (1 / 16) * shift 2 (qm m)) - exS (am (1 / 16) * qm m) =
      -(exS (am (m / 8)) * exS (am (1 / 16) * qm (m + 1)) *
        shR ((Polynomial.X : PR) + (((m + 1 : ℕ) : PR) + 1))) := by
  rw [shR, mul_sub, exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add,
    exp_mul_exp_eq_exp_add, neg_sub]
  have e1 : am (m / 8) = 2 * am (1 / 16) * m := by
    rw [div_eq_mul_one_div, map_mul, am_natCast, am_eight]
    ring
  congr 2
  · rw [e1, am_eight, qm, qm, map_neg, map_add, map_add, map_mul, map_mul, map_mul, map_pow,
      map_add, map_add, shift_X, shift_natCast, map_ofNat, map_one, map_ofNat]
    push_cast
    ring
  · rw [e1, am_eight, qm, qm]
    push_cast
    ring

theorem shR_ne_zero (n : ℕ) : shR ((n + 1 : ℕ) : PR) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  simp only [shR, map_sub, coeff_rescale, coeff_exp, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, map_one, mul_one, map_zero] at h1
  rw [sub_eq_zero, eq_neg_iff_add_eq_zero, ← two_mul] at h1
  have h2 : am (1 / 8 * (2 * (n + 1 : ℕ))) = 0 := by
    rw [map_mul, map_mul, map_ofNat, am_natCast]
    linear_combination h1
  have := (algebraMap ℚ PR).injective (h2.trans (map_zero _).symm)
  exact absurd this (by positivity)

theorem teleStep_of (hP : PsiDiff) : TeleStep := by
  intro m
  have hq := scR_qInt_mul_vDiff (m + 1)
  have h3 := congrArg scR (RMatTwo.thetaCoeff_succ m)
  rw [map_mul, map_mul, map_mul, scR_expQ] at h3
  have h1 := hP (m + 1)
  have h4 := exp_step m
  refine mul_left_cancel₀ (shR_ne_zero m) ?_
  rw [eR_eq, eR_eq, map_mul, map_mul, map_pow, map_neg, map_one, shiftS_scR, shiftS_exS, map_mul,
    shift_am]
  linear_combination (shR ((m + 1 : ℕ) : PR) * scR (thetaCoeff m) * (-1) ^ m) * h4 -
    ((-1) ^ m * exS (am (1 / 16) * qm (m + 1)) * (psiR - shiftS (2 * ((m + 1 : ℕ) : ℚ)) psiR) *
      scR (thetaCoeff (m + 1))) * hq +
    ((-1) ^ m * exS (am (1 / 16) * qm (m + 1)) * (psiR - shiftS (2 * ((m + 1 : ℕ) : ℚ)) psiR) *
      scR vDiff) * h3 +
    ((-1) ^ m * exS (am (1 / 16) * qm (m + 1)) * exS (am (m / 8)) * scR (thetaCoeff m)) * h1

end RibbonScalar

end UhSl2
