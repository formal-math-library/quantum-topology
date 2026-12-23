import Canon.Models.QuantumSl2H.RibbonScalarPsi

noncomputable section

open PowerSeries

namespace UhSl2

namespace RibbonScalar

open RibbonAlg

local notation "am" => algebraMap ℚ PR

/-- `p(x) ↦ p(-x)`. -/
def refl : PR →+* PR := Polynomial.compRingHom (-Polynomial.X)

/-- `p(x) ↦ p(-x)`, coefficientwise. -/
def reflS : PR⟦X⟧ →+* PR⟦X⟧ := PowerSeries.map refl

theorem refl_apply (p : PR) : refl p = p.comp (-Polynomial.X) := rfl

theorem refl_X : refl Polynomial.X = -Polynomial.X := Polynomial.X_comp

theorem refl_C (a : Polynomial ℚ) : refl (Polynomial.C a) = Polynomial.C a :=
  Polynomial.C_comp

theorem refl_am (c : ℚ) : refl (am c) = am c := by
  rw [Polynomial.algebraMap_apply, refl_C]

theorem refl_shift (a : ℚ) (p : PR) : refl (shift a p) = shift (-a) (refl p) := by
  simp only [refl_apply, shift_apply, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.neg_comp, map_neg]
  congr 1
  ring

theorem reflS_shiftS (a : ℚ) (p : PR⟦X⟧) : reflS (shiftS a p) = shiftS (-a) (reflS p) := by
  refine PowerSeries.ext fun n => ?_
  simp only [reflS, shiftS, coeff_map, refl_shift]

theorem reflS_scR (c : ℚ⟦X⟧) : reflS (scR c) = scR c := by
  refine PowerSeries.ext fun n => ?_
  simp only [reflS, scR, coeff_map, refl_am]

theorem reflS_C (p : PR) : reflS (C p) = C (refl p) := map_C _ _

theorem map_phi' (f : PR →+* PR) (hf : ∀ c, f (am c) = am c) (x m : PR) :
    PowerSeries.map f (phi x m) = phi (f x) (f m) := by
  refine PowerSeries.ext fun n => ?_
  simp only [phi, coeff_map, coeff_mul, map_mul, Scalar.dq, Scalar.evenSer, coeff_mk, hf]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  split_ifs
  · simp only [map_mul, map_sum, map_pow, hf, map_sub, map_one]
  · exact map_zero _

theorem reflS_phiR : reflS phiR = shiftS 2 phiR := by
  have hw : (-(Polynomial.X : PR) - 1) ^ 2 = (Polynomial.X + am 2 - 1) ^ 2 := by
    rw [map_ofNat]
    ring
  rw [phiR_eq, reflS, map_phi' refl refl_am, shiftS_phi, shift_X, shift_muP, refl_X, refl_C, phi,
    phi, hw]

theorem refl_feR : refl feR = efR := by
  simp only [feR, efR, map_rat_smul, map_sub, map_pow, map_add, refl_X, refl_C, map_neg]
  refine congrArg (fun p => (1 / 4 : ℚ) • (Polynomial.C Polynomial.X - p)) ?_
  ring

theorem reflS_psiR : reflS psiR = psi2R := by
  rw [psiR, map_mul, reflS_C, reflS_shiftS, reflS_phiR, shiftS_shiftS, neg_add_cancel,
    shiftS_zero, refl_feR, psi2R]

theorem reflS_prodR (m : ℕ) : reflS (prodR m) = prod2R m := by
  rw [prodR, map_prod, prod2R]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [reflS_shiftS, reflS_psiR, neg_mul]

theorem kinvProdR_eq (m : ℕ) :
    kinvProdR m = exS (am (1 / 16) *
      (-2 * (m : PR) * Polynomial.X + 2 * (m : PR) * ((m : PR) - 1))) := by
  induction m with
  | zero => simp [kinvProdR, exS, rescale_zero]
  | succ m ih =>
    rw [kinvProdR, Finset.prod_range_succ, ← kinvProdR, ih, expX_eq, shiftS_exS, map_mul,
      shift_am, shift_X, exp_mul_exp_eq_exp_add]
    refine congrArg (fun q => rescale q (exp PR)) ?_
    rw [show (am (-1 / 8)) = -(2 * am (1 / 16)) by rw [← am_eight, ← map_neg]; norm_num]
    simp only [map_mul, map_neg, map_ofNat, am_natCast, Nat.cast_add, Nat.cast_one]
    ring

theorem reflS_eR (m : ℕ) : reflS (eR m) = expX (1 / 8) *
    (scR (thetaCoeff m) * ((-1) ^ m * (kinvProdR m * shiftS (-2 * m) gaussX))) := by
  rw [eR_eq, map_mul, reflS_scR, map_mul, map_pow, map_neg, map_one, reflS, map_exS, kinvProdR_eq,
    gaussX_eq, shiftS_exS, exp_mul_exp_eq_exp_add, expX_eq]
  have e : refl (am (1 / 16) * qm m) = am (1 / 8) * Polynomial.X +
      (am (1 / 16) * (-2 * (m : PR) * Polynomial.X + 2 * (m : PR) * ((m : PR) - 1)) +
        shift (-2 * m) (am (-1 / 16) * Polynomial.X ^ 2)) := by
    rw [map_mul, map_mul, refl_am, shift_am, map_pow, shift_X, qm, am_eight,
      show (am (-1 / 16)) = -am (1 / 16) by rw [← map_neg]; norm_num]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, refl_X, map_natCast, map_one]
    ring
  rw [e]
  unfold exS
  rw [← exp_mul_exp_eq_exp_add (am (1 / 8) * Polynomial.X)]
  ring

theorem reflS_ribTermR (m : ℕ) : reflS (ribTermR m) = expX (1 / 8) * driTermR m := by
  rw [ribTermR_eq, map_mul, reflS_eR, reflS_prodR, driTermR]
  ring

theorem reflS_ribbonR (N : ℕ) : reflS (ribbonR N) = expX (1 / 8) * drinfeldR N := by
  rw [ribbonR, map_sum, drinfeldR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => reflS_ribTermR m

theorem refl_casR : refl casR = casR := by
  simp [casR, refl_apply, map_rat_smul]

theorem reflS_expR : reflS expR = expR := by
  refine PowerSeries.ext fun n => ?_
  simp only [reflS, expR, coeff_map, coeff_mk, map_rat_smul, map_pow, refl_casR]

theorem expX_mul_expX : expX (-1 / 8) * expX (1 / 8) = 1 := by
  rw [expX_eq, expX_eq, exp_mul_exp_eq_exp_add, ← add_mul, ← map_add]
  norm_num [exS, rescale_zero]

end RibbonScalar

end UhSl2
