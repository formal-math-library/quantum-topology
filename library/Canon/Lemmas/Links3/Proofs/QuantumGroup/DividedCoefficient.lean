import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.RCoefficient
import Canon.Published3.QuantumGroup.RMatrixDividedCoefficient

/-!
# The coefficients of divided powers in the R-matrix

The coefficients of the products of divided powers in the R-matrix that the proofs use are the
official ones: for quantum `sl₂`, for the inverse of the R-matrix of quantum `sl₂`, and along a word
for any Cartan datum.

## Main results

* `rankOneRCoeff_eq`, `rankOneRCoeffInv_eq`, `laurentRCoefficient_eq`
-/

namespace Published3.Links.DividedCoefficient

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The coefficients of the R-matrix of quantum `sl₂` in the proofs are the official ones. -/
theorem rankOneRCoeff_eq (t : ℕ) : Canon.rankOneRCoeff q t = rMatrixDividedCoeff q t := by
  have h : t * (t + 1) / 2 = t + t.choose 2 := by
    simpa [Nat.choose_succ_succ', mul_comm] using (Nat.choose_two_right (t + 1)).symm
  have e : (q : R) - (q⁻¹ : Rˣ) = q * (1 - ((q ^ 2)⁻¹ : Rˣ)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, sq, mul_inv, mul_inv_cancel_left]
  rw [Canon.rankOneRCoeff, rMatrixDividedCoeff, QuantumGroup.otherQFactorial_eq, h, e, mul_pow]
  ring

/-- The coefficients of the inverse of the R-matrix of quantum `sl₂` in the proofs are the official
coefficients of the R-matrix for the inverse parameter. -/
theorem rankOneRCoeffInv_eq (t : ℕ) :
    Canon.rankOneRCoeffInv q t = rMatrixDividedCoeff q⁻¹ t := by
  have h : -((t : ℤ) * ((t : ℤ) - 1)) = -(t.choose 2 : ℤ) - (t.choose 2 : ℤ) := by
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      push_cast
      linarith
  have e : ((q ^ (-((t : ℤ) * ((t : ℤ) - 1))) : Rˣ) : R) * (q : R) ^ t.choose 2 =
      (q⁻¹ : Rˣ) ^ t.choose 2 := by
    rw [h, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_add, sub_add_cancel, zpow_neg, zpow_natCast, inv_pow]
  rw [Canon.rankOneRCoeffInv, rankOneRCoeff_eq, rMatrixDividedCoeff, rMatrixDividedCoeff,
    QuantumGroup.qFactorial_inv, ← e, inv_inv, ← neg_sub (q : R), neg_pow ((q : R) - _)]
  ring

/-- The coefficients of the R-matrix along a word: those of the proofs are the official ones with
the variable of the Laurent polynomials as parameter. -/
theorem laurentRCoefficient_eq {I : Type*} (D : Canon.CartanDatum I) (w : List I)
    (n : Fin w.length → ℕ) : Canon.LusztigSpecialisation.laurentRCoefficient D w n =
      rMatrixWordCoeff (RootDatum.cartanDatum D) Canon.lusztigForm.laurentQ w n :=
  Finset.prod_congr rfl fun _ _ => rankOneRCoeff_eq _ _

end Published3.Links.DividedCoefficient
