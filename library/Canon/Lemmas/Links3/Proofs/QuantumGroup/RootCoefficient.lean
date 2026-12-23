import Canon.Lemmas.QuantumInvariant.BraidingInverse
import Canon.Published3.QuantumGroup.RMatrixDividedCoefficient

/-!
# The coefficients of a root factor of the R-matrix

The coefficients of the products of divided powers in a root factor of the R-matrix, as the proof of
the formula for its inverse writes them, are the official ones of quantum `sl₂`.

## Main results

* `rootCoeff_eq`: the coefficients agree.
-/

namespace Published3.Links.RootCoefficient

/-- **The coefficients of a root factor** are the official coefficients of the R-matrix. -/
theorem rootCoeff_eq {R : Type*} [CommRing R] (v : Rˣ) (t : ℕ) :
    QuantumGroup.rootCoeff v t = rMatrixDividedCoeff v t := by
  have h : t * (t + 1) / 2 = t + t.choose 2 := by
    simpa [Nat.choose_succ_succ', mul_comm] using (Nat.choose_two_right (t + 1)).symm
  have e : (v : R) - (v⁻¹ : Rˣ) = v * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, ← zpow_one_add]
    norm_num
  rw [QuantumGroup.rootCoeff, rMatrixDividedCoeff, h, e, mul_pow, pow_add, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  ring

end Published3.Links.RootCoefficient
