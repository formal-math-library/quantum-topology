/-
Divided powers of the negative of a product of two elements that commute up to a scalar.
-/
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QBinomialTheorem

/-!
# Divided powers of `-(x y)` for `y x = u² x y`

The values `-F_i K_i`, `-K_i⁻¹ E_i` of Lusztig's braid operators on the generators are negatives
of products of two elements that commute up to a power of the quantum parameter.  Their divided
powers are scalar multiples of a divided power times a power.

* `QuantumGroup.dividedPower_neg_mul_of_qcomm`:
  `(-(x y))^(n) = (-1)^n u^(n (n - 1)) x^(n) y^n`;
* `QuantumGroup.dividedPower_neg_mul_of_qcomm'`:
  `(-(y x))^(n) = (-1)^n u^(n (n + 1)) x^(n) y^n`.
-/

namespace QuantumGroup

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (v u : kˣ) {x y : A}

/-- If `y x = u² x y` then the divided powers of `-(x y)` at any parameter `v` are
`(-(x y))^(n) = (-1)^n u^(n (n - 1)) x^(n) y^n`. -/
theorem dividedPower_neg_mul_of_qcomm (h : y * x = ((u : k) ^ 2) • (x * y)) (n : ℕ) :
    dividedPowerB v (-(x * y)) n =
      ((-1 : k) ^ n * (u : k) ^ (n * (n - 1))) • (dividedPowerB v x n * y ^ n) := by
  have hneg : -(x * y) = (-1 : k) • (x * y) := by rw [neg_smul, one_smul]
  rw [dividedPowerB, dividedPowerB, hneg, smul_pow, mul_pow_of_qcomm u h n, smul_smul, smul_smul,
    smul_mul_assoc, smul_smul]
  congr 1
  ring

/-- If `y x = u² x y` then the divided powers of `-(y x)` at any parameter `v` are
`(-(y x))^(n) = (-1)^n u^(n (n + 1)) x^(n) y^n`. -/
theorem dividedPower_neg_mul_of_qcomm' (h : y * x = ((u : k) ^ 2) • (x * y)) (n : ℕ) :
    dividedPowerB v (-(y * x)) n =
      ((-1 : k) ^ n * (u : k) ^ (n * (n + 1))) • (dividedPowerB v x n * y ^ n) := by
  have hneg : -(y * x) = (-1 : k) • (y * x) := by rw [neg_smul, one_smul]
  rw [dividedPowerB, dividedPowerB, hneg, smul_pow, mul_pow_of_qcomm' u h n, smul_smul, smul_smul,
    smul_mul_assoc, smul_smul]
  congr 1
  ring

end QuantumGroup
