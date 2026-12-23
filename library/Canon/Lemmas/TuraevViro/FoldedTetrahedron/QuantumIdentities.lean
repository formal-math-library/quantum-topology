/-
Identities between products of two balanced quantum integers.
-/
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Mathlib.Tactic.LinearCombination

/-!
# Products of two quantum integers

For a unit `v` of `ℂ` with `v ≠ v⁻¹` the balanced integers `[n] = (v^n - v^{-n}) / (v - v⁻¹)`
satisfy the addition rules for products of two of them that telescoping sums over colours use.

## Main results

* `QuantumGroup.balancedInt_mul_sub_mul_shift`: `[a][b] - [a + x][b - x] = [x][a - b + x]`.
* `QuantumGroup.balancedInt_sq_sub_sq_shift`: `[a]² - [a - x]² = [x][2 a - x]`.
* `QuantumGroup.balancedInt_mul_add_mul`: `[j][a - k] + [k][a + j] = [a][j + k]`.
-/

namespace QuantumGroup

variable {v : ℂˣ}

/-- `[a][b] - [a + x][b - x] = [x][a - b + x]`. -/
theorem balancedInt_mul_sub_mul_shift (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (a b x : ℤ) :
    balancedInt v a * balancedInt v b - balancedInt v (a + x) * balancedInt v (b - x) =
      balancedInt v x * balancedInt v (a - b + x) := by
  have key := sub_inv_mul_balancedInt_eq_zpow_sub v
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  have h (m n : ℤ) : ((v : ℂ) - (v : ℂ)⁻¹) ^ 2 * (balancedInt v m * balancedInt v n) =
      ((v : ℂ) ^ m - (v : ℂ) ^ (-m)) * ((v : ℂ) ^ n - (v : ℂ) ^ (-n)) := by
    rw [← key, ← key]; ring
  rw [mul_sub, h, h, h]
  simp only [zpow_add₀ v.ne_zero, zpow_sub₀ v.ne_zero, zpow_neg]
  have := zpow_ne_zero a v.ne_zero
  have := zpow_ne_zero b v.ne_zero
  have := zpow_ne_zero x v.ne_zero
  field_simp
  ring

/-- `[a]² - [a - x]² = [x][2 a - x]`. -/
theorem balancedInt_sq_sub_sq_shift (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (a x : ℤ) :
    balancedInt v a ^ 2 - balancedInt v (a - x) ^ 2 =
      balancedInt v x * balancedInt v (2 * a - x) := by
  have key := sub_inv_mul_balancedInt_eq_zpow_sub v
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  have h (m n : ℤ) : ((v : ℂ) - (v : ℂ)⁻¹) ^ 2 * (balancedInt v m * balancedInt v n) =
      ((v : ℂ) ^ m - (v : ℂ) ^ (-m)) * ((v : ℂ) ^ n - (v : ℂ) ^ (-n)) := by
    rw [← key, ← key]; ring
  simp only [sq (balancedInt v _)]
  rw [mul_sub, h, h, h, two_mul]
  simp only [zpow_add₀ v.ne_zero, zpow_sub₀ v.ne_zero, zpow_neg]
  have := zpow_ne_zero a v.ne_zero
  have := zpow_ne_zero x v.ne_zero
  field_simp
  ring

/-- `[j][a - k] + [k][a + j] = [a][j + k]`. -/
theorem balancedInt_mul_add_mul (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (a j k : ℤ) :
    balancedInt v j * balancedInt v (a - k) + balancedInt v k * balancedInt v (a + j) =
      balancedInt v a * balancedInt v (j + k) := by
  have key := sub_inv_mul_balancedInt_eq_zpow_sub v
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  have h (m n : ℤ) : ((v : ℂ) - (v : ℂ)⁻¹) ^ 2 * (balancedInt v m * balancedInt v n) =
      ((v : ℂ) ^ m - (v : ℂ) ^ (-m)) * ((v : ℂ) ^ n - (v : ℂ) ^ (-n)) := by
    rw [← key, ← key]; ring
  rw [mul_add, h, h, h]
  simp only [zpow_add₀ v.ne_zero, zpow_sub₀ v.ne_zero, zpow_neg]
  have := zpow_ne_zero a v.ne_zero
  have := zpow_ne_zero j v.ne_zero
  have := zpow_ne_zero k v.ne_zero
  field_simp
  ring

end QuantumGroup
