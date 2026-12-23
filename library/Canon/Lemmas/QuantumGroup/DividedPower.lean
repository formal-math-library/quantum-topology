/-
Basic properties of quantum divided powers.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Canon.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Lemmas on quantum divided powers

The divided power `x^(n) = x^n / [n]_v!` of `Canon.QuantumGroup.DividedPower` satisfies
`x^(0) = 1`, `x^(1) = x`, `[n]_v! x^(n) = x^n` and the product rule
`x^(m) x^(n) = [m+n choose m]_v x^(m+n)`, the last two as long as the quantum factorial in
question does not vanish.  It is compatible with algebra homomorphisms, is unchanged under
`v ↦ v⁻¹` and is the ordinary divided power `x^n / n!` at `v = 1`.
-/

namespace QuantumGroup

section CommRing

variable {k U : Type*} [CommRing k] [Semiring U] [Algebra k U] (v : kˣ) (x : U)

/-- The zeroth divided power is `1`. -/
@[simp]
theorem dividedPower_zero : dividedPowerB v x 0 = 1 := by
  simp [dividedPowerB]

/-- The first divided power of `x` is `x`. -/
@[simp]
theorem dividedPower_one : dividedPowerB v x 1 = x := by
  simp [dividedPowerB]

/-- If the quantum factorial `[n]_v!` is a unit of the ground ring then `[n]_v! x^(n) = x^n`. -/
theorem qFactorial_smul_dividedPower_of_isUnit {n : ℕ} (h : IsUnit (qFactorial v n)) :
    qFactorial v n • dividedPowerB v x n = x ^ n := by
  rw [dividedPowerB, smul_smul, Ring.mul_inverse_cancel _ h, one_smul]

/-- If `[n]_v!` is a unit, the divided power `x^(n)` is the only `y` with `[n]_v! y = x^n`. -/
theorem eq_dividedPower_of_qFactorial_smul_eq {n : ℕ} (h : IsUnit (qFactorial v n)) {y : U}
    (hy : qFactorial v n • y = x ^ n) : y = dividedPowerB v x n := by
  rw [dividedPowerB, ← hy, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

end CommRing

variable {k U : Type*} [Field k] [Semiring U] [Algebra k U] (v : kˣ) (x : U)

/-- Over a field the divided power is `x^n` divided by the quantum factorial, the inverse being
taken in the field (so it is `0` when the quantum factorial vanishes). -/
theorem dividedPower_eq_inv_smul (n : ℕ) :
    dividedPowerB v x n = (qFactorial v n)⁻¹ • x ^ n := by
  rw [dividedPowerB, Ring.inverse_eq_inv']

/-- The second divided power is `x ^ 2 / (v + v⁻¹)`. -/
theorem dividedPower_two :
    dividedPowerB v x 2 = ((v : k) + ((v⁻¹ : kˣ) : k))⁻¹ • x ^ 2 := by
  rw [dividedPower_eq_inv_smul, qFactorial_two]

/-- If the quantum factorial `[n]_v!` does not vanish then `[n]_v! x^(n) = x^n`. -/
theorem qFactorial_smul_dividedPower {n : ℕ} (h : qFactorial v n ≠ 0) :
    qFactorial v n • dividedPowerB v x n = x ^ n := by
  rw [dividedPower_eq_inv_smul, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- If the quantum factorial `[n]_v!` vanishes then so does the divided power `x^(n)`, by
convention. -/
theorem dividedPower_of_qFactorial_eq_zero {n : ℕ} (h : qFactorial v n = 0) :
    dividedPowerB v x n = 0 := by
  rw [dividedPower_eq_inv_smul, h, inv_zero, zero_smul]

/-- The product rule `x^(m) x^(n) = [m+n choose m]_v x^(m+n)`, valid when `[m+n]_v! ≠ 0`. -/
theorem dividedPower_mul_dividedPower {m n : ℕ} (h : qFactorial v (m + n) ≠ 0) :
    dividedPowerB v x m * dividedPowerB v x n = qBinomial v (m + n) m • dividedPowerB v x (m + n) := by
  have hb := qBinomial_mul_qFactorial v (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at hb
  have hm : qFactorial v m ≠ 0 := by
    rintro h0
    rw [h0] at hb
    exact h (by rw [← hb]; ring)
  have hn : qFactorial v n ≠ 0 := by
    rintro h0
    rw [h0] at hb
    exact h (by rw [← hb]; ring)
  have hbn : qBinomial v (m + n) m ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hb
    exact h hb.symm
  simp only [dividedPower_eq_inv_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  congr 1
  rw [← hb]
  field_simp

/-- The rule `x x^(n) = [n+1]_v x^(n+1)`, valid when `[n+1]_v! ≠ 0`. -/
theorem mul_dividedPower {n : ℕ} (h : qFactorial v (n + 1) ≠ 0) :
    x * dividedPowerB v x n = qInt v ((n : ℤ) + 1) • dividedPowerB v x (n + 1) := by
  have h1 := dividedPower_mul_dividedPower v x (m := 1) (n := n) (by rwa [add_comm])
  rw [dividedPower_one, add_comm 1 n, qBinomial_one_right] at h1
  rw [h1]
  push_cast
  rfl

/-- Algebra homomorphisms commute with divided powers. -/
theorem map_dividedPower {U' : Type*} [Semiring U'] [Algebra k U'] (f : U →ₐ[k] U') (n : ℕ) :
    f (dividedPowerB v x n) = dividedPowerB v (f x) n := by
  rw [dividedPowerB, dividedPowerB, map_smul, map_pow]

/-- The divided powers with respect to `v⁻¹` and to `v` agree. -/
theorem dividedPower_inv (n : ℕ) : dividedPowerB v⁻¹ x n = dividedPowerB v x n := by
  rw [dividedPowerB, dividedPowerB, qFactorial_inv]

/-- At `v = 1` the quantum divided power is the ordinary divided power `x ^ n / n!`. -/
theorem dividedPower_one_unit (n : ℕ) :
    dividedPowerB (1 : kˣ) x n = ((n.factorial : k))⁻¹ • x ^ n := by
  rw [dividedPower_eq_inv_smul, qFactorial_one_unit]

/-- The divided power of a scalar multiple: `(c x)^(n) = c^n x^(n)`. -/
theorem dividedPower_smul (c : k) (n : ℕ) :
    dividedPowerB v (c • x) n = c ^ n • dividedPowerB v x n := by
  rw [dividedPowerB, dividedPowerB, smul_pow, smul_comm]

/-- If `a x = c x a` for a scalar `c`, then `a x^(n) = c^n x^(n) a`. -/
theorem mul_dividedPower_of_mul_eq_smul {a : U} {c : k} (h : a * x = c • (x * a)) (n : ℕ) :
    a * dividedPowerB v x n = c ^ n • (dividedPowerB v x n * a) := by
  have key : a * x ^ n = c ^ n • (x ^ n * a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
        ← mul_assoc, ← pow_succ, ← pow_succ]
  rw [dividedPowerB, mul_smul_comm, key, smul_mul_assoc, smul_comm]

end QuantumGroup
