/-
Quantum integers and quantum factorials at a root of unity.
-/
import Canon.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Field.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-!
# Quantum integers at a root of unity

If `v ^ r = 1` and `v ≠ v⁻¹` in a field, the quantum integers satisfy `[r] = 0` and
`[r - n] = -[n]`, and the quantum factorials satisfy `[n]! [r - 1 - n]! = (-1)^n [r - 1]!` and
`[n]! = 0` for `n ≥ r`.  These
are the facts behind the symmetries `i ↦ r - 2 - i` of the face symbols and the `6j`-symbols of the
Turaev–Viro state sums at the level `r`.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- If `v ^ r = 1` and `v ≠ v⁻¹`, the quantum integer `[r]_v` vanishes. -/
theorem qInt_natCast_eq_zero_of_pow_eq_one {v : Kˣ} {r : ℕ} (hv : v ^ r = 1)
    (h2 : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) : qInt v (r : ℤ) = (0 : K) := by
  have h := sub_inv_mul_qInt v (r : ℤ)
  rw [zpow_neg, zpow_natCast, hv, inv_one, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left h2

/-- If `v ^ r = 1` and `v ≠ v⁻¹`, then `[r - n]_v = -[n]_v` for every integer `n`. -/
theorem qInt_natCast_sub_of_pow_eq_one {v : Kˣ} {r : ℕ} (hv : v ^ r = 1)
    (h2 : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (n : ℤ) : qInt v ((r : ℤ) - n) = -qInt v n := by
  rw [sub_eq_add_neg, qInt_add, qInt_natCast_eq_zero_of_pow_eq_one hv h2,
    zpow_neg (a := v) (r : ℤ), zpow_natCast, hv, inv_one, qInt_neg]
  simp

/-- If `v ^ r = 1` and `v ≠ v⁻¹`, then `[n]_v! [r - 1 - n]_v! = (-1)^n [r - 1]_v!` for `n < r`. -/
theorem qFactorial_mul_qFactorial_sub_of_pow_eq_one {v : Kˣ} {r : ℕ} (hv : v ^ r = 1)
    (h2 : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {n : ℕ} (hn : n < r) :
    qFactorial v n * qFactorial v (r - 1 - n) = (-1) ^ n * qFactorial v (r - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : r - 1 - n = (r - 1 - (n + 1)) + 1 := by omega
    have h3 := ih (by omega)
    rw [h1, qFactorial_succ] at h3
    have h4 : qInt v (((r - 1 - (n + 1) : ℕ) : ℤ) + 1) = -qInt v ((n : ℤ) + 1) := by
      rw [← qInt_natCast_sub_of_pow_eq_one hv h2]
      congr 1
      omega
    rw [h4] at h3
    rw [qFactorial_succ, pow_succ]
    linear_combination -h3

/-- If `[r]_v = 0`, the quantum factorials `[n]_v!` with `n ≥ r` vanish. -/
theorem qFactorial_eq_zero_of_qInt_eq_zero {v : Kˣ} {r : ℕ} (hr : 0 < r)
    (h : qInt v (r : ℤ) = (0 : K)) {n : ℕ} (hn : r ≤ n) : qFactorial v n = (0 : K) := by
  unfold qFactorial
  refine Finset.prod_eq_zero (i := r - 1) (Finset.mem_range.mpr (by omega)) ?_
  rw [← h]
  congr 1
  omega

/-- For a primitive `2r`-th root of unity `A` with `r ≥ 3`, the square `A ^ 2` differs from its
inverse. -/
theorem val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot {A : Kˣ} {r : ℕ} (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot A (2 * r)) : ((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) ≠ 0 := by
  intro h0
  have h1 : (A ^ 2 : Kˣ) = (A ^ 2)⁻¹ := Units.ext (sub_eq_zero.mp h0)
  have h3 : A ^ 4 = 1 := by
    have := mul_eq_one_iff_eq_inv.mpr h1
    rwa [← pow_add] at this
  have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 4).mp h3)
  omega

end TuraevViro
