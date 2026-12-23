/-
Quantum integers and factorials at roots of unity.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Quantum integers at roots of unity

The quantum integers `[1], …, [r - 1]` of `QuantumGroup.qInt` and their factorials do not vanish at
`v = A ^ 2` when `A` is a primitive `4r`-th root of unity of a field, or a primitive `2r`-th root of
unity with `r` odd.  This is what makes the coefficients of the Turaev–Viro state sums of level `r`
well defined.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- In a field, `[n]_v ≠ 0` as soon as `v^(2n) ≠ 1`. -/
theorem qInt_ne_zero (v : Kˣ) (n : ℕ) (h : v ^ (2 * n) ≠ 1) : qInt v (n : ℤ) ≠ (0 : K) := by
  intro h0
  have h1 := sub_inv_mul_qInt v (n : ℤ)
  rw [h0, mul_zero] at h1
  apply h
  have h3 : v ^ (n : ℤ) = v ^ (-(n : ℤ)) := Units.ext (sub_eq_zero.mp h1.symm)
  rw [zpow_neg, zpow_natCast] at h3
  rw [pow_mul', pow_two]
  exact mul_eq_one_iff_eq_inv.mpr h3

/-- The hypothesis on `v` under which the Turaev–Viro coefficients of level `r` are well behaved:
the quantum integers `[1]_v, …, [r - 1]_v` do not vanish. -/
def QIntNeZero (v : Kˣ) (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < r → qInt v (n : ℤ) ≠ (0 : K)

/-- If `[1]_v, …, [r - 1]_v` do not vanish, neither do the quantum factorials `[n]_v!`, `n < r`. -/
theorem QIntNeZero.qFactorial_ne_zero {v : Kˣ} {r : ℕ} (h : QIntNeZero v r) {n : ℕ} (hn : n < r) :
    qFactorial v n ≠ (0 : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    refine mul_ne_zero (ih (by omega)) ?_
    have := h (n + 1) (by omega) hn
    simpa using this

/-- For a primitive `4r`-th root of unity `A`, the quantum integers `[1], …, [r - 1]` at `A ^ 2` do
not vanish. -/
theorem qIntNeZero_of_isPrimitiveRoot_four_mul {A : Kˣ} {r : ℕ} (hA : IsPrimitiveRoot A (4 * r)) :
    QIntNeZero (A ^ 2) r := by
  intro n hn0 hnr
  apply qInt_ne_zero
  rw [← pow_mul]
  intro h
  have hdvd : 4 * r ∣ 2 * (2 * n) := (hA.pow_eq_one_iff_dvd _).mp h
  have : r ∣ n := by
    have h4 : 4 * r ∣ 4 * n := by simpa [← mul_assoc] using hdvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h4
  exact absurd (Nat.le_of_dvd hn0 this) (by omega)

/-- For an odd `r` and a primitive `2r`-th root of unity `A`, the quantum integers
`[1], …, [r - 1]` at `A ^ 2` do not vanish. -/
theorem qIntNeZero_of_isPrimitiveRoot_two_mul {A : Kˣ} {r : ℕ} (hr : Odd r)
    (hA : IsPrimitiveRoot A (2 * r)) : QIntNeZero (A ^ 2) r := by
  intro n hn0 hnr
  apply qInt_ne_zero
  rw [← pow_mul]
  intro h
  have hdvd : 2 * r ∣ 2 * (2 * n) := (hA.pow_eq_one_iff_dvd _).mp h
  have h2 : r ∣ 2 * n := (Nat.mul_dvd_mul_iff_left (by norm_num)).mp hdvd
  have : r ∣ n := (Nat.Coprime.dvd_mul_left (Nat.Coprime.symm (Nat.coprime_two_left.mpr hr))).mp h2
  exact absurd (Nat.le_of_dvd hn0 this) (by omega)

/-- For a primitive sixth root of unity `A`, the square `A ^ 2` is a root of `x ^ 2 + x + 1`. -/
theorem sq_sq_add_sq_add_one_of_isPrimitiveRoot_six {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    ((A : K) ^ 2) ^ 2 + (A : K) ^ 2 + 1 = 0 := by
  have h6 : (A : K) ^ 6 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  have h2 : (A : K) ^ 2 ≠ 1 := by
    intro h
    have : A ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
    have := (hA.pow_eq_one_iff_dvd 2).mp this
    omega
  have : ((A : K) ^ 2 - 1) * (((A : K) ^ 2) ^ 2 + (A : K) ^ 2 + 1) = 0 := by
    linear_combination h6
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h2
  · exact h

/-- For a primitive sixth root of unity `A`, the inverse of `A ^ 2` is `A ^ 4`. -/
theorem val_inv_sq_of_isPrimitiveRoot_six {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    (((A ^ 2)⁻¹ : Kˣ) : K) = ((A : K) ^ 2) ^ 2 := by
  have h6 : (A : K) ^ 6 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  exact inv_eq_of_mul_eq_one_right (by linear_combination h6)

end TuraevViro
