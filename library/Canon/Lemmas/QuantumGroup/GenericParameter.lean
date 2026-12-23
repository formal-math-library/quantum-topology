/-
Quantum numbers at a parameter that is not a root of unity.
-/
import Mathlib.FieldTheory.RatFunc.Degree
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Quantum numbers at a generic parameter

A unit `v` of a field is *not a root of unity* when `v ^ n = 1` only for `n = 0`; this is written
out as the hypothesis `∀ n : ℤ, v ^ n = 1 → n = 0`.  For such a `v` the quantum integers `[n]_v`
with `n ≠ 0` and all quantum factorials are nonzero, and `v - v⁻¹ ≠ 0`.  The indeterminate of a
field of rational functions is not a root of unity, which is the case of the generic quantum
group over `ℚ(q)`.
-/

namespace QuantumGroup

section Field

variable {k : Type*} [Field k] (v : kˣ)

/-- If `v` is not a root of unity then `v - v⁻¹ ≠ 0`. -/
theorem val_sub_val_inv_ne_zero (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) :
    (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := by
  intro h
  have h1 : v = v⁻¹ := Units.ext (sub_eq_zero.mp h)
  have h2 : v ^ (2 : ℤ) = 1 := by
    have h3 : v * v = 1 := by
      nth_rewrite 2 [h1]
      exact mul_inv_cancel v
    rw [← h3]
    exact zpow_two v
  exact absurd (hv 2 h2) (by norm_num)

/-- If `v` is not a root of unity then `[n]_v ≠ 0` for every integer `n ≠ 0`. -/
theorem qInt_ne_zero (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {n : ℤ} (hn : n ≠ 0) : qInt v n ≠ 0 := by
  have h0 : (v : k) - (v : k)⁻¹ ≠ 0 := by
    have := val_sub_val_inv_ne_zero v hv
    rwa [Units.val_inv_eq_inv_val] at this
  rw [Ne, qInt_eq_zero_iff v h0]
  intro h
  have := hv _ h
  omega

/-- If `v` is not a root of unity then no quantum factorial `[n]_v!` vanishes. -/
theorem qFactorial_ne_zero (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (n : ℕ) : qFactorial v n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    exact mul_ne_zero ih (qInt_ne_zero v hv (by omega))

/-- If `v` is not a root of unity then neither is `v ^ d` for a natural number `d ≠ 0`. -/
theorem pow_zpow_eq_one (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {d : ℕ} (hd : d ≠ 0) (n : ℤ)
    (h : (v ^ d) ^ n = 1) : n = 0 := by
  rw [← zpow_natCast, ← zpow_mul] at h
  rcases mul_eq_zero.mp (hv _ h) with h' | h'
  · exact absurd (by exact_mod_cast h') hd
  · exact h'

end Field

section RatFunc

variable {F : Type*} [Field F]

/-- The degree of an integer power of the indeterminate of a field of rational functions. -/
theorem intDegree_X_zpow (n : ℤ) : ((RatFunc.X : RatFunc F) ^ n).intDegree = n := by
  have hnat : ∀ m : ℕ, ((RatFunc.X : RatFunc F) ^ m).intDegree = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero m RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih,
        RatFunc.intDegree_X]
      push_cast
      rfl
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hnat]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, hnat]

/-- The indeterminate of a field of rational functions is not a root of unity. -/
theorem ratFuncX_zpow_eq_one (n : ℤ)
    (h : Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ n = 1) : n = 0 := by
  have h1 := congrArg (fun u : (RatFunc F)ˣ => (u : RatFunc F).intDegree) h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one, RatFunc.intDegree_one] at h1
  rw [← h1, intDegree_X_zpow]

end RatFunc

end QuantumGroup
