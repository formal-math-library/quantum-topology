/-
Quantum integers and factorials at a root of unity.
-/
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Canon.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Quantum factorials at a root of unity

Let `v` be a unit of an integral domain with `v ^ p = 1` and `v ^ 2 ≠ 1`.  Then the quantum
integer `[p]` at `v` vanishes, and with it the quantum factorial `[p]!`.  If `v` is a primitive
`p`-th root of unity and `p` is odd, the quantum integers `[m]` with `0 < m < p` do not vanish,
so that `[p]!` is the first quantum factorial that does.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] [IsDomain R] (v : Rˣ)

/-- If `v ^ p = 1` and `v ^ 2 ≠ 1`, the quantum integer `[p]` at `v` vanishes. -/
theorem qInt_eq_zero_of_pow_eq_one (p : ℕ) (h1 : v ^ p = 1) (h2 : v ^ 2 ≠ 1) :
    qInt v (p : ℤ) = 0 := by
  have h := sub_inv_mul_qInt v (p : ℤ)
  rw [zpow_neg, zpow_natCast, h1, inv_one, sub_self] at h
  refine (mul_eq_zero.mp h).resolve_left fun h0 => h2 ?_
  have h3 : v = v⁻¹ := Units.ext (sub_eq_zero.mp h0)
  rw [pow_two]
  exact mul_eq_one_iff_eq_inv.mpr h3

/-- If `v ^ p = 1` with `p > 0` and `v ^ 2 ≠ 1`, the quantum factorial `[p]!` at `v`
vanishes. -/
theorem qFactorial_eq_zero_of_pow_eq_one (p : ℕ) (hp : 0 < p) (h1 : v ^ p = 1)
    (h2 : v ^ 2 ≠ 1) : qFactorial v p = 0 := by
  unfold qFactorial
  refine Finset.prod_eq_zero (i := p - 1) (Finset.mem_range.mpr (by omega)) ?_
  rw [← qInt_eq_zero_of_pow_eq_one v p h1 h2]
  congr 1
  omega

omit [IsDomain R] in
/-- The square of a primitive root of unity of odd order `p > 1` is not `1`. -/
theorem sq_ne_one_of_isPrimitiveRoot {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (hv : IsPrimitiveRoot v p) : v ^ 2 ≠ 1 := by
  intro h
  have h1 : p ∣ 2 := (hv.pow_eq_one_iff_dvd 2).mp h
  have h2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h1
  obtain ⟨m, hm⟩ := hodd
  omega

omit [IsDomain R] in
/-- A primitive root of unity of odd order `p > 1` differs from its inverse. -/
theorem val_sub_val_inv_ne_zero_of_isPrimitiveRoot {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (hv : IsPrimitiveRoot v p) : (v : R) - ((v⁻¹ : Rˣ) : R) ≠ 0 := by
  intro h0
  have h3 : v = v⁻¹ := Units.ext (sub_eq_zero.mp h0)
  refine sq_ne_one_of_isPrimitiveRoot v hp hodd hv ?_
  rw [pow_two]
  exact mul_eq_one_iff_eq_inv.mpr h3

omit [IsDomain R] in
/-- At a primitive root of unity `v` of odd order `p`, the quantum integers `[m]` with
`0 < m < p` do not vanish. -/
theorem qInt_ne_zero_of_isPrimitiveRoot {p : ℕ} (hodd : Odd p) (hv : IsPrimitiveRoot v p)
    {m : ℕ} (h0 : 0 < m) (hm : m < p) : qInt v (m : ℤ) ≠ 0 := by
  intro h
  have h1 := sub_inv_mul_qInt v (m : ℤ)
  rw [h, mul_zero] at h1
  have h2 : v ^ (m + m) = 1 := by
    have h3 : (v ^ (m : ℤ) : Rˣ) = v ^ (-(m : ℤ)) := Units.ext (sub_eq_zero.mp h1.symm)
    rw [zpow_neg, zpow_natCast, ← mul_eq_one_iff_eq_inv, ← pow_add] at h3
    exact h3
  have h4 : p ∣ m * 2 := by
    rw [mul_two]
    exact (hv.pow_eq_one_iff_dvd _).mp h2
  have h5 : p ∣ m := Nat.Coprime.dvd_of_dvd_mul_right hodd.coprime_two_right h4
  exact absurd (Nat.le_of_dvd h0 h5) (not_le.mpr hm)

/-- At a primitive root of unity `v` of odd order `p`, the quantum factorials `[n]!` with
`n < p` do not vanish. -/
theorem qFactorial_ne_zero_of_isPrimitiveRoot {p : ℕ} (hodd : Odd p) (hv : IsPrimitiveRoot v p)
    {n : ℕ} (hn : n < p) : qFactorial v n ≠ 0 := by
  unfold qFactorial
  refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  have hk' : k < n := Finset.mem_range.mp hk
  have h := qInt_ne_zero_of_isPrimitiveRoot v hodd hv (Nat.succ_pos k) (by omega : k + 1 < p)
  rw [Nat.cast_succ] at h
  exact h

end QuantumGroup
