/-
The quantum binomial theorem at a parameter whose square is a primitive root of unity.
-/
import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# `(x + y) ^ r = 0` for `q`-commuting nilpotents

Let `q ^ 2` be a primitive `r`-th root of unity in a field. The Gaussian binomial coefficients
`[r choose s]`, `0 < s < r`, vanish at `q`, so two `q`-commuting elements whose `r`-th powers
vanish have a sum with the same property.

## Main results

* `QuantumGroup.qBinomial_eq_zero_of_isPrimitiveRoot`: the coefficients vanish.
* `QuantumGroup.add_pow_eq_zero_of_isPrimitiveRoot`: the consequence for sums.
-/

namespace QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {r : ℕ}

/-- If `q ^ 2` is a primitive `r`-th root of unity, `[r choose s]` vanishes at `q` for
`0 < s < r`. -/
theorem qBinomial_eq_zero_of_isPrimitiveRoot (hq : IsPrimitiveRoot ((q : k) ^ 2) r) {s : ℕ}
    (hs : 0 < s) (hsr : s < r) : qBinomial q r s = 0 := by
  have hv : (q : k) - (q : k)⁻¹ ≠ 0 := fun h => by
    refine hq.ne_one (by omega) ?_
    have hq2 : (q : k) * q = 1 := by
      conv_lhs => arg 2; rw [sub_eq_zero.1 h]
      exact mul_inv_cancel₀ q.ne_zero
    rw [pow_two, hq2]
  have hint : ∀ n : ℕ, qInt q (n : ℤ) = 0 ↔ r ∣ n := fun n => by
    rw [qInt_eq_zero_iff q hv, ← hq.pow_eq_one_iff_dvd, ← pow_mul, ← Units.val_inj,
      show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          Units.val_pow_eq_pow_val,
      Units.val_one]
  have hne : ∀ t < r, qFactorial q t ≠ 0 := fun t ht => by
    induction t with
    | zero => simp [qFactorial]
    | succ t ih =>
      rw [qFactorial_succ]
      refine mul_ne_zero (ih (by omega)) ?_
      rw [Ne, show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; rfl, hint]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hzero : qFactorial q r = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [qFactorial_succ, show qInt q ((m : ℤ) + 1) = 0 from by
      rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, hint], mul_zero]
  have h := qBinomial_mul_qFactorial q hsr.le
  rw [hzero] at h
  exact (mul_eq_zero.1 h).resolve_right (mul_ne_zero (hne s hsr) (hne _ (by omega)))

/-- If `q ^ 2` is a primitive `r`-th root of unity, `y x = q² x y` and `x ^ r = 0 = y ^ r`, then
`(x + y) ^ r = 0`. -/
theorem add_pow_eq_zero_of_isPrimitiveRoot {A : Type*} [Ring A] [Algebra k A] {x y : A}
    (hq : IsPrimitiveRoot ((q : k) ^ 2) r) (h : y * x = ((q : k) ^ 2) • (x * y))
    (hx : x ^ r = 0) (hy : y ^ r = 0) : (x + y) ^ r = 0 := by
  rw [add_pow_of_qcomm q h r]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_range] at hs
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [Nat.sub_zero, hy, mul_zero, smul_zero]
  · rcases Nat.lt_or_ge s r with hsr | hsr
    · rw [qBinomial_eq_zero_of_isPrimitiveRoot hq hs0 hsr, mul_zero, zero_smul]
    · rw [show s = r by omega, hx, zero_mul, smul_zero]

end QuantumGroup
