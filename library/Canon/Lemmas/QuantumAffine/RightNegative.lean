import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finsupp.Order

/-!
# Right-negative exponent vectors

An exponent vector of a monomial in the variables `Y (i, a)` is right-negative when, on every
geometric progression `a, a q, a q², …` that it meets, the furthest exponents are nonpositive and
not all zero. Such vectors are closed under sums and only the zero one is dominant. The inverse of
each `A (i, a)` is right-negative, so this separates the highest monomial of a fundamental module
from all others.
-/

namespace QuantumAffine

variable {I G : Type*} [CommGroup G] {q : G}

/-- An exponent vector is right-negative for `q` when, to the right of each point of its
support, the last layer that it meets has no positive and some negative exponent. -/
def RightNegative (q : G) (m : I × G →₀ ℤ) : Prop :=
  ∀ i a, m (i, a) ≠ 0 → ∃ n : ℕ, (∃ j, m (j, a * q ^ n) < 0) ∧
    (∀ j, m (j, a * q ^ n) ≤ 0) ∧ ∀ j k, n < k → m (j, a * q ^ k) = 0

namespace RightNegative

variable {m m' : I × G →₀ ℤ}

/-- The zero exponent vector is right-negative. -/
theorem zero : RightNegative q (0 : I × G →₀ ℤ) := fun _ _ h => absurd rfl h

/-- A sum of right-negative exponent vectors is right-negative. -/
theorem add (hm : RightNegative q m) (hm' : RightNegative q m') :
    RightNegative q (m + m') := by
  have key : ∀ {m m' : I × G →₀ ℤ}, RightNegative q m → RightNegative q m' → ∀ i a,
      m (i, a) ≠ 0 → ∃ n : ℕ, (∃ j, (m + m') (j, a * q ^ n) < 0) ∧
        (∀ j, (m + m') (j, a * q ^ n) ≤ 0) ∧ ∀ j k, n < k → (m + m') (j, a * q ^ k) = 0 := by
    intro m m' hm hm' i a h
    obtain ⟨n, ⟨j₀, hneg⟩, hle, hzero⟩ := hm i a h
    by_cases hfar : ∃ j k, n < k ∧ m' (j, a * q ^ k) ≠ 0
    · obtain ⟨j, k, hk, hne⟩ := hfar
      obtain ⟨n', ⟨j', hneg'⟩, hle', hzero'⟩ := hm' j _ hne
      simp only [mul_assoc, ← pow_add] at hneg' hle' hzero'
      refine ⟨k + n', ⟨j', ?_⟩, fun l => ?_, fun l k' hk' => ?_⟩
      · rw [Finsupp.add_apply, hzero j' _ (by omega), zero_add]; exact hneg'
      · rw [Finsupp.add_apply, hzero l _ (by omega), zero_add]; exact hle' l
      · have := hzero' l (k' - k) (by omega)
        rw [show k + (k' - k) = k' by omega] at this
        rw [Finsupp.add_apply, hzero l k' (by omega), this, add_zero]
    · push Not at hfar
      have hle' : ∀ j, m' (j, a * q ^ n) ≤ 0 := by
        intro j
        by_contra hj
        obtain ⟨n', ⟨j', hneg'⟩, hle', -⟩ := hm' j _ (ne_of_gt (not_le.mp hj))
        rcases Nat.eq_zero_or_pos n' with rfl | hn'
        · exact hj (by simpa using hle' j)
        · rw [mul_assoc, ← pow_add] at hneg'
          exact hneg'.ne (hfar j' (n + n') (by omega))
      refine ⟨n, ⟨j₀, ?_⟩, fun j => ?_, fun j k hk => ?_⟩
      · rw [Finsupp.add_apply]; exact add_neg_of_neg_of_nonpos hneg (hle' j₀)
      · rw [Finsupp.add_apply]; exact add_nonpos (hle j) (hle' j)
      · rw [Finsupp.add_apply, hzero j k hk, hfar j k hk, add_zero]
  intro i a h
  by_cases h0 : m (i, a) = 0
  · rw [add_comm]
    exact key hm' hm i a (by simpa [h0] using h)
  · exact key hm hm' i a h0

/-- Natural multiples of a right-negative exponent vector are right-negative. -/
theorem nsmul (hm : RightNegative q m) (k : ℕ) : RightNegative q (k • m) := by
  induction k with
  | zero => rw [zero_nsmul]; exact zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hm

/-- A finite sum of right-negative exponent vectors is right-negative. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → I × G →₀ ℤ}
    (h : ∀ x ∈ s, RightNegative q (f x)) : RightNegative q (∑ x ∈ s, f x) :=
  Finset.sum_induction f (RightNegative q) (fun _ _ => add) zero h

/-- A right-negative exponent vector with no negative entry is zero. -/
theorem eq_zero_of_nonneg (hm : RightNegative q m) (h : 0 ≤ m) : m = 0 := by
  ext ⟨i, a⟩
  by_contra hne
  obtain ⟨n, ⟨j, hj⟩, -⟩ := hm i a hne
  exact (h (j, a * q ^ n)).not_gt hj

/-- A nonzero right-negative exponent vector has a negative entry. -/
theorem exists_neg (hm : RightNegative q m) (h : m ≠ 0) : ∃ x, m x < 0 := by
  by_contra hx
  push Not at hx
  exact h (hm.eq_zero_of_nonneg hx)

/-- An exponent vector is right-negative when its support lies on one progression, at or to
the left of a point `b`, with no positive and some negative exponent at `b`. -/
theorem of_top (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {b : G}
    (hneg : ∃ j, m (j, b) < 0) (hle : ∀ j, m (j, b) ≤ 0)
    (hsupp : ∀ i a, m (i, a) ≠ 0 → ∃ k : ℕ, a * q ^ k = b) : RightNegative q m := by
  intro i a h
  obtain ⟨k, hk⟩ := hsupp i a h
  refine ⟨k, by rwa [hk], by rwa [hk], fun j k' hk' => ?_⟩
  by_contra hne
  obtain ⟨l, hl⟩ := hsupp j _ hne
  rw [mul_assoc, ← pow_add] at hl
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k ≤ k' + l by omega)
  rw [hd, pow_add, ← mul_assoc, hk] at hl
  exact hq d (by omega) (mul_eq_left.mp hl)

end RightNegative

end QuantumAffine
