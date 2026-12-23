/-
Interpolation of an integral vector which a signed permutation nearly keeps.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Interpolation of twists

Twists along a multicurve form an integral vector, which a mapping class permutes up to sign and
up to a bounded error.  The vector is joined to zero by small steps of vectors with the same
property, by rounding down a straight segment.

## Main results

* `NormalSurfaces.Conjugacy.exists_interpolation`: the steps.
-/

namespace NormalSurfaces.Conjugacy

/-- The quotient of a negated number is the negated quotient up to one. -/
theorem natAbs_neg_ediv_add_ediv_le {n : ℤ} (hn : 0 < n) (a : ℤ) :
    ((-a) / n + a / n).natAbs ≤ 1 := by
  have h1 := Int.emod_add_mul_ediv a n
  have h2 := Int.emod_add_mul_ediv (-a) n
  have h3 := Int.emod_nonneg a hn.ne'
  have h4 := Int.emod_nonneg (-a) hn.ne'
  have h5 := Int.emod_lt_of_pos a hn
  have h6 := Int.emod_lt_of_pos (-a) hn
  have h7 : n * ((-a) / n + a / n) = -(a % n + (-a) % n) := by linarith
  have h8 : -2 < (-a) / n + a / n := by nlinarith
  have h9 : (-a) / n + a / n < 1 := by nlinarith
  omega

/-- Quotients of numbers at most `M * n` apart are at most `M + 1` apart. -/
theorem natAbs_ediv_sub_ediv_le {n : ℤ} (hn : 0 < n) {a b : ℤ} {M : ℕ}
    (h : ((a - b).natAbs : ℤ) ≤ M * n) : (a / n - b / n).natAbs ≤ M + 1 := by
  have h1 := Int.emod_add_mul_ediv a n
  have h2 := Int.emod_add_mul_ediv b n
  have h3 := Int.emod_nonneg a hn.ne'
  have h4 := Int.emod_nonneg b hn.ne'
  have h5 := Int.emod_lt_of_pos a hn
  have h6 := Int.emod_lt_of_pos b hn
  have h7 : n * (a / n - b / n) = (a - b) - (a % n - b % n) := by linarith
  have hab : -((M : ℤ) * n) ≤ a - b ∧ a - b ≤ (M : ℤ) * n := by omega
  have h8 : -((M : ℤ) + 2) < a / n - b / n := by nlinarith
  have h9 : a / n - b / n < (M : ℤ) + 2 := by nlinarith
  omega

/-- **Interpolation.**  An integral vector is joined to zero by steps of size at most two, and
each permutation with signs which keeps the vector up to `D` keeps every step up to `D + 2`. -/
theorem exists_interpolation {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∃ (n : ℕ) (s : ℕ → ι → ℤ), (∀ c, s 0 c = 0) ∧ (∀ c, s n c = k c) ∧
      (∀ j < n, ∀ c, (s (j + 1) c - s j c).natAbs ≤ 2) ∧
      ∀ (π : ι → ι) (ε : ι → ℤ) (D : ℕ), (∀ c, ε c = 1 ∨ ε c = -1) →
        (∀ c, (k (π c) - ε c * k c).natAbs ≤ D) →
        ∀ j ≤ n, ∀ c, (s j (π c) - ε c * s j c).natAbs ≤ D + 2 := by
  set n : ℕ := (∑ c, (k c).natAbs) + 1 with hn
  have hpos : (0 : ℤ) < n := by omega
  refine ⟨n, fun j c => k c * j / n, fun c => by simp, fun c => ?_, fun j _ c => ?_,
    fun π ε D hε hπ j hj c => ?_⟩
  · show k c * n / n = k c
    rw [Int.mul_ediv_cancel _ hpos.ne']
  · refine natAbs_ediv_sub_ediv_le hpos ?_
    rw [show k c * ((j + 1 : ℕ) : ℤ) - k c * j = k c by push_cast; ring]
    have := Finset.single_le_sum (fun c _ => Nat.zero_le (k c).natAbs) (Finset.mem_univ c)
    omega
  · show (k (π c) * j / n - ε c * (k c * j / n)).natAbs ≤ D + 2
    have h1 : (k (π c) * j / n - ε c * k c * j / n).natAbs ≤ D + 1 := by
      refine natAbs_ediv_sub_ediv_le hpos ?_
      rw [show k (π c) * (j : ℤ) - ε c * k c * j = (k (π c) - ε c * k c) * j by ring,
        Int.natAbs_mul, Int.natAbs_natCast]
      exact_mod_cast Nat.mul_le_mul (hπ c) hj
    rcases hε c with h | h
    · rw [h] at h1 ⊢
      simp only [one_mul] at h1 ⊢
      omega
    · rw [h, neg_one_mul, neg_mul] at h1
      rw [h, neg_one_mul]
      have := natAbs_neg_ediv_add_ediv_le hpos (k c * (j : ℤ))
      omega

end NormalSurfaces.Conjugacy
