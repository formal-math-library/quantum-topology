/-
The group algebra of a cyclic group of odd order, as used for the fusion rules of the
metaplectic modular categories.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# The group algebra of `ℤ/n` and sums of opposite basis elements

In the real group algebra of `ℤ/n` write `e g` for the basis element of `g`.  The elements
`e x + e (-x)` multiply like the characters of the two-dimensional representations of a
dihedral group, and the sum of all the `e g` absorbs every basis element.  For `n = 2 r + 1`
the sum of all the `e g` is `e 0` plus the sum of the `e k + e (-k)` over `1 ≤ k ≤ r`.

These facts give a faithful model of the fusion rules of `SO(N)₂`, `N` odd, in a commutative
ring, from which their associativity follows.
-/

namespace Metaplectic

open AddMonoidAlgebra

variable {n : ℕ} [NeZero n]

/-- The sum of all basis elements of the group algebra of `ℤ/n` absorbs each basis element. -/
theorem sum_single_mul_single (g : ZMod n) :
    (∑ h : ZMod n, single h (1 : ℝ)) * single g 1 = ∑ h : ZMod n, single h (1 : ℝ) := by
  rw [Finset.sum_mul]
  simp only [single_mul_single, mul_one]
  exact Fintype.sum_equiv (Equiv.addRight g) _ _ (fun x => rfl)

/-- The square of the sum of all basis elements of the group algebra of `ℤ/n` is `n` times
that sum. -/
theorem sum_single_mul_sum_single :
    (∑ h : ZMod n, single h (1 : ℝ)) * ∑ h : ZMod n, single h (1 : ℝ) =
      (n : ℝ) • ∑ h : ZMod n, single h (1 : ℝ) := by
  conv_lhs => rw [Finset.mul_sum]
  simp only [sum_single_mul_single]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  exact (Nat.cast_smul_eq_nsmul ℝ n (∑ h : ZMod n, single h (1 : ℝ))).symm

/-- Every coefficient of the sum of all basis elements is `1`. -/
theorem coeff_sum_single (g : ZMod n) : (∑ h : ZMod n, single h (1 : ℝ)).coeff g = 1 := by
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The product of two sums of opposite basis elements:
`(e x + e (-x)) (e y + e (-y)) = (e (x + y) + e (-(x + y))) + (e (x - y) + e (-(x - y)))`. -/
theorem pair_mul_pair {M : Type*} [AddCommGroup M] (x y : M) :
    (single x (1 : ℝ) + single (-x) 1) * (single y 1 + single (-y) 1) =
      (single (x + y) 1 + single (-(x + y)) 1) + (single (x - y) 1 + single (-(x - y)) 1) := by
  simp only [add_mul, mul_add, single_mul_single, mul_one, neg_add, sub_eq_add_neg]
  rw [add_comm (-x) y]
  abel_nf

/-- The sum `e z + e (-z)` depends on `z` only up to sign. -/
theorem pair_eq_of_eq_or_eq_neg {M : Type*} [AddCommGroup M] {z x : M} (h : z = x ∨ z = -x) :
    single z (1 : ℝ) + single (-z) 1 = single x 1 + single (-x) 1 := by
  rcases h with rfl | rfl
  · rfl
  · rw [neg_neg, add_comm]

/-- The coefficients of `e x + e (-x)`. -/
theorem coeff_pair {M : Type*} [AddCommGroup M] [DecidableEq M] (x z : M) :
    (single x (1 : ℝ) + single (-x) 1).coeff z =
      (if x = z then 1 else 0) + if -x = z then 1 else 0 := by
  simp [Finsupp.single_apply]

/-- A sum over `ℤ/n` as a sum over the natural numbers below `n`. -/
theorem sum_zmod_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ZMod n → A) :
    ∑ g : ZMod n, f g = ∑ m ∈ Finset.range n, f (m : ZMod n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => f (m : ZMod n)) n]
  refine (Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_).symm
  congr 1
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact Fin.cast_val_eq_self i

/-- A sum over `ℤ/(2r+1)` split into the term at `0` and the terms at `k` and `-k` for
`1 ≤ k ≤ r`. -/
theorem sum_zmod_eq_add_sum_pair {A : Type*} [AddCommMonoid A] (r : ℕ)
    (f : ZMod (2 * r + 1) → A) :
    ∑ g : ZMod (2 * r + 1), f g =
      f 0 + ∑ k ∈ Finset.Icc 1 r, (f (k : ZMod (2 * r + 1)) + f (-(k : ZMod (2 * r + 1)))) := by
  rw [sum_zmod_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
    ← Finset.sum_Ico_consecutive _ (Nat.le_add_left 1 r) (by omega : r + 1 ≤ 2 * r + 1),
    Finset.sum_add_distrib, Finset.Ico_add_one_right_eq_Icc, Nat.cast_zero]
  congr 2
  have h := Finset.sum_Ico_reflect (fun m : ℕ => f (m : ZMod (2 * r + 1))) 1
    (by omega : r + 1 ≤ 2 * r + 1 + 1)
  have e1 : 2 * r + 1 + 1 - (r + 1) = r + 1 := by omega
  have e2 : 2 * r + 1 + 1 - 1 = 2 * r + 1 := by omega
  rw [e1, e2, Finset.Ico_add_one_right_eq_Icc] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * r + 1 := by
    have := (Finset.mem_Icc.1 hk).2
    omega
  rw [Nat.cast_sub hk', ZMod.natCast_self, zero_sub]

/-- For `1 ≤ k ≤ r` the class of `k` modulo `2 r + 1` is not zero. -/
theorem natCast_ne_zero_of_le {r k : ℕ} (hk : 1 ≤ k ∧ k ≤ r) :
    ((k : ℕ) : ZMod (2 * r + 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- For `j, k ≤ r` the classes of `j` and `k` modulo `2 r + 1` agree only if `j = k`. -/
theorem natCast_eq_natCast_iff_of_le {r j k : ℕ} (hj : j ≤ r) (hk : k ≤ r) :
    ((j : ℕ) : ZMod (2 * r + 1)) = (k : ZMod (2 * r + 1)) ↔ j = k := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For `1 ≤ j, k ≤ r` the class of `k` modulo `2 r + 1` is not the opposite of that of `j`. -/
theorem neg_natCast_ne_natCast_of_le {r j k : ℕ} (hj : 1 ≤ j ∧ j ≤ r) (hk : 1 ≤ k ∧ k ≤ r) :
    -((j : ℕ) : ZMod (2 * r + 1)) ≠ (k : ZMod (2 * r + 1)) := by
  rw [Ne, neg_eq_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- The class modulo `2 r + 1` of `min (i + j) (2 r + 1 - i - j)` is the sum of the classes
of `i` and `j` or its opposite. -/
theorem natCast_min_eq_or {r i j : ℕ} (h : i + j ≤ 2 * r + 1) :
    ((min (i + j) (2 * r + 1 - i - j) : ℕ) : ZMod (2 * r + 1)) = (i : ZMod (2 * r + 1)) + j ∨
      ((min (i + j) (2 * r + 1 - i - j) : ℕ) : ZMod (2 * r + 1)) =
        -((i : ZMod (2 * r + 1)) + j) := by
  rcases min_choice (i + j) (2 * r + 1 - i - j) with h' | h'
  · left
    rw [h', Nat.cast_add]
  · right
    rw [h', Nat.sub_sub, Nat.cast_sub h, ZMod.natCast_self, zero_sub, Nat.cast_add]

/-- The class modulo `n` of the distance `|i - j|` is the difference of the classes of `i` and
`j` or its opposite. -/
theorem natCast_dist_eq_or (n i j : ℕ) :
    ((Nat.dist i j : ℕ) : ZMod n) = (i : ZMod n) - j ∨
      ((Nat.dist i j : ℕ) : ZMod n) = -((i : ZMod n) - j) := by
  rcases le_total i j with h | h
  · right
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, neg_sub]
  · left
    rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

end Metaplectic
