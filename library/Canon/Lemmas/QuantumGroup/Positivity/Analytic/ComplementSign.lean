/-
Functions on the subsets of half size that the raising operator kills.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The complement sign of primitive functions on sets of half size

Let `R` have `2 p` elements and let `f` be a function on its subsets with `p` elements whose
sum over the subsets of each set with `p + 1` elements vanishes (the middle of the Boolean
lattice, killed by the raising operator).  Then `f (R \ S) = (-1)^p f S`: the sums `g j` of `f`
over the sets that meet `S` in `j` elements satisfy `(p - j) g j + (j + 1) g (j + 1) = 0`.
It is the sign of the Hodge star on the primitive forms of middle degree.

* `HodgeRiemann.apply_sdiff_eq_neg_one_pow_mul`: the complement sign.
-/

open Finset

namespace HodgeRiemann

variable {α : Type*} [DecidableEq α]

/-- Removing one element from the sets with `j + 1` elements meets each set with `j` elements
once for each element outside it. -/
theorem sum_powersetCard_succ_sum_erase (S : Finset α) (j : ℕ) (F : Finset α → ℝ) :
    ∑ A ∈ S.powersetCard (j + 1), ∑ a ∈ A, F (A.erase a) =
      ((S.card - j : ℕ) : ℝ) * ∑ A ∈ S.powersetCard j, F A := by
  calc ∑ A ∈ S.powersetCard (j + 1), ∑ a ∈ A, F (A.erase a)
      = ∑ A ∈ S.powersetCard j, ∑ _a ∈ S \ A, F A := by
        rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun x => ⟨insert x.2 x.1, x.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨A, a⟩ h
          simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
          exact ⟨⟨(erase_subset a A).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; simp⟩,
            h.1.1 h.2, notMem_erase a A⟩
        · rintro ⟨A, a⟩ h
          simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
          exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
            mem_insert_self a A⟩
        · rintro ⟨A, a⟩ h
          simp only [mem_sigma] at h
          simp [insert_erase h.2]
        · rintro ⟨A, a⟩ h
          simp only [mem_sigma, mem_sdiff] at h
          simp [erase_insert h.2.2]
        · rintro ⟨A, a⟩ _
          rfl
    _ = ∑ A ∈ S.powersetCard j, ((S.card - j : ℕ) : ℝ) * F A := by
        refine sum_congr rfl fun A hA => ?_
        rw [mem_powersetCard] at hA
        rw [sum_const, card_sdiff_of_subset hA.1, hA.2, nsmul_eq_mul]
    _ = _ := (mul_sum _ _ _).symm

/-- The sum of `f` over the unions of a set with `j` elements of `S` and one with `k` of `T`. -/
def meetSum (f : Finset α → ℝ) (S T : Finset α) (j k : ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard j, ∑ B ∈ T.powersetCard k, f (A ∪ B)

/-- The recursion of the meeting sums of a function that the raising operator kills. -/
theorem meetSum_succ {p j : ℕ} (hj : j < p) {f : Finset α → ℝ} {S T : Finset α}
    (hd : Disjoint S T) (hS : S.card = p) (hT : T.card = p)
    (hf : ∀ U ⊆ S ∪ T, U.card = p + 1 → ∑ a ∈ U, f (U.erase a) = 0) :
    ((p - j : ℕ) : ℝ) * meetSum f S T j (p - j) +
      ((j + 1 : ℕ) : ℝ) * meetSum f S T (j + 1) (p - (j + 1)) = 0 := by
  have h0 : ∑ A ∈ S.powersetCard (j + 1), ∑ B ∈ T.powersetCard (p - j),
      (∑ a ∈ A, f (A.erase a ∪ B) + ∑ b ∈ B, f (A ∪ B.erase b)) = 0 := by
    refine sum_eq_zero fun A hA => sum_eq_zero fun B hB => ?_
    rw [mem_powersetCard] at hA hB
    have hAB : Disjoint A B := hd.mono hA.1 hB.1
    have hc : (A ∪ B).card = p + 1 := by
      rw [card_union_of_disjoint hAB, hA.2, hB.2]; omega
    have h := hf _ (union_subset_union hA.1 hB.1) hc
    rw [sum_union hAB] at h
    refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_)
      (sum_congr rfl fun b hb => ?_)) h
    · rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hAB ha)]
    · rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp hAB hb)]
  have h1 : ∑ A ∈ S.powersetCard (j + 1), ∑ B ∈ T.powersetCard (p - j),
      ∑ a ∈ A, f (A.erase a ∪ B) = ((p - j : ℕ) : ℝ) * meetSum f S T j (p - j) := by
    rw [sum_comm, meetSum, sum_comm (s := S.powersetCard j), mul_sum]
    exact sum_congr rfl fun B _ => by
      rw [sum_powersetCard_succ_sum_erase S j fun A => f (A ∪ B), hS]
  have h2 : ∑ A ∈ S.powersetCard (j + 1), ∑ B ∈ T.powersetCard (p - j),
      ∑ b ∈ B, f (A ∪ B.erase b) =
      ((j + 1 : ℕ) : ℝ) * meetSum f S T (j + 1) (p - (j + 1)) := by
    rw [show p - j = p - (j + 1) + 1 by omega, meetSum, mul_sum]
    exact sum_congr rfl fun A _ => by
      rw [sum_powersetCard_succ_sum_erase T _ fun B => f (A ∪ B), hT,
        show p - (p - (j + 1)) = j + 1 by omega]
  rw [← h1, ← h2, ← sum_add_distrib]
  simpa only [sum_add_distrib] using h0

/-- The meeting sums are determined by the first one. -/
theorem meetSum_eq {p j : ℕ} (hj : j ≤ p) {f : Finset α → ℝ} {S T : Finset α}
    (hd : Disjoint S T) (hS : S.card = p) (hT : T.card = p)
    (hf : ∀ U ⊆ S ∪ T, U.card = p + 1 → ∑ a ∈ U, f (U.erase a) = 0) :
    meetSum f S T j (p - j) = (-1) ^ j * (p.choose j : ℝ) * meetSum f S T 0 p := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := meetSum_succ (p := p) (j := j) (by omega) hd hS hT hf
    rw [ih (by omega)] at h
    have hc : (p.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (p.choose j : ℝ) * ((p - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p j
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) :
      ((j + 1 : ℕ) : ℝ) ≠ 0) ?_
    linear_combination h + (-1 : ℝ) ^ j * meetSum f S T 0 p * hc

/-- The complement sign of a function on the middle sets that the raising operator kills. -/
theorem apply_sdiff_eq_neg_one_pow_mul {p : ℕ} {R S : Finset α} (hR : R.card = 2 * p)
    (hSR : S ⊆ R) (hS : S.card = p) {f : Finset α → ℝ}
    (hf : ∀ U ⊆ R, U.card = p + 1 → ∑ a ∈ U, f (U.erase a) = 0) :
    f (R \ S) = (-1) ^ p * f S := by
  have hT : (R \ S).card = p := by rw [card_sdiff_of_subset hSR, hR, hS]; omega
  have h := meetSum_eq (le_refl p) disjoint_sdiff hS hT
    (fun U hU => hf U (hU.trans (union_sdiff_of_subset hSR).subset))
  have h0 : meetSum f S (R \ S) 0 p = f (R \ S) := by
    simp [meetSum, ← hT, powersetCard_self]
  have hp : meetSum f S (R \ S) p (p - p) = f S := by
    simp [meetSum, ← hS, powersetCard_self]
  rw [h0, hp, Nat.choose_self] at h
  rw [h, ← mul_assoc, Nat.cast_one, mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end HodgeRiemann
