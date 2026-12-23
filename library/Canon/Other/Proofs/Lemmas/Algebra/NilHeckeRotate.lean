import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeExtremal
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# The longest word with the strands numbered from the other end

Numbering the strands from the right and changing the sign of the crossings changes the longest
word by a sign only. So the two idempotents `staircase * longest word` that belong to two such
choices of generators absorb each other.

## Main statements

* `Canon.NilHeckeRelations.longestWord_rotate`: the longest word in `fun p => -t (n - 2 - p)`.
* `Canon.NilHeckeRelations.staircase_longestWord_absorb`: idempotents with proportional longest
  words.
-/

namespace Canon

variable {A : Type*} [Ring A]

lemma descendingWord_congr {f g : ℕ → A} :
    ∀ {j : ℕ}, (∀ p < j, f p = g p) → descendingWord f j = descendingWord g j
  | 0, _ => rfl
  | j + 1, h => by
    rw [descendingWord, descendingWord, h j (by omega),
      descendingWord_congr fun p hp => h p (by omega)]

/-- A descending word read from the other end is an ascending word. -/
lemma descendingWord_reflect : ∀ (j : ℕ) (t : ℕ → A),
    descendingWord (fun p => t (j - 1 - p)) j = ascendingWord t j
  | 0, _ => rfl
  | j + 1, t => by
    rw [descendingWord, ascendingWord_succ_eq, ← descendingWord_reflect j fun p => t (p + 1)]
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    exact congrArg _ (descendingWord_congr fun p hp => congrArg t (by omega))

lemma descendingWord_neg (f : ℕ → A) : ∀ j,
    descendingWord (fun p => -f p) j = (-1 : ℤ) ^ j • descendingWord f j
  | 0 => by simp [descendingWord]
  | j + 1 => by
    simp only [descendingWord, descendingWord_neg f j, pow_succ, mul_smul_comm, mul_neg_one,
      neg_smul, neg_mul, smul_neg]

lemma longestWord_neg (f : ℕ → A) : ∀ j,
    longestWord (fun p => -f p) j = (-1 : ℤ) ^ j.choose 2 • longestWord f j
  | 0 => by simp [longestWord]
  | j + 1 => by
    simp only [longestWord, longestWord_neg f j, descendingWord_neg f j, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_add, Nat.choose_succ_succ', Nat.choose_one_right]

namespace NilHeckeRelations

variable {n : ℕ} {t x : ℕ → A}

/-- The longest word with the strands numbered from the other end is the longest word. -/
lemma longestWord_reflect : ∀ {m : ℕ} {t x : ℕ → A}, NilHeckeRelations m t x →
    longestWord (fun p => t (m - 2 - p)) m = longestWord t m
  | 0, _, _, _ => rfl
  | m + 1, t, x, h => by
    rw [h.longestWord_eq_ascending m.lt_succ_self, longestWord]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← h.shift.longestWord_reflect]
      exact longestWord_congr fun p hp => congrArg t (by omega)
    · rw [← descendingWord_reflect m t]
      exact descendingWord_congr fun p hp => congrArg t (by omega)

/-- Numbering from the other end with the crossings negated changes the longest word by a sign. -/
lemma longestWord_rotate (h : NilHeckeRelations n t x) :
    longestWord (fun p => -t (n - 2 - p)) n = (-1 : ℤ) ^ n.choose 2 • longestWord t n := by
  rw [longestWord_neg, h.longestWord_reflect]

/-- Numbering from the other end with the crossings negated keeps the relations. -/
lemma rotate (h : NilHeckeRelations n t x) :
    NilHeckeRelations n (fun p => -t (n - 2 - p)) (fun p => x (n - 1 - p)) where
  sq i hi := by rw [neg_mul_neg]; exact h.sq _ (by omega)
  braid i hi := by
    have e := h.braid (n - 3 - i) (by omega)
    rw [show n - 3 - i + 1 = n - 2 - i by omega] at e
    simp only [mul_neg, neg_mul, neg_neg, neg_inj,
      show n - 2 - (i + 1) = n - 3 - i by omega]
    exact e.symm
  far i j hij hj := (h.far _ _ (by omega) (by omega)).symm.neg_left.neg_right
  dots i j hi hj := h.dots _ _ (by omega) (by omega)
  dot_far i j hi hj hne hne' :=
    (h.dot_far _ _ (by omega) (by omega) (by omega) (by omega)).neg_left
  dot_cross i hi := by
    have e := h.cross_dot (n - 2 - i) (by omega)
    rw [show n - 2 - i + 1 = n - 1 - i by omega] at e
    simp only [mul_neg, neg_mul, show n - 1 - (i + 1) = n - 2 - i by omega, sub_neg_eq_add]
    rwa [neg_add_eq_sub]
  cross_dot i hi := by
    have e := h.dot_cross (n - 2 - i) (by omega)
    rw [show n - 2 - i + 1 = n - 1 - i by omega] at e
    simp only [mul_neg, neg_mul, show n - 1 - (i + 1) = n - 2 - i by omega, sub_neg_eq_add]
    rwa [neg_add_eq_sub]

/-- Two idempotents `staircase * longest word` on the same strands with proportional longest
words absorb each other. -/
lemma staircase_longestWord_absorb {t' x' : ℕ → A} (h' : NilHeckeRelations n t' x') {c : ℤ}
    (hc : c * c = 1)
    (hw : longestWord t' n = c • longestWord t n) :
    staircase x n * longestWord t n * (staircase x' n * longestWord t' n) =
      staircase x n * longestWord t n := by
  have hw' : longestWord t n = c • longestWord t' n := by rw [hw, smul_smul, hc, one_smul]
  conv_lhs => rw [hw']
  conv_rhs => rw [hw']
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc (longestWord t' n), h'.longestWord_staircase_longestWord]

end NilHeckeRelations

end Canon
