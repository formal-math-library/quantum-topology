import Canon.Other.Proofs.Lemmas.Algebra.NilHecke
import Mathlib.Algebra.Ring.Opposite

/-!
# Reversing the nilHecke relations

The nilHecke relations are symmetric under reversing products. The longest word and the staircase
read the same backwards, so an antihomomorphism takes the idempotent `longest word * staircase` to
the product `staircase * longest word` of the images.

## Main statements

* `Canon.longestWord_op`, `Canon.staircase_op_of_commute`: both read the same backwards.
* `Canon.NilHeckeRelations.unop_map`: the images under an antihomomorphism satisfy the relations.
* `Canon.NilHeckeRelations.unop_map_longestWord_mul_staircase`: the image of the idempotent.
-/

namespace Canon

open MulOpposite

variable {A B : Type*} [Ring A] [Ring B] {n : ℕ} {t x : ℕ → A}

/-- A descending word read backwards is the ascending word. -/
lemma descendingWord_op (t : ℕ → A) (j : ℕ) :
    descendingWord (fun a => op (t a)) j = op (ascendingWord t j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [descendingWord, ascendingWord, ih, op_mul]

/-- The longest word is its own reverse. -/
lemma longestWord_op (h : NilHeckeRelations n t x) :
    ∀ j, j ≤ n → longestWord (fun a => op (t a)) j = op (longestWord t j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [longestWord, descendingWord_op, longestWord_op h j (by omega), ← op_mul,
      ← h.longestWord_eq hj]

/-- What commutes with the first elements commutes with their product. -/
lemma commute_initialProduct_of_commute {y : A} :
    ∀ j, (∀ l, l < j → Commute y (x l)) → Commute y (initialProduct x j)
  | 0, _ => Commute.one_right y
  | j + 1, h =>
    (commute_initialProduct_of_commute j fun l hl => h l (by omega)).mul_right (h j (by omega))

/-- What commutes with the first elements commutes with their staircase. -/
lemma commute_staircase_of_commute {y : A} :
    ∀ j, (∀ l, l < j → Commute y (x l)) → Commute y (staircase x j)
  | 0, _ => Commute.one_right y
  | j + 1, h => (commute_initialProduct_of_commute j fun l hl => h l (by omega)).mul_right
      (commute_staircase_of_commute j fun l hl => h l (by omega))

/-- The product of the first of some commuting elements reads the same backwards. -/
lemma initialProduct_op_of_commute (hc : ∀ i l, i < n → l < n → Commute (x i) (x l)) :
    ∀ j, j ≤ n → initialProduct (fun a => op (x a)) j = op (initialProduct x j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [initialProduct, initialProduct, initialProduct_op_of_commute hc j (by omega), ← op_mul]
    exact congrArg op
      (commute_initialProduct_of_commute j fun l hl => hc j l (by omega) (by omega)).eq

/-- The staircase of commuting elements reads the same backwards. -/
lemma staircase_op_of_commute (hc : ∀ i l, i < n → l < n → Commute (x i) (x l)) :
    ∀ j, j ≤ n → staircase (fun a => op (x a)) j = op (staircase x j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [staircase, staircase, staircase_op_of_commute hc j (by omega),
      initialProduct_op_of_commute hc j (by omega), ← op_mul]
    refine congrArg op (Commute.symm ?_).eq
    exact commute_staircase_of_commute j fun l hl =>
      (commute_initialProduct_of_commute j fun i hi => hc l i (by omega) (by omega)).symm

namespace NilHeckeRelations

/-- The images under an antihomomorphism satisfy the relations. -/
lemma unop_map (h : NilHeckeRelations n t x) (φ : A →+* Bᵐᵒᵖ) :
    NilHeckeRelations n (fun a => unop (φ (t a))) (fun a => unop (φ (x a))) where
  sq i hi := by rw [← unop_mul, ← map_mul, h.sq i hi, map_zero, unop_zero]
  braid i hi := by
    rw [← unop_mul, ← unop_mul, ← unop_mul, ← unop_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← mul_assoc, ← mul_assoc, h.braid i hi]
  far i j hij hj := by
    rw [Commute, SemiconjBy, ← unop_mul, ← unop_mul, ← map_mul, ← map_mul, (h.far i j hij hj).eq]
  dots i j hi hj := by
    rw [Commute, SemiconjBy, ← unop_mul, ← unop_mul, ← map_mul, ← map_mul, (h.dots i j hi hj).eq]
  dot_far i j hi hj hne hne' := by
    rw [Commute, SemiconjBy, ← unop_mul, ← unop_mul, ← map_mul, ← map_mul,
      (h.dot_far i j hi hj hne hne').eq]
  dot_cross i hi := by
    rw [← unop_mul, ← unop_mul, ← unop_sub, ← map_mul, ← map_mul, ← map_sub, h.cross_dot i hi,
      map_one, unop_one]
  cross_dot i hi := by
    rw [← unop_mul, ← unop_mul, ← unop_sub, ← map_mul, ← map_mul, ← map_sub, h.dot_cross i hi,
      map_one, unop_one]

/-- An antihomomorphism takes the idempotent to the product of the images the other way round. -/
lemma unop_map_longestWord_mul_staircase (h : NilHeckeRelations n t x) (φ : A →+* Bᵐᵒᵖ) :
    unop (φ (longestWord t n * staircase x n)) =
      staircase (fun a => unop (φ (x a))) n * longestWord (fun a => unop (φ (t a))) n := by
  have h' := h.unop_map φ
  have e₁ := staircase_op_of_commute h'.dots n le_rfl
  have e₂ := longestWord_op h' n le_rfl
  simp only [op_unop] at e₁ e₂
  rw [map_mul, unop_mul, map_staircase, map_longestWord, e₁, e₂, unop_op, unop_op]

end NilHeckeRelations

end Canon
