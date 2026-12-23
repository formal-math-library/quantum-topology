import Canon.Other.Proofs.Lemmas.Algebra.NilHecke
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Group.Commute.Hom

/-!
# NilHecke relations in the opposite ring

The relations of a nilHecke algebra are invariant under reversing products, and so are, modulo
them, the longest word and the staircase monomial.

## Main statements

* `Canon.NilHeckeRelations.unop`, `Canon.NilHeckeRelations.unop_longestWord`,
  `Canon.NilHeckeRelations.unop_staircase`.
-/

namespace Canon

open MulOpposite

variable {A B : Type*} [Ring A] [Ring B]

namespace NilHeckeRelations

variable {n : ℕ}

/-- The relations read only the crossings and dots of the strands concerned. -/
lemma congr {t x t' x' : ℕ → A} (h : NilHeckeRelations n t x)
    (ht : ∀ p, p + 1 < n → t p = t' p) (hx : ∀ p < n, x p = x' p) :
    NilHeckeRelations n t' x' where
  sq i hi := by rw [← ht i hi]; exact h.sq i hi
  braid i hi := by rw [← ht i (by omega), ← ht (i + 1) (by omega)]; exact h.braid i hi
  far i j hij hj := by rw [← ht i (by omega), ← ht j hj]; exact h.far i j hij hj
  dots i j hi hj := by rw [← hx i hi, ← hx j hj]; exact h.dots i j hi hj
  dot_far i j hi hj hne hne' := by
    rw [← ht i hi, ← hx j hj]; exact h.dot_far i j hi hj hne hne'
  dot_cross i hi := by
    rw [← ht i hi, ← hx i (by omega), ← hx (i + 1) hi]; exact h.dot_cross i hi
  cross_dot i hi := by
    rw [← ht i hi, ← hx i (by omega), ← hx (i + 1) hi]; exact h.cross_dot i hi

/-- A ring homomorphism carries the relations along. -/
lemma map {t x : ℕ → A} (h : NilHeckeRelations n t x) (f : A →+* B) :
    NilHeckeRelations n (fun p => f (t p)) (fun p => f (x p)) where
  sq i hi := by rw [← map_mul, h.sq i hi, map_zero]
  braid i hi := by simp only [← map_mul, h.braid i hi]
  far i j hij hj := Commute.map (h.far i j hij hj) f
  dots i j hi hj := Commute.map (h.dots i j hi hj) f
  dot_far i j hi hj hne hne' := Commute.map (h.dot_far i j hi hj hne hne') f
  dot_cross i hi := by simp only [← map_mul, ← map_sub, h.dot_cross i hi, map_one]
  cross_dot i hi := by simp only [← map_mul, ← map_sub, h.cross_dot i hi, map_one]

variable {t x : ℕ → Aᵐᵒᵖ} (h : NilHeckeRelations n t x)
include h

/-- The relations in the opposite ring give those in the ring. -/
lemma unop : NilHeckeRelations n (fun p => (t p).unop) (fun p => (x p).unop) where
  sq i hi := op_injective (h.sq i hi)
  braid i hi := op_injective (by simpa [mul_assoc] using h.braid i hi)
  far i j hij hj := op_injective (h.far i j hij hj).symm.eq
  dots i j hi hj := op_injective (h.dots i j hi hj).symm.eq
  dot_far i j hi hj hne hne' := op_injective (h.dot_far i j hi hj hne hne').symm.eq
  dot_cross i hi := op_injective (h.cross_dot i hi)
  cross_dot i hi := op_injective (h.dot_cross i hi)

omit h in
lemma unop_descendingWord (j : ℕ) :
    (descendingWord t j).unop = ascendingWord (fun p => (t p).unop) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [descendingWord, ascendingWord, unop_mul, ih]

/-- The longest word read backwards is the longest word. -/
lemma unop_longestWord : ∀ {j : ℕ}, j ≤ n →
    (longestWord t j).unop = longestWord (fun p => (t p).unop) j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [h.unop.longestWord_eq (by omega), longestWord, unop_mul, unop_descendingWord,
      unop_longestWord (j := j) (by omega)]

/-- The staircase monomial read backwards is the staircase monomial. -/
lemma unop_staircase : ∀ {j : ℕ}, j ≤ n →
    (staircase x j).unop = staircase (fun p => (x p).unop) j
  | 0, _ => rfl
  | j + 1, hj => by
    have hc : ∀ q < n, ∀ l ≤ n,
        Commute ((x q).unop) (initialProduct (fun p => (x p).unop) l) := by
      intro q hq l hl
      induction l with
      | zero => exact Commute.one_right _
      | succ l ih => exact (ih (by omega)).mul_right (h.unop.dots q l hq (by omega))
    have hi : ∀ l ≤ n, (initialProduct x l).unop = initialProduct (fun p => (x p).unop) l := by
      intro l hl
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [initialProduct, initialProduct, unop_mul, ih (by omega), (hc l (by omega) l
          (by omega)).eq]
    have hs : ∀ l ≤ j, Commute (staircase (fun p => (x p).unop) l)
        (initialProduct (fun p => (x p).unop) j) := by
      intro l hl
      induction l with
      | zero => exact Commute.one_left _
      | succ l ih =>
        have hl' : ∀ q ≤ l, Commute (initialProduct (fun p => (x p).unop) q)
            (initialProduct (fun p => (x p).unop) j) := by
          intro q hq
          induction q with
          | zero => exact Commute.one_left _
          | succ q ih' => exact (ih' (by omega)).mul_left (hc q (by omega) j (by omega))
        exact (hl' l le_rfl).mul_left (ih (by omega))
    rw [staircase, staircase, unop_mul, hi j (by omega), unop_staircase (j := j) (by omega),
      (hs j le_rfl).eq]

end NilHeckeRelations

end Canon
