/-
Primitive recursive arithmetic of integers.
-/
import Canon.Lemmas.Computability.WordPrimrec
import Mathlib.Tactic.Ring

/-!
# Primitive recursive arithmetic of integers

The inclusion of the natural numbers, the product, the order and the sum of a list of integers
are primitive recursive.

## Main results

* `StandardForms.JonesTail.primrec_int_natCast`, `StandardForms.JonesTail.primrec_int_mul`.
* `StandardForms.JonesTail.primrecRel_int_le`, `StandardForms.JonesTail.primrec_int_list_sum`.
-/

open Primrec

namespace StandardForms.JonesTail

/-- The inclusion of the natural numbers in the integers is primitive recursive. -/
theorem primrec_int_natCast : Primrec fun n : ℕ => (n : ℤ) :=
  (int_natCast_sub.comp Primrec.id (const 0)).of_eq fun n => by simp

/-- The product of integers is primitive recursive. -/
theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have p : Primrec fun q : ℤ × ℤ => q.1.toNat := int_toNat.comp fst
  have p' : Primrec fun q : ℤ × ℤ => (-q.1).toNat := int_toNat.comp (int_neg.comp fst)
  have r : Primrec fun q : ℤ × ℤ => q.2.toNat := int_toNat.comp snd
  have r' : Primrec fun q : ℤ × ℤ => (-q.2).toNat := int_toNat.comp (int_neg.comp snd)
  refine (int_natCast_sub.comp (nat_add.comp (nat_mul.comp p r) (nat_mul.comp p' r'))
    (nat_add.comp (nat_mul.comp p r') (nat_mul.comp p' r))).of_eq fun q => ?_
  obtain ⟨x, y⟩ := q
  show ((x.toNat * y.toNat + (-x).toNat * (-y).toNat : ℕ) : ℤ) -
    ((x.toNat * (-y).toNat + (-x).toNat * y.toNat : ℕ) : ℤ) = x * y
  push_cast
  rw [show (x.toNat : ℤ) * y.toNat + ((-x).toNat : ℤ) * (-y).toNat -
      ((x.toNat : ℤ) * (-y).toNat + ((-x).toNat : ℤ) * y.toNat) =
    ((x.toNat : ℤ) - (-x).toNat) * ((y.toNat : ℤ) - (-y).toNat) by ring,
    Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

/-- The order of the integers is primitive recursive. -/
theorem primrecRel_int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  PrimrecPred.of_eq (Primrec.eq.comp (int_toNat.comp (int_sub.comp fst snd)) (const 0))
    fun q => by simp [Int.toNat_eq_zero]

/-- The strict order of the integers is primitive recursive. -/
theorem primrecRel_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) :=
  PrimrecPred.of_eq (primrecRel_int_le.comp snd fst).not fun q => by simp

/-- The sum of a list of integers is primitive recursive. -/
theorem primrec_int_list_sum : Primrec (List.sum : List ℤ → ℤ) :=
  (list_foldr Primrec.id (const (0 : ℤ)) (int_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun l => (List.sum_eq_foldr (l := l)).symm

end StandardForms.JonesTail
