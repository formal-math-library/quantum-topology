import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseRow
import Mathlib.Analysis.Complex.Order

/-!
# Codings of exact complex numbers

A coding equips a type of exact numbers with values in the complex numbers that respect the
operations, with a conjugation, and with sound tests of vanishing and of positivity. It is what
the kernel needs to check a connection that is given by tables.

## Main definitions

* `FarTopology.Subfactor.Coding`: the coding.
* `FarTopology.Subfactor.Coding.sumRange`: a sum over an initial segment with a filter.

## Main results

* `FarTopology.Subfactor.Coding.val_sumRange`
-/

open SmallIndexSubfactors
open scoped ComplexConjugate ComplexOrder

namespace FarTopology.Subfactor

/-- Exact numbers with complex values and sound tests. -/
structure Coding (C : Type) [Zero C] [One C] [Add C] [Neg C] [Mul C] where
  /-- The value. -/
  val : C → ℂ
  /-- The value respects zero, sums and products. -/
  isValuation : SparseRow.IsValuation val
  /-- The value of one. -/
  map_one : val 1 = 1
  /-- The value of a negative. -/
  map_neg : ∀ x, val (-x) = -val x
  /-- An element and its negative add up to zero. -/
  add_neg : ∀ x : C, x + -x = 0
  /-- The conjugation. -/
  cj : C → C
  /-- The conjugation is complex conjugation on the values. -/
  conj_val : ∀ x, conj (val x) = val (cj x)
  /-- A test of vanishing. -/
  isZero : C → Bool
  /-- The test of vanishing is sound. -/
  isZero_sound : ∀ x, isZero x = true → val x = 0
  /-- A test of positivity. -/
  isPos : C → Bool
  /-- The test of positivity is sound. -/
  isPos_sound : ∀ x, isPos x = true → 0 < val x

namespace Coding

variable {C : Type} [Zero C] [One C] [Add C] [Neg C] [Mul C] (P : Coding C)

/-- The sum of `f i` over the `i < n` with `p i`, by the recursor on the list. -/
noncomputable def sumRange (n : ℕ) (p : ℕ → Bool) (f : ℕ → C) : C :=
  List.rec (motive := fun _ => C) 0 (fun i _ r => f i + r)
    (SparseRow.filterEval p (List.range n))

/-- The sum over the empty list and over a longer one. -/
theorem val_rec_add (f : ℕ → C) (l : List ℕ) :
    P.val (List.rec (motive := fun _ => C) 0 (fun i _ r => f i + r) l) =
      (l.map fun i => P.val (f i)).sum := by
  induction l with
  | nil => exact P.isValuation.map_zero
  | cons i l ih =>
    change P.val (f i + _) = _
    rw [P.isValuation.map_add, ih, List.map_cons, List.sum_cons]

/-- The value of the sum. -/
theorem val_sumRange (n : ℕ) (p : ℕ → Bool) (f : ℕ → C) :
    P.val (sumRange n p f) = ∑ i : Fin n, if p i then P.val (f i) else 0 := by
  rw [sumRange, P.val_rec_add, SparseRow.filterEval_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.filter_append, List.map_append,
        List.sum_append,
      ih]
    congr 1
    by_cases h : p n <;> simp [h]

/-- A positive value is real and its real part is positive. -/
theorem re_pos {x : C} (h : P.isPos x = true) : 0 < (P.val x).re :=
  (Complex.pos_iff.1 (P.isPos_sound x h)).1

/-- A positive value is its real part. -/
theorem ofReal_re {x : C} (h : P.isPos x = true) : ((P.val x).re : ℂ) = P.val x :=
  Complex.ext rfl (Complex.pos_iff.1 (P.isPos_sound x h)).2

/-- An identity that passes the test. -/
theorem val_eq_of_isZero {x y : C} (h : P.isZero (x + -y) = true) : P.val x = P.val y := by
  have h' := P.isZero_sound _ h
  rwa [P.isValuation.map_add, P.map_neg, add_neg_eq_zero] at h'

end Coding

end FarTopology.Subfactor
