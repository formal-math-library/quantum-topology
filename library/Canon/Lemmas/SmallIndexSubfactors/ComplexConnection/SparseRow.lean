/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sparse rows of exact numbers

A row is a list of pairs of a column and an element of a type `C` of exact numbers, whose values
in a commutative ring are given by a map `val` that respects the sum and the product. Equal
columns may occur several times; `combine` adds them up, so that a linear identity between rows
becomes the vanishing of the elements of a short list, which evaluation decides.

## Main definitions

* `SmallIndexSubfactors.SparseRow.entry`: the value of a row at a column.
* `SmallIndexSubfactors.SparseRow.combine`, `allZero`: addition of equal columns and the test.

## Main results

* `SmallIndexSubfactors.SparseRow.sum_entry_mul`: a sum over the listed entries is the sum over
  the columns.
* `SmallIndexSubfactors.SparseRow.entry_eq_zero_of_allZero`: soundness of the test.
-/

namespace SmallIndexSubfactors

namespace SparseRow

variable {C : Type} {R : Type*} [CommRing R]

/-- A valuation of exact numbers in the complex numbers respects zero, sum and product. -/
structure IsValuation [Zero C] [Add C] [Mul C] (val : C → R) : Prop where
  /-- Zero has the value zero. -/
  map_zero : val 0 = 0
  /-- Sums go to sums. -/
  map_add : ∀ x y, val (x + y) = val x + val y
  /-- Products go to products. -/
  map_mul : ∀ x y, val (x * y) = val x * val y

/-- The value of a row at a column. -/
def entry (val : C → R) (l : List (ℕ × C)) (j : ℕ) : R :=
  (l.map fun p => if p.1 = j then val p.2 else 0).sum

/-- The value of a row with one more entry. -/
theorem entry_cons (val : C → R) (p : ℕ × C) (l : List (ℕ × C)) (j : ℕ) :
    entry val (p :: l) j = (if p.1 = j then val p.2 else 0) + entry val l j := by
  simp [entry]

/-- Values add under concatenation. -/
theorem entry_append (val : C → R) (l l' : List (ℕ × C)) (j : ℕ) :
    entry val (l ++ l') j = entry val l j + entry val l' j := by
  simp [entry]

/-- A row vanishes outside its columns. -/
theorem entry_eq_zero {val : C → R} {l : List (ℕ × C)} {j : ℕ} (h : ∀ p ∈ l, p.1 ≠ j) :
    entry val l j = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [entry_cons, if_neg h.1, zero_add, ih h.2]

/-- The value of a row made up from rows. -/
theorem entry_flatMap {A : Type} (val : C → R) (l : List A) (f : A → List (ℕ × C)) (j : ℕ) :
    entry val (l.flatMap f) j = (l.map fun a => entry val (f a) j).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, entry_append, ih, List.map_cons, List.sum_cons]

/-- `List.map`, by the recursor. -/
noncomputable def mapEval {A B : Type} (g : A → B) (l : List A) : List B :=
  List.rec (motive := fun _ => List B) [] (fun a _ r => g a :: r) l

/-- `List.filter`, by the recursor. -/
noncomputable def filterEval {A : Type} (g : A → Bool) (l : List A) : List A :=
  List.rec (motive := fun _ => List A) [] (fun a _ r => bif g a then a :: r else r) l

/-- `List.append`, by the recursor. -/
noncomputable def appendEval {A : Type} (l m : List A) : List A :=
  List.rec (motive := fun _ => List A) m (fun a _ r => a :: r) l

/-- `List.flatMap`, by the recursor. -/
noncomputable def bindEval {A B : Type} (g : A → List B) (l : List A) : List B :=
  List.rec (motive := fun _ => List B) [] (fun a _ r => appendEval (g a) r) l

/-- `List.all`, by the recursor. -/
noncomputable def allEval {A : Type} (g : A → Bool) (l : List A) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => bif g a then r else false) l

/-- `mapEval` is `List.map`. -/
@[simp] theorem mapEval_eq {A B : Type} (g : A → B) (l : List A) : mapEval g l = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change g a :: mapEval g l = _
    rw [ih, List.map_cons]

/-- `filterEval` is `List.filter`. -/
@[simp] theorem filterEval_eq {A : Type} (g : A → Bool) (l : List A) :
    filterEval g l = l.filter g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (bif g a then a :: filterEval g l else filterEval g l) = _
    rw [ih, List.filter_cons, Bool.cond_eq_ite]

/-- `appendEval` is `++`. -/
@[simp] theorem appendEval_eq {A : Type} (l m : List A) : appendEval l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a :: appendEval l m = _
    rw [ih, List.cons_append]

/-- `bindEval` is `List.flatMap`. -/
@[simp] theorem bindEval_eq {A B : Type} (g : A → List B) (l : List A) :
    bindEval g l = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change appendEval (g a) (bindEval g l) = _
    rw [ih, appendEval_eq, List.flatMap_cons]

/-- `allEval` is `List.all`. -/
@[simp] theorem allEval_eq {A : Type} (g : A → Bool) (l : List A) : allEval g l = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (bif g a then allEval g l else false) = _
    rw [ih, List.all_cons, Bool.cond_eq_ite]
    cases g a <;> rfl

variable [Zero C] [Add C] [Mul C] {val : C → R}

/-- Scaling the entries from the left scales the values. -/
theorem entry_map_mul (h : IsValuation val) (c : C) (l : List (ℕ × C)) (j : ℕ) :
    entry val (l.map fun p => (p.1, c * p.2)) j = val c * entry val l j := by
  induction l with
  | nil => simp [entry]
  | cons p l ih =>
    rw [List.map_cons, entry_cons, entry_cons, ih, h.map_mul]
    split_ifs <;> ring

/-- Scaling the entries by a function of the column scales the values. -/
theorem entry_map_mul_fun (h : IsValuation val) (w : ℕ → C) (l : List (ℕ × C)) (j : ℕ) :
    entry val (l.map fun p => (p.1, p.2 * w p.1)) j = entry val l j * val (w j) := by
  induction l with
  | nil => simp [entry]
  | cons p l ih =>
    rw [List.map_cons, entry_cons, entry_cons, ih, h.map_mul]
    split_ifs with hj
    · subst hj; ring
    · ring

omit [Zero C] [Add C] [Mul C] in
/-- **A sum over the entries of a row is a sum over the columns**, when every column that occurs
has an index. -/
theorem sum_entry_mul {E : Type*} [Fintype E] {key : E → ℕ} (hkey : Function.Injective key)
    {l : List (ℕ × C)} (hl : ∀ p ∈ l, ∃ e, key e = p.1) (g : ℕ → R) :
    (l.map fun p => val p.2 * g p.1).sum = ∑ e, entry val l (key e) * g (key e) := by
  induction l with
  | nil => simp [entry]
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨e₀, he₀⟩ := hl.1
    simp only [List.map_cons, List.sum_cons, entry_cons, add_mul, Finset.sum_add_distrib,
      ih hl.2]
    congr 1
    rw [Finset.sum_eq_single e₀ (fun e _ he => by
        rw [if_neg fun h => he (hkey (h.symm.trans he₀.symm)), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos he₀.symm, he₀]

/-- Add one entry to a list with distinct columns. Like the other operations that the kernel
evaluates, it is defined by the recursor, which evaluates several times faster than a structural
recursion. -/
noncomputable def addTo (j : ℕ) (x : C) (l : List (ℕ × C)) : List (ℕ × C) :=
  List.rec (motive := fun _ => List (ℕ × C)) [(j, x)]
    (fun p l r => bif Nat.beq p.1 j then (j, x + p.2) :: l else p :: r) l

/-- Add up the entries in equal columns. -/
noncomputable def combine (l : List (ℕ × C)) : List (ℕ × C) :=
  List.rec (motive := fun _ => List (ℕ × C)) [] (fun p _ r => addTo p.1 p.2 r) l

/-- The value after adding one entry. -/
theorem entry_addTo (h : IsValuation val) (j : ℕ) (x : C) (l : List (ℕ × C)) (q : ℕ) :
    entry val (addTo j x l) q = (if j = q then val x else 0) + entry val l q := by
  induction l with
  | nil => exact entry_cons ..
  | cons p l ih =>
    change entry val (bif Nat.beq p.1 j then (j, x + p.2) :: l else p :: addTo j x l) q = _
    by_cases hp : p.1 = j
    · rw [show Nat.beq p.1 j = true from Nat.beq_eq ▸ hp, cond_true, entry_cons, entry_cons, hp,
        h.map_add]
      split_ifs <;> ring
    · rw [Bool.eq_false_iff.2 fun hb => hp (Nat.eq_of_beq_eq_true hb), cond_false, entry_cons, ih,
        entry_cons]
      ring

/-- Adding up equal columns keeps the values. -/
theorem entry_combine (h : IsValuation val) (l : List (ℕ × C)) (q : ℕ) :
    entry val (combine l) q = entry val l q := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change entry val (addTo p.1 p.2 (combine l)) q = _
    rw [entry_addTo h, ih, entry_cons]

/-- All sums over equal columns pass the zero test `isZero`. -/
noncomputable def allZero (isZero : C → Bool) (l : List (ℕ × C)) : Bool :=
  allEval (fun p => isZero p.2) (combine l)

/-- **Soundness of the test.** -/
theorem entry_eq_zero_of_allZero (h : IsValuation val) {isZero : C → Bool}
    (hzero : ∀ x, isZero x = true → val x = 0) {l : List (ℕ × C)}
    (hl : allZero isZero l = true) (q : ℕ) : entry val l q = 0 := by
  rw [← entry_combine h]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [allZero, allEval_eq] at hl
  rw [hzero _ (List.all_eq_true.1 hl p hp), ite_self]

end SparseRow

end SmallIndexSubfactors
