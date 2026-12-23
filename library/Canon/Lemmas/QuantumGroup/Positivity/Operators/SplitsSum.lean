import Canon.Lemmas.QuantumGroup.Positivity.Basis.Data
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# The terms of the comultiplication as bit vectors

The terms of the comultiplication of a word are indexed by the choices of a part for each of its
letters; the power of `q` counts the pairs of a high letter before a low one.

* `QuantumGroup.PositivityRoute.selectLetters`: the letters of a part.
* `QuantumGroup.PositivityRoute.splitDegree`: the power of `q`.
* `QuantumGroup.PositivityRoute.sum_map_splits`: the comultiplication as a sum over bit vectors.
-/

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type*} (C : CartanDatum I)

/-- The letters of `f` at the places where `b` has the value `x`, in their order. -/
def selectLetters {m : ℕ} (f : Fin m → I) (b : Fin m → Bool) (x : Bool) : List I :=
  ((List.finRange m).filter fun a => b a == x).map f

/-- The power of `q` of a choice of parts: minus the pairings of the high letters with the low
letters after them. -/
def splitDegree {m : ℕ} (f : Fin m → I) (b : Fin m → Bool) : ℤ :=
  -∑ a, ∑ a', if a < a' ∧ b a = true ∧ b a' = false then C.pairing (f a) (f a') else 0

/-- The selection of the letters after the first. -/
theorem selectLetters_cons {m : ℕ} (i : I) (f : Fin m → I) (x : Bool) (b : Fin m → Bool)
    (y : Bool) :
    selectLetters (Fin.cons i f : Fin (m + 1) → I) (Fin.cons x b : Fin (m + 1) → Bool) y =
      if x = y then i :: selectLetters f b y else selectLetters f b y := by
  have h : ((List.finRange m).map Fin.succ).filter
      (fun a => (Fin.cons x b : Fin (m + 1) → Bool) a == y) =
        ((List.finRange m).filter fun a => b a == y).map Fin.succ := by
    rw [List.filter_map]
    rfl
  rw [selectLetters, List.finRange_succ, List.filter_cons, h]
  cases x <;> cases y <;> simp [selectLetters, Function.comp_def]

/-- The pairings of a letter with the letters of a part. -/
theorem sum_map_selectLetters {m : ℕ} (g : I → ℤ) (f : Fin m → I) (b : Fin m → Bool) (x : Bool) :
    ((selectLetters f b x).map g).sum = ∑ a, if b a = x then g (f a) else 0 := by
  induction m with
  | zero => simp [selectLetters]
  | succ m ih =>
    obtain ⟨i, f, rfl⟩ : ∃ i f', f = (Fin.cons i f' : Fin (m + 1) → I) :=
      ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
    obtain ⟨y, b, rfl⟩ : ∃ y b', b = (Fin.cons y b' : Fin (m + 1) → Bool) :=
      ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    rw [selectLetters_cons, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← ih]
    split_ifs <;> simp

/-- The power of `q` after a first letter. -/
theorem splitDegree_cons {m : ℕ} (i : I) (f : Fin m → I) (x : Bool) (b : Fin m → Bool) :
    splitDegree C (Fin.cons i f : Fin (m + 1) → I) (Fin.cons x b : Fin (m + 1) → Bool) =
      splitDegree C f b -
        if x then ((selectLetters f b false).map (C.pairing i)).sum else 0 := by
  rw [sum_map_selectLetters, splitDegree, splitDegree, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (f := fun a' => if _ then C.pairing _ _ else 0), Fin.cons_zero,
    Fin.cons_succ, lt_irrefl, Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.not_lt_zero, false_and,
    true_and, if_false, zero_add]
  cases x <;> simp [sub_eq_add_neg, add_comm]

/-- The terms of the comultiplication of a word as the choices of a part for each letter. -/
theorem sum_map_splits {M : Type*} [AddCommMonoid M] (G : (List I × List I) × ℤ → M)
    {m : ℕ} (f : Fin m → I) :
    ((splits C (List.ofFn f)).map G).sum =
      ∑ b : Fin m → Bool,
        G ((selectLetters f b false, selectLetters f b true), splitDegree C f b) := by
  induction m generalizing G with
  | zero => simp [splits_nil, selectLetters, splitDegree]
  | succ m ih =>
    obtain ⟨i, f, rfl⟩ : ∃ i f', f = (Fin.cons i f' : Fin (m + 1) → I) :=
      ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
    rw [List.ofFn_cons, splits_cons, List.map_append, List.sum_append, List.map_map, List.map_map,
      ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_ <;>
      simp [Fin.consEquiv, selectLetters_cons, splitDegree_cons]

end PositivityRoute

end QuantumGroup
