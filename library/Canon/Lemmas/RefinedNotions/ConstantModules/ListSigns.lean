import Canon.AlgebraicTopology.Quasicategory.Operad.OrderedTensor
import Canon.DerivedGeometry.DG.KoszulSign

/-!
# Signs of lists

When the factors of a tensor product over a list of positions are put into their order, pairs of
factors of odd degree that change places give signs.

## Main definitions and results

* `DerivedGeometry.Koszul.inversions d l`: the exponent of the sign.
* `DerivedGeometry.Koszul.inversions_flatMap_fibreList`: when the fibres of a map of finite pointed
  sets follow each other, it is the exponent of the sign of regrouping along this map.
-/

open CategoryTheory

namespace DerivedGeometry.Koszul

variable {p q : ℕ} (d : Fin p → ℤ) {a b : Fin p} {l l' : List (Fin p)}

/-- The exponent of the sign of putting the positions of a list into their order: the sum of the
products of the degrees of the pairs in the wrong order. -/
def inversions : List (Fin p) → ℤ
  | [] => 0
  | a :: l => d a * (l.map fun b => if b < a then d b else 0).sum + inversions l

/-- There are no signs in a list in the right order. -/
theorem inversions_eq_zero (h : l.Pairwise (· < ·)) : inversions d l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [inversions, ih h.2, add_zero, List.map_congr_left (g := fun _ => (0 : ℤ)) fun b hb =>
      if_neg (h.1 b hb).not_gt]
    simp

/-- Two neighbours that change places. -/
theorem inversions_swap (hab : a ≠ b) (l : List (Fin p)) :
    ((inversions d (a :: b :: l) + inversions d (b :: a :: l) : ℤ) : ZMod 2) =
      ((d a * d b : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [inversions, List.map_cons, List.sum_cons]
  generalize (l.map fun c => if c < a then d c else 0).sum = s
  generalize (l.map fun c => if c < b then d c else 0).sum = t
  rcases lt_or_gt_of_ne hab with h | h <;> rw [if_pos h, if_neg h.not_gt] <;> push_cast <;>
    linear_combination ((d a : ZMod 2) * s + (d b : ZMod 2) * t + (inversions d l : ZMod 2)) * h2

/-- One more position in front of two lists with the same members. -/
theorem inversions_cons_add (h : l.Perm l') (a : Fin p) :
    ((inversions d (a :: l) + inversions d (a :: l') : ℤ) : ZMod 2) =
      ((inversions d l + inversions d l' : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [inversions, inversions, (h.map _).sum_eq]
  generalize (l'.map fun c => if c < a then d c else 0).sum = s
  push_cast
  linear_combination ((d a : ZMod 2) * s) * h2

/-- If two members of a list are in the wrong order if and only if they cross, then the sign of the
list is the sign of regrouping. -/
theorem inversions_eq_crossing (α : Fin p → Option (Fin q)) (hl : l.Nodup)
    (h : l.Pairwise fun a b => ¬ Crosses α a b ∧ (Crosses α b a ↔ b < a)) :
    inversions d l = crossing α l.toFinset d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.pairwise_cons] at h
    have haa : ¬ Crosses α a a := fun h => lt_irrefl a h.1
    have ha : a ∉ l.toFinset := by simpa using hl.1
    rw [inversions, ih hl.2 h.2, List.toFinset_cons]
    simp only [crossing, Finset.sum_insert ha, if_neg haa, Finset.sum_add_distrib, zero_add]
    rw [Finset.sum_eq_zero fun b hb => if_neg (h.1 b (List.mem_toFinset.1 hb)).1, zero_add,
      ← List.sum_toFinset _ hl.2, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun b hb => ?_)
    rw [mul_ite, mul_zero, mul_comm]
    exact if_congr (h.1 b (List.mem_toFinset.1 hb)).2.symm rfl rfl

/-- When the fibres of a map of finite pointed sets follow each other, the sign is the one of
regrouping along this map. -/
theorem inversions_flatMap_fibreList {n m r : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of r) (k : Fin r) (d : Fin n → ℤ) :
    inversions d ((FinPointed.fibreList g k).flatMap (FinPointed.fibreList f)) =
      crossing (fun i => f.hom.toFun (some i)) (fibre (fun i => (f ≫ g).hom.toFun (some i)) k)
        d := by
  have hperm := ComplementaryLemmas.fibreList_comp_perm f g k
  rw [inversions_eq_crossing d (fun i => f.hom.toFun (some i))
    (hperm.nodup_iff.1 (ComplementaryLemmas.nodup_fibreList _ _))]
  · congr 1
    ext i
    rw [List.mem_toFinset, ← hperm.mem_iff, ComplementaryLemmas.mem_fibreList, mem_fibre]
  · rw [List.pairwise_flatMap]
    have hlt (j : Fin m) : (FinPointed.fibreList f j).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hlt' : (FinPointed.fibreList g k).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange m).filter _
    constructor
    · intro j _
      refine (hlt j).imp_of_mem fun {a b} ha hb hab => ?_
      have ha := ComplementaryLemmas.mem_fibreList.1 ha
      have hb := ComplementaryLemmas.mem_fibreList.1 hb
      rw [crosses_iff (α := fun i => f.hom.toFun (some i)) ha hb,
        crosses_iff (α := fun i => f.hom.toFun (some i)) hb ha]
      exact ⟨fun h => lt_irrefl _ h.2, fun h => h.1, fun h => absurd hab h.not_gt⟩
    · refine hlt'.imp fun {j j'} hj a ha b hb => ?_
      have ha := ComplementaryLemmas.mem_fibreList.1 ha
      have hb := ComplementaryLemmas.mem_fibreList.1 hb
      rw [crosses_iff (α := fun i => f.hom.toFun (some i)) ha hb,
        crosses_iff (α := fun i => f.hom.toFun (some i)) hb ha]
      exact ⟨fun h => hj.not_gt h.2, fun h => h.1, fun h => ⟨h, hj⟩⟩

end DerivedGeometry.Koszul
