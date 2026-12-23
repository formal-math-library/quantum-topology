/-
Resolving one double point at a time: the underlying sets and the signed sums.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Lattice

/-!
# Resolving one double point at a time

A singular link with double points in pairwise disjoint balls is resolved by putting a crossing
into each ball, and the signed sum of its resolutions runs over all choices of crossings.  This
file has the two facts behind the recursive description of that sum, for an arbitrary family of
sets and an arbitrary family of vectors: putting the pieces into the balls one ball after the
other gives the same set as putting them in all at once, and the signed sum over all choices is
the signed difference of the two sums in which one choice is fixed.

## Main results

* `Skein.sdiff_union_sdiff_iUnion_union_iUnion`: filling one ball first gives the same set.
* `Skein.sdiff_union_inter_eq`: filling a ball does not change the set in a disjoint ball.
* `Skein.sum_prod_ite_smul_insertNth`: the signed sum over all choices, split at one index.
* `Skein.sum_prod_ite_smul_eq_prod_smul`: another reference choice changes the sum by a sign.
* `Skein.sum_prod_ite_eq_zero`: the signs of the choices at one or more indices add up to zero.
* `Skein.sum_fin_one_bool`: a sum over the choices at one index has two terms.
-/

namespace Skein

open Set

section Sets

variable {M : Type*} {n : ℕ}

/-- Emptying the `j`-th set `B j` of a pairwise disjoint family and putting `T j ⊆ B j` into it,
and then doing the same for the other sets of the family, gives the same set as doing it for
all sets of the family at once. -/
theorem sdiff_union_sdiff_iUnion_union_iUnion (S : Set M) (B T : Fin (n + 1) → Set M)
    (hT : ∀ i, T i ⊆ B i) (hB : Pairwise fun i j => Disjoint (B i) (B j)) (j : Fin (n + 1)) :
    ((S \ B j ∪ T j) \ ⋃ i, B (j.succAbove i)) ∪ ⋃ i, T (j.succAbove i) =
      (S \ ⋃ i, B i) ∪ ⋃ i, T i := by
  ext x
  simp only [mem_union, mem_sdiff, mem_iUnion, not_exists]
  rw [Fin.exists_iff_succAbove (P := fun i => x ∈ T i) j,
    Fin.forall_iff_succAbove (P := fun i => x ∉ B i) j]
  constructor
  · rintro (⟨⟨hS, hj⟩ | hj, h⟩ | h)
    · exact Or.inl ⟨hS, hj, h⟩
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr h)
  · rintro (⟨hS, hj, h⟩ | hj | h)
    · exact Or.inl ⟨Or.inl ⟨hS, hj⟩, h⟩
    · exact Or.inl ⟨Or.inr hj, fun i hi =>
        disjoint_left.1 (hB (Fin.succAbove_ne j i).symm) (hT j hj) hi⟩
    · exact Or.inr h

/-- Emptying a set `B` and putting `T ⊆ B` into it does not change what lies in a set disjoint
from `B`. -/
theorem sdiff_union_inter_eq {S B T C : Set M} (hT : T ⊆ B) (hd : Disjoint B C) :
    (S \ B ∪ T) ∩ C = S ∩ C := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_sdiff]
  constructor
  · rintro ⟨⟨hS, -⟩ | hT', hC⟩
    · exact ⟨hS, hC⟩
    · exact absurd hC (disjoint_left.1 hd (hT hT'))
  · rintro ⟨hS, hC⟩
    exact ⟨Or.inl ⟨hS, fun hB => disjoint_left.1 hd hB hC⟩, hC⟩

/-- Emptying a set `B` and putting `T ⊆ B` into it gives `T` inside `B`. -/
theorem sdiff_union_inter_self {S B T : Set M} (hT : T ⊆ B) : (S \ B ∪ T) ∩ B = T := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_sdiff]
  constructor
  · rintro ⟨⟨-, hB⟩ | hT', hB'⟩
    · exact absurd hB' hB
    · exact hT'
  · exact fun h => ⟨Or.inr h, hT h⟩

end Sets

section Sums

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}

/-- The signed sum of a family of vectors indexed by the choices of a truth value at each of
`n + 1` indices, a choice counting with the sign `-1` for each index where it differs from the
reference choice `d`, is the signed difference of the two sums over the choices at the other
`n` indices in which the choice at the index `j` is fixed. -/
theorem sum_prod_ite_smul_insertNth (d : Fin (n + 1) → Bool) (f : (Fin (n + 1) → Bool) → V)
    (j : Fin (n + 1)) :
    ∑ ε : Fin (n + 1) → Bool, (∏ i, if ε i = d i then (1 : R) else -1) • f ε =
      (if d j then (1 : R) else -1) •
        (∑ ε : Fin n → Bool,
            (∏ i, if ε i = d (j.succAbove i) then (1 : R) else -1) • f (j.insertNth true ε) -
          ∑ ε : Fin n → Bool,
            (∏ i, if ε i = d (j.succAbove i) then (1 : R) else -1) • f (j.insertNth false ε)) := by
  have he : ∀ (b : Bool) (ε : Fin n → Bool),
      Fin.insertNthEquiv (fun _ => Bool) j (b, ε) = j.insertNth b ε := fun _ _ => rfl
  rw [← (Fin.insertNthEquiv (fun _ => Bool) j).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [he, Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, mul_smul, ← Finset.smul_sum]
  cases d j <;> simp [sub_eq_add_neg, add_comm]

/-- Changing the reference choice from `d` to `d'` multiplies the signed sum by the sign `-1`
for each index where the two differ. -/
theorem sum_prod_ite_smul_eq_prod_smul (d d' : Fin n → Bool) (f : (Fin n → Bool) → V) :
    ∑ ε : Fin n → Bool, (∏ i, if ε i = d' i then (1 : R) else -1) • f ε =
      (∏ i, if d' i = d i then (1 : R) else -1) •
        ∑ ε : Fin n → Bool, (∏ i, if ε i = d i then (1 : R) else -1) • f ε := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ε i <;> cases d i <;> cases d' i <;> simp

/-- A sum over the choices of a truth value at one index has two terms. -/
theorem sum_fin_one_bool (f : (Fin 1 → Bool) → V) :
    ∑ ε : Fin 1 → Bool, f ε = f (fun _ => true) + f fun _ => false := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

/-- The signs of the choices of a truth value at one or more indices add up to zero. -/
theorem sum_prod_ite_eq_zero (d : Fin (n + 1) → Bool) :
    ∑ ε : Fin (n + 1) → Bool, ∏ i, (if ε i = d i then (1 : R) else -1) = 0 := by
  have h := sum_prod_ite_smul_insertNth (R := R) (V := R) d (fun _ => 1) 0
  simpa using h

end Sums

end Skein
