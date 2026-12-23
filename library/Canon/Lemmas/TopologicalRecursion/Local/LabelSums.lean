/-
Sums over the multiset of labels.
-/
import Canon.Lemmas.TopologicalRecursion.Local.LoopSolution
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Multiset.Antidiagonal

/-!
# Sums over labels

A sum over the ways to split the multiset of labels is a sum over sets of labels, and a sum over
its elements is a sum over the labels.

## Main results

* `TopologicalRecursion.Local.sum_map_antidiagonal_labels`,
  `TopologicalRecursion.Local.sum_map_labels`.
-/

namespace TopologicalRecursion.Local

open Finset

variable {n : ℕ}

/-- A sum over the ways of sharing out labels is a sum over subsets. -/
theorem sum_map_antidiagonal_labels {M : Type*} [AddCommMonoid M] (K : Fin n → ℕ)
    (J : Finset (Fin n)) (f : Multiset ℕ × Multiset ℕ → M) :
    ((labels K J).antidiagonal.map f).sum =
      ∑ I ∈ J.powerset, f (labels K I, labels K (J \ I)) := by
  classical
  induction J using Finset.induction_on generalizing f with
  | empty => simp [labels]
  | insert i J hi ih =>
    rw [labels_insert K hi, Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map, ih, ih, Finset.sum_powerset_insert hi, add_comm,
      add_comm (∑ I ∈ J.powerset, f (labels K I, labels K (insert i J \ I))),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hiI : i ∉ I := fun h => hi (mem_powerset.1 hI h)
    have h2 : insert i J \ insert i I = J \ I := by
      ext x
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd (Or.inl rfl) hne
        · exact ⟨hx, fun h => hne (Or.inr h)⟩
      · rintro ⟨hx, hne⟩
        exact ⟨Or.inr hx, fun h => h.elim (fun e => hi (e ▸ hx)) hne⟩
    simp only [Function.comp_apply, id, h2, insert_sdiff_of_notMem _ hiI, Prod.map,
      labels_insert K hiI, labels_insert K (show i ∉ J \ I by simp [hi])]

/-- A sum over the elements of the labels is a sum over the labels. -/
theorem sum_map_labels {M : Type*} [AddCommMonoid M] (K : Fin n → ℕ)
    (f : ℕ → Multiset ℕ → M) :
    ((labels K univ).map fun k => f k ((labels K univ).erase k)).sum =
      ∑ i, f (K i) (labels K (univ.erase i)) := by
  classical
  rw [Multiset.map_congr rfl (g := fun k => f k ((labels K univ).erase k)) fun _ _ => rfl,
    show ∀ g : ℕ → M, ((labels K univ).map g).sum = ∑ i, g (K i) from fun g => by
      rw [labels, Multiset.map_map]
      rfl]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← insert_erase (mem_univ i), labels_insert K (notMem_erase i _),
    Multiset.erase_cons_head]

end TopologicalRecursion.Local
