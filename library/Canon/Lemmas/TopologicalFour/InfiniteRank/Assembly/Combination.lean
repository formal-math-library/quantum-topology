/-
A combination of concordance classes as the class of one iterated connected sum.
-/
import Canon.Lemmas.Knot.ConcordanceGroup
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Count

/-!
# Iterated connected sums

An integral combination of classes of knots is the class of a connected sum of copies of the
knots and of inverses of them, the copies of one knot all of one kind.  A property that the single
knots have and that some connected sum of two knots inherits is carried to the sum.

## Main results

* `TopologicalFour.InfiniteRank.exists_knot_of_list`: the iterated sum.
* `TopologicalFour.InfiniteRank.exists_list_of_finsupp`: the list of copies of a combination.
-/

open scoped Manifold
open Metric Knot

noncomputable section

namespace TopologicalFour.InfiniteRank

/-- A property of knots marked by lists, true of the single knots and passed on to a connected
sum with the joined list, holds of some knot for every non-empty list, with the summed class. -/
theorem exists_knot_of_list {G : Type*} [AddCommGroup G]
    {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}
    (hc : IsConcordanceGroup G c) {ι : Type*}
    (Q : ι → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → List ι → Prop)
    (hone : ∀ x, P (Q x) [x])
    (hsum : ∀ K K' v w, P K v → P K' w → ∃ L, IsSphereConnectedSum K K' L ∧ P L (v ++ w)) :
    ∀ w : List ι, w ≠ [] → ∃ K, P K w ∧ c K = (w.map fun x => c (Q x)).sum := by
  intro w hw
  induction w with
  | nil => exact absurd rfl hw
  | cons x w ih =>
    rcases eq_or_ne w [] with rfl | hw'
    · exact ⟨Q x, hone x, by simp⟩
    · obtain ⟨K, hK, hKc⟩ := ih hw'
      obtain ⟨L, hs, hL⟩ := hsum _ _ _ _ (hone x) hK
      refine ⟨L, hL, ?_⟩
      rw [hc.map_connectedSum _ _ _ hs, hKc, List.map_cons, List.sum_cons]

/-- The list of copies of an integral combination: a copy is an index with its kind, `true` for
the knot and `false` for its inverse, and the kind is the sign of the coefficient. -/
theorem exists_list_of_finsupp (l : ℕ →₀ ℤ) :
    ∃ w : List (ℕ × Bool), (∀ x ∈ w, x.2 = decide (0 < l x.1)) ∧
      (∀ j, (w.countP fun x => x.1 == j) = (l j).natAbs) ∧
      ∀ {G : Type} [AddCommGroup G] (g : ℕ → G),
        (w.map fun x => bif x.2 then g x.1 else -g x.1).sum = l.sum fun j a => a • g j := by
  classical
  refine ⟨l.support.toList.flatMap fun j =>
    List.replicate (l j).natAbs (j, decide (0 < l j)), ?_, fun j => ?_, fun {G} _ g => ?_⟩
  · intro x hx
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hj]
  · rw [List.countP_flatMap, Finset.sum_map_toList]
    simp only [Function.comp_apply, List.countP_replicate, beq_iff_eq]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp [Finsupp.notMem_support_iff.1 h]
  · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Finset.sum_map_toList,
      Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply]
    rw [List.map_replicate, List.sum_replicate]
    rcases lt_or_ge 0 (l j) with h | h
    · simp only [h, decide_true, cond_true]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg h.le]
    · simp only [not_lt.2 h, decide_false, cond_false, smul_neg]
      rw [← natCast_zsmul, Int.ofNat_natAbs_of_nonpos h, neg_smul, neg_neg]

end TopologicalFour.InfiniteRank

end
