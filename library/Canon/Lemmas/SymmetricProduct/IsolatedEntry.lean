/-
Entries of an unordered tuple that are different from all the others.
-/
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Isolated entries

Two entries in an open set stay there under small changes of an unordered tuple, and an entry
different from all others stays the only value near it.

## Main results

* `SymmetricProductSpace.eventually_exists_two_mem`: two entries in an open set.
* `SymmetricProductSpace.eventually_existsUnique_mem`: an isolated entry.
-/

open Topology Filter Set

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Near a tuple with two entries in an open set every tuple has two entries there. -/
theorem eventually_exists_two_mem {P : Fin d → S} {i j : Fin d} {N : Set S} (hN : IsOpen N)
    (hi : P i ∈ N) (hj : P j ∈ N) :
    ∀ᶠ s in 𝓝 (mk P), ∃ Q, mk Q = s ∧ Q i ∈ N ∧ Q j ∈ N := by
  filter_upwards [(isOpenMap_mk (U := {Q : Fin d → S | Q i ∈ N ∧ Q j ∈ N})
    ((hN.preimage (continuous_apply i)).inter (hN.preimage (continuous_apply j)))).mem_nhds
      ⟨P, ⟨hi, hj⟩, rfl⟩] with s hs
  obtain ⟨Q, hQ, rfl⟩ := hs
  exact ⟨Q, rfl, hQ⟩

/-- Near a tuple with an entry different from all others exactly one entry of the tuple, counted
with multiplicity, is near that entry. -/
theorem eventually_existsUnique_mem [T2Space S] {P : Fin d → S} {i : Fin d}
    (hi : ∀ j, j ≠ i → P j ≠ P i) {N : Set S} (hN : N ∈ 𝓝 (P i)) :
    ∃ N' ⊆ N, IsOpen N' ∧ P i ∈ N' ∧
      ∀ᶠ s in 𝓝 (mk P), ∃ Q, mk Q = s ∧ ∀ j, Q j ∈ N' ↔ j = i := by
  obtain ⟨V, W, hV, hW, hiV, hjW, hVW⟩ := SeparatedNhds.of_finset_finset
    ({P i} : Finset S) (by classical exact (Finset.univ.erase i).image P) (by
      simp only [Finset.disjoint_singleton_left, Finset.mem_image, not_exists, not_and]
      exact fun j hj => hi j (Finset.ne_of_mem_erase hj))
  simp only [Finset.coe_singleton, singleton_subset_iff] at hiV
  refine ⟨interior N ∩ V, inter_subset_left.trans interior_subset, isOpen_interior.inter hV,
    ⟨mem_interior_iff_mem_nhds.2 hN, hiV⟩, ?_⟩
  have hU : IsOpen {Q : Fin d → S | Q i ∈ interior N ∩ V ∧ ∀ j, j ≠ i → Q j ∈ W} := by
    refine ((isOpen_interior.inter hV).preimage (continuous_apply i)).inter ?_
    show IsOpen {Q : Fin d → S | ∀ j, j ≠ i → Q j ∈ W}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      hW.preimage (continuous_apply j)
  filter_upwards [(isOpenMap_mk _ hU).mem_nhds ⟨P, ⟨⟨mem_interior_iff_mem_nhds.2 hN, hiV⟩,
    fun j hj => hjW (by simp only [Finset.coe_image, mem_image]
                        exact ⟨j, by simpa using hj, rfl⟩)⟩, rfl⟩] with s hs
  obtain ⟨Q, ⟨hQi, hQ⟩, rfl⟩ := hs
  refine ⟨Q, rfl, fun j => ⟨fun hjN => ?_, fun h => h ▸ hQi⟩⟩
  by_contra hne
  exact disjoint_left.1 hVW hjN.2 (hQ j hne)

end SymmetricProductSpace
