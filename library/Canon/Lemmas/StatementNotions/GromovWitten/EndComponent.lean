import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Irreducible

/-!
# A component at the end of a connected space
-/

open Set

namespace StatementNotions.GromovWitten

/-- A connected space with finitely many irreducible components, and more than one, stays connected
without one of them, and that one can be chosen different from a given one. -/
theorem exists_isConnected_sUnion_sdiff {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (hf : (irreducibleComponents X).Finite) {Z : Set X} (hZ : Z ∈ irreducibleComponents X)
    (hne : Z ≠ univ) :
    ∃ E ∈ irreducibleComponents X, E ≠ Z ∧ IsConnected (⋃₀ (irreducibleComponents X \ {E})) := by
  have hcl {T : Set (Set X)} (hT : T ⊆ irreducibleComponents X) : IsClosed (⋃₀ T) := by
    rw [sUnion_eq_biUnion]
    exact (hf.subset hT).isClosed_biUnion fun W hW =>
      isClosed_of_mem_irreducibleComponents W (hT hW)
  have hx (x : X) := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨T, ⟨hT, hTne, hZT, hTc⟩, hmax⟩ := (hf.finite_subsets.subset
    (t := {T | T ⊆ irreducibleComponents X ∧ T ≠ irreducibleComponents X ∧ Z ∈ T ∧
      IsConnected (⋃₀ T)}) fun T hT => hT.1).exists_maximal ⟨{Z}, singleton_subset_iff.2 hZ,
        fun h => hne (eq_univ_of_forall fun x => (h ▸ hx x : _ ∈ ({Z} : Set (Set X))) ▸
          mem_irreducibleComponent), rfl, by simpa using hZ.1.isConnected⟩
  obtain ⟨F, hF, hFT⟩ := exists_of_ssubset (hT.ssubset_of_ne hTne)
  obtain ⟨x, -, hxT, E, ⟨hE, hET⟩, hxE⟩ := isPreconnected_closed_iff.1 isPreconnected_univ
    (⋃₀ T) (⋃₀ (irreducibleComponents X \ T)) (hcl hT) (hcl sdiff_subset)
    (fun x _ => by
      by_cases h : irreducibleComponent x ∈ T
      · exact .inl ⟨_, h, mem_irreducibleComponent⟩
      · exact .inr ⟨_, ⟨hx x, h⟩, mem_irreducibleComponent⟩)
    (by simpa using hTc.nonempty) (by
      obtain ⟨y, hy⟩ := hF.1.nonempty
      exact ⟨y, trivial, F, ⟨hF, hFT⟩, hy⟩)
  have h : insert E T = irreducibleComponents X := by
    by_contra h
    refine hET (hmax ⟨insert_subset hE hT, h, .inr hZT, ?_⟩ (subset_insert E T) (mem_insert E T))
    rw [sUnion_insert]
    exact IsConnected.union ⟨x, hxE, hxT⟩ hE.1.isConnected hTc
  refine ⟨E, hE, fun h => hET (h ▸ hZT), ?_⟩
  rwa [← h, insert_sdiff_self_of_notMem hET]

end StatementNotions.GromovWitten
