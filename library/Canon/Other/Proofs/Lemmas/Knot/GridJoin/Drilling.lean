import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.ConeOff
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Moves
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets

/-!
# Drilling a grid link out of the join of two cycles

Checked stellar moves that make the arcs of a grid diagram full, coning these off, and further
moves that fix the cone vertex present the complement of the grid link as glued tetrahedra.

## Main results

* `Canon.GridDiagram.nonempty_homeomorph_space_of_drilling`
-/

noncomputable section

namespace Canon.FacetComplex

/-- Masks of vertices below `M` are below `2 ^ M`. -/
theorem maskOf_lt {l : List ℕ} {M : ℕ} (h : ∀ p ∈ l, p < M) : maskOf l < 2 ^ M :=
  Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun hb => by
    have := h i (testBit_maskOf.1 hb)
    omega

end Canon.FacetComplex

namespace Canon.GridDiagram

open FacetComplex GluedTetrahedra

variable {n N v KM MM : ℕ} {L₁ K₁ L₂ L₃ L₄ W W₁ W₂ : List ℕ}
  {ops : List (ℕ × List (ℕ × ℚ))} {V : List (List ℕ)} {T : Table}

/-- The join of two cycles less the arcs of a grid diagram is the glued space of a table, given
moves that make the arcs full (`L₁`, `K₁`), their coning off (`L₂`, with the facets `L₃`), moves
that fix the cone vertex (`L₄`) and a table that fits the last facets. -/
theorem nonempty_homeomorph_space_of_drilling (G : GridDiagram n) (hN : 2 * (n + 1) ≤ N)
    (hfull : IsPairHomeomorphic N L₁ K₁ (joinFacets n) G.joinEdges)
    (hcone : canConeOff N v KM MM L₁ K₁ L₂ ops W = true)
    (hfaces : coversFaces (coneFacets v KM MM L₂) L₃ W₁ = true ∧
      coversFaces L₃ (coneFacets v KM MM L₂) W₂ = true)
    (hreduced : IsPairHomeomorphic N L₄ [2 ^ v] L₃ [2 ^ v])
    (htable : checkFacets N v L₄ V T = true) :
    Nonempty (↥(realization (2 * (n + 1)) (joinFacets n) \
      realization (2 * (n + 1)) G.joinEdges) ≃ₜ Space T) := by
  rw [realization_eq_of_le hN (L := joinFacets n) (fun t ht => ?_),
    realization_eq_of_le hN (L := G.joinEdges) (fun t ht => ?_)]
  · obtain ⟨b⟩ := hfull.nonempty_homeomorph_diff
    obtain ⟨c⟩ := nonempty_homeomorph_coneOff hcone
    rw [Set.Subset.antisymm (realization_subset_of_coversFaces (N := N) hfaces.2)
      (realization_subset_of_coversFaces hfaces.1)] at c
    obtain ⟨d⟩ := hreduced.nonempty_homeomorph_diff
    obtain ⟨e⟩ := nonempty_homeomorph_of_checkFacets htable
    exact ⟨((b.symm.trans c.symm).trans d.symm).trans e⟩
  · simp only [joinEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨i, -, rfl | rfl⟩ := ht <;>
    · refine maskOf_lt fun p hp => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
  · simp only [joinFacets, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, j, hj, rfl⟩ := ht
    refine maskOf_lt fun p hp => ?_
    have h₁ := Nat.mod_lt (i + 1) (show 0 < n + 1 by omega)
    have h₂ := Nat.mod_lt (j + 1) (show 0 < n + 1 by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega

end Canon.GridDiagram

end
