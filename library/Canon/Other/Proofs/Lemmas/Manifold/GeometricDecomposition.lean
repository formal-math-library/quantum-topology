import Canon.Other.Proofs.Lemmas.Manifold.Graph.Torus
import Canon.Other.Proofs.Manifold.JSJ

/-!
# Decompositions along tori

The empty decomposition, and decompositions of `S¹ × S¹ × ℝ` along sets invariant under the
second angle, whose pieces are Seifert fibred.
-/

noncomputable section

open Set Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

theorem decompositionPieces_empty_eq [ConnectedSpace M] :
    decompositionPieces (∅ : Set (Set M)) = {univ} := by
  simp [decompositionPieces, connectedComponentIn_univ]

theorem isGeometricDecomposition_empty_iff [ConnectedSpace M] :
    IsGeometricDecomposition (∅ : Set (Set M)) ↔
      IsSeifertFibred (univ : Set M) ∨
        IsHyperbolicThreeManifold (manifoldInterior 3 (univ : Set M)) := by
  refine ⟨fun h => h.isSeifertFibred_or_isHyperbolic univ ?_, fun h => ⟨finite_empty,
    pairwiseDisjoint_empty, by simp, by simpa [decompositionPieces_empty_eq] using h⟩⟩
  rw [decompositionPieces_empty_eq]
  rfl

/-- Off a closed set invariant under the second angle every component is Seifert fibred. -/
theorem isSeifertFibred_of_mem_decompositionPieces {T : Set (Set (Torus × ℝ))}
    (hT : IsClosed (⋃₀ T)) (hinv : ∀ S ∈ T, ∀ z w w' t, ((z, w), t) ∈ S → ((z, w'), t) ∈ S)
    {P : Set (Torus × ℝ)} (hP : P ∈ decompositionPieces T) : IsSeifertFibred P := by
  obtain ⟨x, -, rfl⟩ := hP
  refine isSeifertFibred_connectedComponentIn_compl hT ?_ x
  rintro z w w' t ⟨S, hS, h⟩
  exact ⟨S, hS, hinv S hS _ _ _ _ h⟩

theorem graphTorus_invariant (g : C(Circle, ℝ)) {z w w' : Circle} {t : ℝ}
    (h : ((z, w), t) ∈ graphTorus g) : ((z, w'), t) ∈ graphTorus g :=
  h

/-- A finite disjoint family of graph tori is a geometric decomposition. -/
theorem isGeometricDecomposition_image_graphTorus {s : Set C(Circle, ℝ)} (hs : s.Finite)
    (hd : (graphTorus '' s).PairwiseDisjoint id) :
    IsGeometricDecomposition (graphTorus '' s) where
  finite := hs.image _
  pairwiseDisjoint := hd
  isIncompressibleTorus := by
    rintro _ ⟨g, -, rfl⟩
    exact isIncompressibleTorus_graphTorus g
  isSeifertFibred_or_isHyperbolic P hP := by
    refine Or.inl (isSeifertFibred_of_mem_decompositionPieces ?_ ?_ hP)
    · rw [sUnion_image]
      exact hs.isClosed_biUnion fun g _ => isClosed_graphTorus g
    · rintro _ ⟨g, -, rfl⟩
      exact fun _ _ _ _ => graphTorus_invariant g

end Canon
