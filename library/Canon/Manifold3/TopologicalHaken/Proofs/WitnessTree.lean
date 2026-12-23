/-
A witness of Haken in a closed manifold gives a tree with an action.
-/
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Manifold3.SufficientlyLarge.Proofs
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex

/-!
# The tree of a surface that makes a closed manifold Haken

A connected two-sided surface in a closed 3-manifold that is injective on fundamental groups and
is no sphere gives a tree, dual to its lifts in the universal cover, on which the fundamental
group acts without inversions and without a fixed vertex.

## Main results

* `NormalSurfaces.Haken.exists_tree_of_isWitness`
-/

open Set Topology Filter

namespace NormalSurfaces.Haken

/-- A witness of Haken in a closed manifold gives a tree on which the fundamental group acts
without inversions and without a fixed vertex. -/
theorem exists_tree_of_isWitness {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hb : TopManifold.boundary 3 M = ∅) {S : Set M} (hS : Manifold3.IsPi1Haken.IsWitness S)
    (x₀ : M) :
    ∃ (V : Type) (T : SimpleGraph V) (_ : MulAction (FundamentalGroup M x₀) V), T.IsTree ∧
      Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T ∧
      Canon.TreeSplitting.NoInversion (FundamentalGroup M x₀) T ∧
      ∀ v : V, ∃ g : FundamentalGroup M x₀, g • v ≠ v := by
  obtain ⟨hc, hp, h2, hsph, hinj, -⟩ := hS
  have := hM.t2Space
  have := hM.secondCountableTopology
  have hMi : Canon.manifoldInterior 3 M = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (by rw [← hM.boundary_eq_other, hb])
  have hSc : IsCompact S := hp.2.1.isCompact
  obtain ⟨b, hbe, h0, hn⟩ := (Manifold3.isTwoSided_iff_of_isCompact hSc).1 h2
  obtain ⟨c, hc', hc0⟩ := Manifold3.exists_isOpenEmbedding_real_of_bicollarNhd hSc hbe h0 hn
  let C : Canon.TwoSidedCut M := ⟨S, c, hSc, hc', hc0⟩
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hc
  have hSi : Canon.manifoldInterior 2 C.surface = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (image_eq_empty.1
      ((hp.isProperlyEmbeddedSurface h2 hM).boundary_eq.trans
        (by rw [← hM.boundary_eq_other, hb, inter_empty])))
  have hMm := Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hMi
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    Canon.exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  exact ⟨_, C.graph x₀, inferInstance, C.isTree_graph hloc, C.preservesAdj,
    C.noInversion hloc, fun v => C.exists_smul_ne hMi hSi hinj ⟨fun e => hsph ⟨e⟩⟩ v⟩

end NormalSurfaces.Haken
