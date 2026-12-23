/-
A closed manifold with small pieces on both sides of a torus has a code of a closed special piece.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Elliptic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolRecognition
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ClosedKinds

/-!
# The code of a torus bundle or semi-bundle

In a minimal decomposition a torus with pieces that are virtually boundary on both sides makes the
closed manifold a torus bundle or the union of two twisted intervals over Klein bottles.  Its group
then has a Sol code, or a Seifert code when the monodromy is elliptic.

## Main results

* `LowDimensionalTopology.Chambers.exists_closedCode_of_sides`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Canon (TwoSidedCut)
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)
open LowDimensionalTopology (listedGroup)
open LowDimensionalTopology.Refuter (ClosedCode isClosedCode closedPresentation)

namespace LowDimensionalTopology.Chambers

/-- **Small pieces on both sides of a torus give a code of a closed special piece.** -/
theorem exists_closedCode_of_sides {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] {x₀ : M}
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) {C : TwoSidedCut M}
    (hC : C.surface = ⋃₀ 𝒯) (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {y : C.surface}
    (hy : ∀ s : ℝ, (s = 1 ∨ s = -1) → IsVirtuallyBoundary ↥(piece C (C.collar (y, s)))) :
    ∃ c : ClosedCode, isClosedCode c = true ∧
      Nonempty (listedGroup (closedPresentation c) ≃* FundamentalGroup M x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases exists_solCode_or_elliptic hM hirr hbdM h hne hC exists_nhds_loops_null hleast
    (x₀ := x₀) hy with
    ⟨c, hc, e⟩ | ⟨ι, π, t, A, hinj, hex, ht, hA, htr, hconj⟩
  · exact ⟨.inr c, hc, e⟩
  · obtain ⟨c, hc, e⟩ := Sol.exists_seifertCode_of_elliptic hinj hex ht hA htr hconj
    exact ⟨.inl c, hc, e⟩

end LowDimensionalTopology.Chambers

end
