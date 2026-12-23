import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.Labelled
import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction

/-!
# Surfaces of actions on the tree of `SL₂`

A representation of the fundamental group of a compact smooth 3-manifold into `SL₂` of a discretely
valued field without fixed vertex gives a π₁-injective surface without compressing disc whose pieces
fix vertices and edges.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff MatrixGroups

namespace Canon.BassSerreTree

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {F : Type*} [Field F] {O : ValuationSubring F}

/-- A representation without fixed vertex gives a reduced labelled surface, missing a labelled
boundary. -/
theorem exists_reduced_surface [CompactSpace M] [T2Space M] [IsDiscreteValuationRing O]
    (ρ : FundamentalGroup M x₀ →* SL(2, F)) (hρ : IsNontrivialAction O ρ) {W₀ : Set M}
    (L₀ : Labelling (fun g (v : Vertex O) => ρ g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = manifoldBoundary 3 M) :
    ∃ S : Set M, CharacterVariety.PiecesFixVerticesAndEdges O ρ S ∧ IsSmoothTwoSidedSurface S ∧
      S.Nonempty ∧ S ∩ W₀ = ∅ ∧ ¬ IsCompressibleSurface S ∧ IsPi1Injective S ∧
      ∀ x ∈ S,
        (Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ¬ BoundsBall (connectedComponentIn S x)) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S x) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let act : MulAction (FundamentalGroup M x₀) (Vertex O) := MulAction.compHom (Vertex O) ρ
  obtain ⟨S, ⟨hS, ⟨Lc⟩, ⟨Ls⟩⟩, hne, hd, ⟨hc, hinj⟩, hred⟩ :=
    Canon.exists_reduced_surface_of_action (graph_isTree hπ) (fun g _ _ h => adj_smul (ρ g) h)
      (fun g x y h hxy _ => not_adj_smul hπ (ρ g) x ((show ρ g • x = y from hxy).symm ▸ h))
      L₀ hW₀ hρ
  exact ⟨S, CharacterVariety.piecesFixVerticesAndEdges_of_labelling Lc Ls (fun e => e.1)
    (fun e => e.2) (fun _ _ => rfl), hS, hne, hd, hc, hinj, hred⟩

end Canon.BassSerreTree
