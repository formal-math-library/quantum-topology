import Canon.Manifold3.CullerShalen.Statements
import Canon.Bridge.Proofs.GroupTheory.Splitting
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.IdealPointSurface
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# An ideal point gives an associated essential surface

Proof of `Manifold3.exists_essentialSystem_of_isIdealPoint`: the action at a lift, the splitting
and the reduced surface of the action, read in the tree of `SL₂` over the function field of the
lifted curve.

## Main results

* `Manifold3.exists_essentialSystem_of_isIdealPoint_proved`.
-/

open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Manifold3

open CharacterVariety

/-- An ideal point of a compact, connected, orientable, irreducible 3-manifold has a lift, and at
every lift the group splits over an edge stabiliser, regular traces fix vertices and an essential
surface is associated to the action.

Route: the steps of Culler and Shalen, whom the sources cite. Lifting the curve and the point is
`CharacterVariety.exists_isLift_of_isIdealPoint`; the classes of lattices form a tree by Serre's
theorem `Canon.BassSerreTree.graph_isTree`; the action is nontrivial by
`Canon.CharacterVariety.IsLift.isNontrivialAction`; Serre's theorem on such actions gives the
splitting as `Canon.CharacterVariety.IsLift.hasNontrivialSplitting`; a regular trace fixes a vertex
by `Canon.CharacterVariety.IsLift.exists_fixed_of_isRegularAt`; Stallings' surface with its
compressions and deletions is `Canon.BassSerreTree.exists_reduced_surface`, where the loop theorem
`Canon.exists_isPLDiscIn_isEssential` gives the discs; it is essential by
`Canon.IsSmoothTwoSidedSurface.isEssentialSystem`. Departure: the surface is built smoothly, as a
regular level set, not with triangulations. -/
theorem exists_essentialSystem_of_isIdealPoint_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) (x₀ : M)
    (C : AlgebraicSet.Curve (CharacterVariety.characterCoordinateRing (FundamentalGroup M x₀)))
    (x : AlgebraicSet.Place ℂ C.functionField) (hx : C.IsIdealPoint x) :
    (∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup M x₀)))
        (y : AlgebraicSet.Place ℂ D.functionField), CharacterVariety.IsLift D y C x) ∧
      ∀ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup M x₀)))
        (y : AlgebraicSet.Place ℂ D.functionField), CharacterVariety.IsLift D y C x →
        ((¬ ∃ s : BruhatTitsB.Vertex y.ring D.functionField,
              ∀ γ : FundamentalGroup M x₀, CharacterVariety.curveTautologicalRep D γ • s = s) ∧
            ∃ s t : BruhatTitsB.Vertex y.ring D.functionField,
              (BruhatTitsB.tree y.ring D.functionField).Adj s t ∧
              Group.SplitsOver
                ((MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) D.functionField) s ⊓
                    MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) D.functionField)
                      t).comap
                  (CharacterVariety.curveTautologicalRep D))) ∧
          (∀ γ : FundamentalGroup M x₀, CharacterVariety.curveTrace C γ ∈ x.ring →
            ∃ s : BruhatTitsB.Vertex y.ring D.functionField,
              CharacterVariety.curveTautologicalRep D γ • s = s) ∧
          ∃ S : Set M, IsEssentialSystem S ∧
            HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) x₀
              (CharacterVariety.curveTautologicalRep D) S := by
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  refine ⟨exists_isLift_of_isIdealPoint C x hx, fun D y h => ?_⟩
  have h' := h.isLift_liftPlace
  have he := @mem_liftPlace_iff _ _ D y
  have hρ := map_functionFieldEquiv D
  refine ⟨⟨(BruhatTitsB.isNontrivialAction_iff he hρ).1 h'.isNontrivialAction, ?_⟩,
    fun γ hγ => (BruhatTitsB.exists_smul_vertex_eq_iff he hρ γ).1
      (h'.exists_fixed_of_isRegularAt hγ), ?_⟩
  · obtain ⟨v, w, hvw, hsplit⟩ := h'.hasNontrivialSplitting
    refine ⟨BruhatTitsB.vertexEquiv he v, BruhatTitsB.vertexEquiv he w,
      (BruhatTitsB.vertexEquiv_adj_iff he).2 hvw, ?_⟩
    rw [BruhatTitsB.comap_edgeStabilizer_eq he hρ]
    exact hsplit.splitsOver
  · have := IsManifold.of_le (I := 𝓡∂ 3) (M := M) (m := 1) (n := ∞) (by simp)
    obtain ⟨S, hS, hfix, -⟩ := h.exists_essentialSystem
      (hirr.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace))
      (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM) (W₀ := ∅)
      { toFun := fun z hz => hz.elim, map_loop := fun z hz => hz.elim,
        map_path := fun z _ hz => hz.elim }
      (Or.inl rfl)
    exact ⟨S, hS, hfix⟩

end Manifold3
