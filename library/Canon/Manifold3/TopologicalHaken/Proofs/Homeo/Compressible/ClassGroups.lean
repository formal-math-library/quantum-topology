/-
The groups of the classes of sides of a piece are indecomposable.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceHomeomorphism
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceIndecomposable

/-!
# The groups of the classes

A class of sides of a piece is a component of its boundary, a closed orientable surface that is no
sphere, so its group is nontrivial and fixes a vertex in each tree with free edges.

## Main results

* `LowDimensionalTopology.IsPiece.fixesVertexInTrees_classSpace`.
-/

open Set Topology Metric
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Canon (manifoldBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.IsPiece

variable {x : PieceInput}

/-- A class is homeomorphic to the component of each of its points. -/
theorem nonempty_homeomorph_connectedComponent (hx : IsPiece x) {v : ℕ}
    (hv : SameMember x.sides v v) (z : classSpace x.1.1 (sideList x.1) v) :
    ∃ φ : classSpace x.1.1 (sideList x.1) v ≃ₜ connectedComponent (hx.classToBoundary v z),
      φ z = ⟨_, mem_connectedComponent⟩ := by
  have := hx.compactSpace
  have := (hx.isOrientableManifold.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have hjoin : ∀ p : manifoldBoundary 3 x.space,
      p ∈ connectedComponent (hx.classToBoundary v z) ↔
        (hx.boundaryEquiv p : Fin (x.1.1 + 1) → ℝ) ∈ classSpace x.1.1 (sideList x.1) v :=
    fun p => by
    rw [← pathComponent_eq_connectedComponent, hx.mem_classSpace_iff_joined hv]
    exact ⟨(hx.joined_classToBoundary hv z).trans, (hx.joined_classToBoundary hv z).symm.trans⟩
  refine ⟨{ toFun := fun p => ⟨hx.classToBoundary v p, (hjoin _).2 ?_⟩
            invFun := fun p => ⟨_, (hjoin p.1).1 p.2⟩
            left_inv := fun p => Subtype.ext ?_
            right_inv := fun p => Subtype.ext (hx.boundaryEquiv.symm_apply_apply p.1)
            continuous_toFun := (hx.classToBoundary v).continuous.subtype_mk _
            continuous_invFun := by fun_prop }, rfl⟩
  · rw [classToBoundary, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    exact p.2
  · show (hx.boundaryEquiv (hx.boundaryEquiv.symm _) : Fin (x.1.1 + 1) → ℝ) = _
    rw [Homeomorph.apply_symm_apply]
    rfl

/-- **The group of a class** is indecomposable and nontrivial. -/
theorem fixesVertexInTrees_classSpace (hx : IsPiece x) {v : ℕ} (hv : SameMember x.sides v v)
    (z : classSpace x.1.1 (sideList x.1) v) :
    FixesVertexInTrees (FundamentalGroup (classSpace x.1.1 (sideList x.1) v) z) ∧
      Nontrivial (FundamentalGroup (classSpace x.1.1 (sideList x.1) v) z) := by
  have := hx.compactSpace
  have hor := hx.isOrientableManifold
  have := hor.1.t2Space
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hx.isTopologicalManifold
  let := cs
  have : CompactSpace (manifoldBoundary 3 x.space) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  obtain ⟨hB, hBb⟩ := hor.manifoldBoundary_two
  have := hB.1.locallyPathConnectedSpace
  have := hB.1.t2Space
  obtain ⟨φ, hφ⟩ := hx.nonempty_homeomorph_connectedComponent hv z
  set b := hx.classToBoundary v z
  have hopen : IsOpen (connectedComponent b) := isOpen_connectedComponent
  have : CompactSpace (connectedComponent b) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent b) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hL : Canon.manifoldInterior 2 (connectedComponent b) = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun q hq => hBb.le
      ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal q).2
        hq))
  obtain ⟨hfix, hnt⟩ := fixesVertexInTrees_surface
    (hB.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal) hL (hx.isEmpty_sphere b) (φ z)
  let ψ := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ z)
  exact ⟨hfix.of_mulEquiv ψ.symm, ψ.toEquiv.nontrivial⟩

end LowDimensionalTopology.IsPiece

end
