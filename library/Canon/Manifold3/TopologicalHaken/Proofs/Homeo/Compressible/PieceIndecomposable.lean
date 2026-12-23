/-
The groups of a piece and of its boundary components are indecomposable.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedFibred.Codes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Indecomposable
import Canon.Lemmas.GroupTheory.TreeAction.SurfaceIndecomposable
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem

/-!
# Pieces as vertices of free splittings

The group of a closed connected orientable surface that is no sphere is nontrivial and fixes a
vertex in each tree with free edges.  So does, by the dual surface argument, the group of a piece,
whose boundary is injective and without spheres.  These are the hypotheses of the uniqueness of
the pieces of a system of discs.

## Main results

* `LowDimensionalTopology.fixesVertexInTrees_surface`.
* `LowDimensionalTopology.fixesVertexInTrees_boundaryComponent`.
* `LowDimensionalTopology.IsPiece.fixesVertexInTrees`, `LowDimensionalTopology.IsPiece.nontrivial_fundamentalGroup`.
-/

open Set Function Metric Topology Manifold3 NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology

/-- **The group of a closed connected orientable surface that is no sphere** is indecomposable
and nontrivial. -/
theorem fixesVertexInTrees_surface {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (h : Canon.IsOrientableManifold 2 X)
    (hint : Canon.manifoldInterior 2 X = univ)
    (hsph : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    FixesVertexInTrees (FundamentalGroup X x) ∧ Nontrivial (FundamentalGroup X x) := by
  obtain ⟨f, hf⟩ := ClosedFibred.exists_surjective_surface h hint hsph x
  refine ⟨?_, hf.nontrivial⟩
  have := h.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, -, hg⟩ := h.exists_surfaceGroup hint
  obtain ⟨e⟩ := hg x
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := exists_ne (1 : Multiplicative (ℤ × ℤ))
    obtain ⟨u, rfl⟩ := hf a
    refine ha ?_
    have h1 : f.comp e.symm.toMonoidHom = 1 := PresentedGroup.ext fun i => i.1.elim0
    simpa using DFunLike.congr_fun h1 (e u)
  refine FixesVertexInTrees.of_mulEquiv ?_ e.symm
  intro Y act T hT
  exact @TreeAction.exists_forall_smul_eq_orientableWord _ hg0 _ _
    (PresentedGroup.mk {Port.SurfaceWord.orientableWord g}) (PresentedGroup.mk_surjective _)
    (QuotientGroup.ker_mk' _) Y act T hT

/-- **The group of a boundary component that is no sphere** is indecomposable and nontrivial. -/
theorem fixesVertexInTrees_boundaryComponent {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Canon.IsOrientableManifold 3 M) {b : M} (hb : b ∈ Canon.manifoldBoundary 3 M)
    (hsph : IsEmpty (connectedComponent (⟨b, hb⟩ : Canon.manifoldBoundary 3 M) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    FixesVertexInTrees (FundamentalGroup (connectedComponentIn (Canon.manifoldBoundary 3 M) b)
        ⟨b, mem_connectedComponentIn hb⟩) ∧
      Nontrivial (FundamentalGroup (connectedComponentIn (Canon.manifoldBoundary 3 M) b)
        ⟨b, mem_connectedComponentIn hb⟩) := by
  have := hor.1.t2Space
  have : CompactSpace (Canon.manifoldBoundary 3 M) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  obtain ⟨hS, hSb⟩ := hor.manifoldBoundary_two
  have := hS.1.locallyPathConnectedSpace
  let L : Set (Canon.manifoldBoundary 3 M) := connectedComponent ⟨b, hb⟩
  have hopen : IsOpen L := isOpen_connectedComponent
  have : CompactSpace L := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hL : Canon.manifoldInterior 2 L = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun z hz =>
      hSb.le ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
        hopen.isOpenEmbedding_subtypeVal z).2 hz))
  let φ : L ≃ₜ connectedComponentIn (Canon.manifoldBoundary 3 M) b :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hb).symm)
  obtain ⟨hfix, hnt⟩ := fixesVertexInTrees_surface (hS.of_isOpenEmbedding
    hopen.isOpenEmbedding_subtypeVal) hL hsph ⟨⟨b, hb⟩, mem_connectedComponent⟩
  let ψ := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ
    (⟨⟨b, hb⟩, mem_connectedComponent⟩ : L))
  have hφ : φ ⟨⟨b, hb⟩, mem_connectedComponent⟩ = ⟨b, mem_connectedComponentIn hb⟩ :=
    Subtype.ext rfl
  exact hφ ▸ ⟨hfix.of_mulEquiv ψ, ψ.symm.toEquiv.nontrivial⟩

namespace IsPiece

variable {x : PieceInput}

/-- The group of a piece is indecomposable and nontrivial. -/
theorem fixesVertexInTrees_and_nontrivial (hx : IsPiece x) (p : x.space) :
    FixesVertexInTrees (FundamentalGroup x.space p) ∧
      Nontrivial (FundamentalGroup x.space p) := by
  obtain ⟨hcpt, hconn, hM, ⟨o⟩, hirr, -⟩ := hx.isHaken
  have := hcpt
  have := hconn
  have hor := isOrientableManifold_of_orientation hM o
  have := hM.t2Space
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  have hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 x.space) :=
    hM.boundary_eq_other ▸ hx.pi1Injective
  have hcomp : ∀ (b : x.space) (hb : b ∈ Canon.manifoldBoundary 3 x.space), _ :=
    fun b hb => fixesVertexInTrees_boundaryComponent (b := b) hor hb (by
      have hns := hx.noSphere
      rw [hM.boundary_eq_other] at hns
      exact hns ⟨b, hb⟩)
  refine ⟨fixesVertexInTrees_fundamentalGroup (hirr.toOther hM) hinj
    (fun b hb => (hcomp b hb).1) p, ?_⟩
  have := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace x.space := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases eq_empty_or_nonempty (Canon.manifoldBoundary 3 x.space) with hb | ⟨b, hb⟩
  · by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h := ClosedFibred.index_zpowers_eq_zero_of_closed hx.isHaken hb p 1
    rw [Subsingleton.elim (Subgroup.zpowers (1 : FundamentalGroup x.space p)) ⊤,
      Subgroup.index_top] at h
    exact one_ne_zero h
  · have := (hcomp b hb).2
    exact ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := x.space)
      b p).injective.comp
      (hinj.connectedComponentIn b ⟨b, mem_connectedComponentIn hb⟩)).nontrivial

/-- The group of a piece is indecomposable. -/
theorem fixesVertexInTrees (hx : IsPiece x) (p : x.space) :
    FixesVertexInTrees (FundamentalGroup x.space p) :=
  (hx.fixesVertexInTrees_and_nontrivial p).1

/-- The group of a piece is nontrivial. -/
theorem nontrivial_fundamentalGroup (hx : IsPiece x) (p : x.space) :
    Nontrivial (FundamentalGroup x.space p) :=
  (hx.fixesVertexInTrees_and_nontrivial p).2

end IsPiece

end LowDimensionalTopology

end
