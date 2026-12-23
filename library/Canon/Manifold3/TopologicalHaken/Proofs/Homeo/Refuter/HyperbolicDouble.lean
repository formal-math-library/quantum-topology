/-
Pieces with a hyperbolic double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Atoroidal
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.DoubleExists.Irreducible
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeCode
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceFlip
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceTorsion

/-!
# Pieces with a hyperbolic double

When the double of a piece is atoroidal and not Seifert fibred, it is hyperbolic, and the mirror
group of the piece is a group of isometries with the group of the double as a cocompact lattice.
So the piece has a code with one lattice vertex: the empty family of tori of the double.

## Main results

* `LowDimensionalTopology.Refuter.exists_latticeCode_of_double`.
-/

open Set Function Topology Hyperbolic Hyperbolic.HalfSpaceModel
open LowDimensionalTopology.ListedGroup
open Canon (IsOrientableManifold manifoldBoundary)
open Manifold3.GeometricDecompositionExistence (seifertFibration_or_completeStructure_of_toral)

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {x : PieceInput} {a : ℕ} {P : List (List ℕ)}

/-- **A piece with a hyperbolic double has a lattice code.** -/
theorem exists_latticeCode_of_double (hx : IsPiece x) (hP : treeTest x.1 a P = true) {M : Type}
    [TopologicalSpace M] {D : Doubling x.space M} {C : Canon.TwoSidedCut M} {a₀ : D.seam}
    (hM : TopManifold.IsClosedManifold 3 M) (hor : IsOrientableManifold 3 M) [ConnectedSpace M]
    (hirr : Manifold3.IsIrreducible M) (hseam : D.seam = manifoldBoundary 3 x.space)
    (hC : D.IsFlipCut a₀ C) (hat : Manifold3.IsAtoroidal M)
    (hns : IsEmpty (Manifold3.SeifertFibration M)) :
    ∃ (C : PieceCode) (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (e : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation),
      C.isStandard = true ∧ IsCodeParity C χ ∧ IsMirrorParity x P (χ.comp e.toMonoidHom) ∧
      ∀ v : Fin C.1.toGraphCode.numVertices, ∃ κ, latticeKindTest C v κ = true := by
  have hMT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM).1
  have := hM.t2Space
  have := hM.compactSpace
  have := hMT.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hx.pathConnectedSpace
  have : CompactSpace x.space := hx.isHaken.1
  -- the complete structure of the double
  have hb : TopManifold.boundary 3 M = ∅ := hM.boundary_eq_empty
  have hb' : manifoldBoundary 3 M = ∅ := hMT.boundary_eq_other ▸ hb
  obtain ⟨H, hH⟩ := (seifertFibration_or_completeStructure_of_toral
    hor (hirr.toOther hMT) (fun z hz => absurd hz (by simp [hb']))
    (ClosedSplit.isGeomAtoroidal_of_isAtoroidal hb hat)).resolve_left fun ⟨F⟩ => hns.false F
  set S := H.transport (((Homeomorph.setCongr (by rw [hb, compl_empty])).trans
    (Homeomorph.Set.univ M)).symm)
  have hS : S.volume < ⊤ := hH
  -- the seam
  have hinj : ∀ s : D.seam, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, x.space)) s) := by
    rw [hseam]
    exact hx.isPi1Injective
  have hsphere : PathConnectedSpace D.seam →
      IsEmpty (D.seam ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun hconn => ⟨fun f => by
    have hns' := hx.noSphere
    rw [hx.isTopologicalManifold.boundary_eq_other, ← hseam] at hns'
    exact (hns' a₀).false (((Homeomorph.setCongr
      (PreconnectedSpace.connectedComponent_eq_univ a₀)).trans
        (Homeomorph.Set.univ D.seam)).trans f)⟩
  -- the mirror group is a lattice
  obtain ⟨e, he⟩ := exists_pieceGroup_flipGroup hx hP hseam hC
  set χ : D.FlipGroup a₀ →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom
  have htf : ∀ g ∈ χ.ker, IsOfFinOrder g → g = 1 := fun g hg hfin => by
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [eq_one_of_isOfFinOrder_of_isMirrorParity hx hP he hg
      (by simpa using e.symm.toMonoidHom.isOfFinOrder hfin), map_one]
  obtain ⟨hfin, ρ, hρ, hΓ, htrans, hZ⟩ := Doubling.exists_latticeRep_flipGroup hC
    hx.isTopologicalManifold.toOther hseam hsphere hinj S hS
    (S.le_orientationPreserving_of_isOrientableManifold hor)
    (P := χ.ker) SemidirectProduct.range_inl_eq_ker_rightHom.symm
  obtain ⟨Q, χc, Ψ, hQ, hχc, hpar, hkind⟩ :=
    exists_latticeCode e χ htf hρ hΓ htrans hZ
  refine ⟨Q, χc, e.trans Ψ.symm, hQ, hχc, ?_, hkind⟩
  have hcomp : χc.comp (e.trans Ψ.symm).toMonoidHom = χ.comp e.toMonoidHom :=
    MonoidHom.ext fun g => by
    simp [← hpar]
  rwa [hcomp]

end LowDimensionalTopology.Refuter
