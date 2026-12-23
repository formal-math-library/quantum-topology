/-
The even centraliser of a mirror of a piece is a surface group.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.CentraliserPairing
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceMaps
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs

/-!
# The centraliser of a mirror of a piece

The boundary of a piece is injective, so the group of a boundary component is the subgroup of the
closed walks at a label on it, and that is the even centraliser of the mirror at the label: a
closed orientable surface group.

## Main results

* `LowDimensionalTopology.Refuter.IsMirrorParity.map_mirrorIncl`, `IsMirrorParity.map_mirrorVal`.
* `LowDimensionalTopology.Refuter.exists_evenCentralizer_equiv_surface`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.GraphGroup
open Manifold3 (tetrahedraSpace)
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {x : PieceInput} {P : List (List ℕ)} {a v : ℕ}
  {π : pieceGroup x P →* Multiplicative (ZMod 2)}

/-- The group of the piece is even. -/
theorem IsMirrorParity.map_mirrorIncl (hπ : IsMirrorParity x P π)
    (ht : treeTest x.1 a P = true) (g : listedGroup (listPresentation x.1 P)) :
    π (mirrorIncl ht (sideList x.1) g) = 1 := by
  refine DFunLike.congr_fun (?_ : π.comp (mirrorIncl ht (sideList x.1)) = 1) g
  refine PresentedGroup.ext fun i => ?_
  change π (mirrorIncl ht _ (listedVal _ [(i, true)])) = 1
  rcases lt_or_ge i (pairBound x.1) with hi | hi
  · rw [mirrorIncl_pair ht hi]
    refine (hπ i (Nat.lt_add_right _ hi)).trans ?_
    rw [getD_mirrorBits (Nat.lt_add_right _ hi), decide_eq_false (not_le.2 hi)]
    rfl
  · rw [listedVal_of_le (P := listPresentation x.1 P) hi, map_one]
    exact map_one π

/-- The mirrors are odd. -/
theorem IsMirrorParity.map_mirrorVal (hπ : IsMirrorParity x P π)
    (hv : SameMember x.sides v v) :
    π (mirrorVal x.1 P (sideList x.1) v) = Multiplicative.ofAdd 1 := by
  have hk : mirrorGen x.1 v < pairBound x.1 + (x.1.1 + 1) :=
    Nat.add_lt_add_left (Nat.lt_succ_of_le hv.1) _
  refine (hπ (mirrorGen x.1 v) hk).trans ?_
  rw [getD_mirrorBits hk]
  simp [mirrorGen, parityVal, show SameMember (x.1.1, sideList x.1) v v from hv]

/-- **The even centraliser of a mirror of a piece is a closed surface group.** -/
theorem exists_evenCentralizer_equiv_surface (hx : IsPiece x) (ht : treeTest x.1 a P = true)
    (hπ : IsMirrorParity x P π) (hv : SameMember x.sides v v) :
    ∃ g : ℕ, Nonempty (↥(evenCentralizer π (mirrorVal x.1 P (sideList x.1) v)) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g}) := by
  have hL : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have ha := (treeTest_iff.1 ht).2.1
  have hM := hx.isTopologicalManifold
  have := hx.compactSpace
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  obtain ⟨hS2, hS0⟩ := hx.isOrientableManifold.manifoldBoundary_two
  have hS : Canon.manifoldBoundary 3 x.space = sublistPart x.1 (sideList x.1) :=
    Set.ext fun p => hx.mem_manifoldBoundary_iff
  have : CompactSpace (Canon.manifoldBoundary 3 x.space) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  have hinjP := hx.isPi1Injective
  rw [hS] at hS2 hS0 hinjP this
  let b := partVertex hL hv
  -- the group of the component
  have := hS2.1.t2Space
  have := hS2.1.locallyPathConnectedSpace
  let S := connectedComponent b
  have hopen : IsOpen S := isOpen_connectedComponent
  have : CompactSpace S := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨g, -, hg⟩ := (hS2.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal).exists_surfaceGroup
    (Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun z hz =>
      hS0.le ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
        hopen.isOpenEmbedding_subtypeVal z).2 hz)))
  obtain ⟨eS⟩ := hg ⟨b, mem_connectedComponent⟩
  let jS := MulEquiv.ofBijective _
    (Canon.bijective_map_val_of_connectedComponent_subset (L := S) mem_connectedComponent
      subset_rfl)
  obtain ⟨γ, hγ⟩ := exists_path_toListed_eq_one ht hL hv ha
  let j : FundamentalGroup (sublistPart x.1 (sideList x.1)) b →*
      listedGroup (listPresentation x.1 P) :=
    (loopEquiv ht ha).toMonoidHom.comp
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ b))
  have hj : Function.Injective j := (loopEquiv ht ha).injective.comp
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).injective.comp (hinjP b))
  have hrange : j.range = walkSubgroup x.1 P (sideList x.1) v := by
    rw [← map_peripheralSubgroupB ht hL hv ha γ hγ, FundamentalGroup.peripheralSubgroupB,
      MonoidHom.map_range, MonoidHom.map_range]
  have hmem : ∀ k : walkSubgroup x.1 P (sideList x.1) v,
      mirrorIncl ht (sideList x.1) k ∈ evenCentralizer π (mirrorVal x.1 P (sideList x.1) v) :=
    fun k => by
      obtain ⟨l, hl, hk⟩ := (mem_walkSubgroup hL hv).1 k.2
      rw [← hk]
      exact mem_evenCentralizer.2 ⟨(mirrorVal_walk ht hl).symm, hπ.map_mirrorIncl ht _⟩
  let θ : walkSubgroup x.1 P (sideList x.1) v →*
      ↥(evenCentralizer π (mirrorVal x.1 P (sideList x.1) v)) :=
    ((mirrorIncl ht (sideList x.1)).comp (walkSubgroup x.1 P (sideList x.1) v).subtype).codRestrict
      _ hmem
  have hθ : Function.Bijective θ := by
    refine ⟨fun k k' hk => Subtype.ext
      (Function.LeftInverse.injective (foldHom_mirrorIncl ht) (congrArg Subtype.val hk)),
      fun u => ?_⟩
    obtain ⟨l, hl, hl'⟩ := exists_walk_of_mem_evenCentralizer ht hL (hπ.map_mirrorIncl ht)
      (hπ.map_mirrorVal hv) hv u
    exact ⟨⟨_, (mem_walkSubgroup hL hv).2 ⟨l, hl, rfl⟩⟩, Subtype.ext hl'.symm⟩
  exact ⟨g, ⟨(MulEquiv.ofBijective θ hθ).symm.trans ((MulEquiv.subgroupCongr hrange.symm).trans
    ((MonoidHom.ofInjective hj).symm.trans (jS.symm.trans eS)))⟩⟩

end LowDimensionalTopology.Refuter
