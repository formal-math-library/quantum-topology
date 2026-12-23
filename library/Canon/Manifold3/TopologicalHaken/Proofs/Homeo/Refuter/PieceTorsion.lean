/-
The even part of the mirror group of a piece has no torsion.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.MirrorIso
import Canon.Manifold3.Hierarchy.Proofs.InputPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Homeomorph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceMaps
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable

/-!
# Torsion in the mirror group of a piece

The fundamental group of a piece has no torsion, so the elements of finite order of its mirror
group are the conjugates of the mirrors, and the even ones are trivial.  So the even part of the
group of a code that presents a piece has no torsion.

## Main results

* `LowDimensionalTopology.Refuter.eq_one_of_isOfFinOrder_of_isMirrorParity`.
* `LowDimensionalTopology.Refuter.eq_one_of_isOfFinOrder_of_presentedTest`.
-/

open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTopologicalHaken)
open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- The fundamental group of a Haken manifold without a sphere in its boundary has no torsion. -/
theorem eq_one_of_isOfFinOrder_of_isTopologicalHaken {M : Type} [TopologicalSpace M]
    (h : IsTopologicalHaken M)
    (hns : ∀ a : TopManifold.boundary 3 M,
      IsEmpty (connectedComponent a ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {z : M} (g : FundamentalGroup M z) (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨hc, hconn, hM, ⟨o⟩, hirr, S, hS⟩ := h
  have hor := NormalSurfaces.Haken.isOrientableManifold_of_orientation hM o
  have : Infinite (FundamentalGroup M z) := by
    rcases (Canon.manifoldBoundary 3 M).eq_empty_or_nonempty with hb | hb
    · exact NormalSurfaces.Haken.Hierarchy.infinite_fundamentalGroup_of_closed hor hb hS z
    · refine NormalSurfaces.Haken.infinite_fundamentalGroup_of_boundary hor hb (fun y hy => ?_) z
      rw [← hM.boundary_eq_other] at hy ⊢
      exact ⟨fun f => (hns ⟨y, hy⟩).false ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        ((Homeomorph.setCongr (connectedComponentIn_eq_image hy).symm).trans f))⟩
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  exact Manifold3.eq_one_of_isOfFinOrder_of_irreducible
    (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor) hirr hg

variable {x : PieceInput} {P : List (List ℕ)} {a : ℕ}

/-- **The even elements of finite order of the mirror group of a piece are trivial.** -/
theorem eq_one_of_isOfFinOrder_of_isMirrorParity (hx : IsPiece x)
    (ht : treeTest x.1 a P = true) {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    (hπ : IsMirrorParity x P π) {g : pieceGroup x P} (heven : π g = 1) (hg : IsOfFinOrder g) :
    g = 1 := by
  have ha := (treeTest_iff.1 ht).2.1
  obtain ⟨k, rep, hmem, hrep, -⟩ := exists_classReps x.1 (sideList x.1)
  obtain ⟨e, hincl, -, hwalk⟩ := exists_mirrorEquiv ht
    (fun m hm => exists_superset_of_mem_sideList hm) rep hmem hrep
  have hparity : π = (MirrorGroup.parity _).comp e.toMonoidHom := by
    refine mirrorHom_ext ht (PresentedGroup.ext fun i => ?_) fun v hv => ?_
    · change π (mirrorIncl ht _ (listedVal _ [(i, true)])) =
        MirrorGroup.parity _ (e (mirrorIncl ht _ (listedVal _ [(i, true)])))
      rw [hincl, MirrorGroup.parity_incl]
      rcases lt_or_ge i (pairBound x.1) with hi | hi
      · rw [mirrorIncl_pair ht hi]
        refine (hπ i (Nat.lt_add_right _ hi)).trans ?_
        rw [getD_mirrorBits (Nat.lt_add_right _ hi), decide_eq_false (not_le.2 hi)]
        rfl
      · rw [listedVal_of_le (P := listPresentation x.1 P) hi, map_one]
        exact map_one π
    · have hk : mirrorGen x.1 v < pairBound x.1 + (x.1.1 + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_of_le hv) _
      refine (hπ (mirrorGen x.1 v) hk).trans ?_
      rw [getD_mirrorBits hk]
      by_cases hm : SameMember (x.1.1, sideList x.1) v v
      · obtain ⟨j, ⟨l, hl⟩, -⟩ := hrep v hm
        simp [mirrorGen, hm, MonoidHom.comp_apply, hwalk j l v hl, MirrorGroup.parity_mirror,
          parityVal]
      · simp [mirrorGen, hm, MonoidHom.comp_apply, mirrorVal_eq_one hv hm, parityVal]
  refine e.injective ((map_one e).symm ▸ MirrorGroup.eq_one_of_isOfFinOrder_of_parity
    (fun b hb => ?_) (e.toMonoidHom.isOfFinOrder hg) ?_)
  · have h1 := eq_one_of_isOfFinOrder_of_isTopologicalHaken hx.isHaken hx.noSphere
      ((loopEquiv ht ha).symm b) ((loopEquiv ht ha).symm.toMonoidHom.isOfFinOrder hb)
    rwa [MulEquiv.map_eq_one_iff] at h1
  · rw [← heven, hparity]
    rfl

/-- **The even part of the group of a code that presents a piece has no torsion.** -/
theorem eq_one_of_isOfFinOrder_of_presentedTest {C : PieceCode} {t : PresentedCert}
    (hx : IsPiece x) (h : presentedTest x C t = true)
    {χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : ∀ w, χ (listedVal _ w) =
      parityVal (LowDimensionalTopology.wordParity C.1.toGraphCode.presentation.1 C.2.1 w))
    {g : listedGroup C.1.toGraphCode.presentation} (heven : χ g = 1) (hg : IsOfFinOrder g) :
    g = 1 := by
  obtain ⟨ht, e, -, he⟩ := exists_of_presentedTest h hχ
  obtain ⟨g, rfl⟩ := e.surjective g
  rw [eq_one_of_isOfFinOrder_of_isMirrorParity hx ht (π := χ.comp e.toMonoidHom) he heven
    (by simpa using e.symm.toMonoidHom.isOfFinOrder hg), map_one]

end LowDimensionalTopology.Refuter
