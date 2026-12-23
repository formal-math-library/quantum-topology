/-
The cusp part stays malnormal along the levels of a tower.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Malnormal
import Canon.Manifold3.Hierarchy.Proofs.WitnessInjective
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInvariant
import Canon.Manifold3.Hyperbolisation.Proofs.TopStage
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.UniversalCover

/-!
# Malnormality along a tower

At the first level, outside the virtually-boundary case, the boundary planes are malnormal.  A cut
that meets the lifts of the cusp part in connected sets leaves malnormal cusp parts, as the lifted
pieces are the universal covers of what is left.

## Main results

* `Manifold3.Hyperbolisation.isMalnormalCusp_setBoundary`: the first level.* `Manifold3.Hyperbolisation.IsMalnormalCusp.of_isBandCut`: the components of a cut.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold Canon
open scoped Manifold ContDiff Pointwise

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E]

/-- **Malnormality at the first level**: a copy of a manifold with boundary tori in which each free
abelian group of rank two is peripheral and that is not virtually boundary. -/
theorem isMalnormalCusp_setBoundary {N : Type} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    [CompactSpace N] [ConnectedSpace N] (hor : Manifold.IsOrientableB (𝓡∂ 3) N)
    (hirr : IsIrreducible N) (htori : HasToroidalBoundary N)
    (hne : (TopManifold.boundary 3 N).Nonempty) (hinj : IsPi1Injective (TopManifold.boundary 3 N))
    (x : N) (hperiph : ∀ H : Subgroup (FundamentalGroup N x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K)
    (hvb : ¬ NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary N) {A : Set E} (e : N ≃ₜ A) :
    IsMalnormalCusp A (setBoundary A) := by
  intro W _ p hp g hg v w hv hw hgv hgw
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  set p' : W → N := e.symm ∘ p
  have hp' : IsUniversalCover p' := ⟨hp.isCoveringMap.homeomorph_comp e.symm,
    e.symm.surjective.comp hp.surjective, hp.simplyConnectedSpace⟩
  set B := Canon.manifoldBoundary 3 N
  have hb : TopManifold.boundary 3 N = B := hM.boundary_eq_other
  have hpre : p ⁻¹' (Subtype.val ⁻¹' setBoundary A) = p' ⁻¹' B := by
    rw [← hb, setBoundary, preimage_image_eq _ Subtype.val_injective,
      ← TopManifold.image_boundary e, e.image_eq_preimage_symm]
    rfl
  rw [hpre] at hgv hgw ⊢
  have hv' : p' v ∈ B := hpre.le (show v ∈ p ⁻¹' (Subtype.val ⁻¹' setBoundary A) from hv)
  have hw' : p' w ∈ B := hpre.le (show w ∈ p ⁻¹' (Subtype.val ⁻¹' setBoundary A) from hw)
  let g' : Canon.deckTransformations p' := ⟨g.1, fun y => congrArg e.symm (g.2 y)⟩
  have hg' : g' ≠ 1 := fun h => hg (Subtype.ext (congrArg Subtype.val h :))
  obtain ⟨w₀, rfl⟩ := hp'.surjective x
  have := hM.toOther.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp'.isCoveringMap.isLocalHomeomorph
  have : LocallyPathConnectedSpace ↥(p' ⁻¹' B) := by
    rw [← hb]
    have := hM.isTopologicalManifold_boundary.locallyPathConnectedSpace
    exact locallyPathConnectedSpace_of_isLocalHomeomorph
      (hp'.isCoveringMap.restrictPreimage (TopManifold.boundary 3 N)).isLocalHomeomorph
  replace hgv : g' • connectedComponentIn (p' ⁻¹' B) v = connectedComponentIn (p' ⁻¹' B) v := hgv
  replace hgw : g' • connectedComponentIn (p' ⁻¹' B) w = connectedComponentIn (p' ⁻¹' B) w := hgw
  rw [hp'.smul_connectedComponentIn_eq_iff (B := B) w₀ _ hv'] at hgv
  rw [hp'.smul_connectedComponentIn_eq_iff (B := B) w₀ _ hw'] at hgw
  have hne1 : hp'.deckLoop w₀ g' ≠ 1 := fun h => hg'
    ((TorusTheorem.deckLoopEquiv hp' w₀).map_eq_one_iff.1 (by
      rwa [TorusTheorem.deckLoopEquiv_apply]))
  rw [hp'.connectedComponentIn_eq_pieceSet (B := B) w₀ hv',
    hp'.connectedComponentIn_eq_pieceSet (B := B) w₀ hw',
    TorusTheorem.eq_of_smul_eq_of_toral hX hvb
      (fun H hH => exists_forall_smul_eq_of_le hb (hperiph H hH)) hne1 hgv hgw]

variable [NormedSpace ℝ E] {A C L P S H : Set E} {A' : Set (E × ℝ)}

/-- **Malnormality is kept by a normal cut.** -/
theorem IsMalnormalCusp.of_isBandCut (hmal : IsMalnormalCusp A C) (h : IsTowerLevel A C L P)
    (hconn : IsConnected A) (hb : IsPolyhedralBand A S H)
    (hmeet : (S ∩ setBoundary A).Nonempty) (hn : IsNormalCut A C L S)
    (hA' : IsBandCut A S A') (x : A') :
    IsMalnormalCusp (connectedComponentIn A' x)
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' C)) := by
  intro Y _ ρ hρ g hg a b ha hb' hga hgb
  have : CompactSpace A :=
    isCompact_iff_compactSpace.1 (GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron)
  have : CompactSpace A' := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron hA'.isCompactPolyhedron)
  have hX := h.isManifold
  have hX' := hA'.isManifold
  have := hX.toOther.locallyPathConnectedSpace
  have := hX'.toOther.locallyPathConnectedSpace
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, p, hp⟩ := hX.toOther.exists_isUniversalCover
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hb.surface_isCompactPolyhedron).isClosed
  obtain ⟨c, hc, hc0, -⟩ := hb.exists_collar
  let D : Canon.TwoSidedCut A :=
    ⟨Subtype.val ⁻¹' S, c, (hSc.preimage continuous_subtype_val).isCompact, hc, hc0⟩
  have hq : IsSplitting hA'.mapsTo.restrict D.surface _ _ := hA'.isSplitting
  have hSconn : IsPreconnected (Subtype.val ⁻¹' S : Set A) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hA'.surface_subset]
    exact hb.isConnected.isPreconnected
  have hS := hb.witness.1.isTopologicalManifold hX
  have hbS : ∀ s : D.surface, (connectedComponent s ∩ boundary 2 D.surface).Nonempty := fun s => by
    obtain ⟨_, hzS, z, hz, rfl⟩ := hmeet
    have := isPreconnected_iff_preconnectedSpace.1 hSconn
    exact ⟨⟨z, hzS⟩, PreconnectedSpace.connectedComponent_eq_univ s ▸ mem_univ _,
      (hb.witness.1.mem_boundary_subtype_iff ⟨z, hzS⟩).2 hz⟩
  have hinj := NormalSurfaces.Haken.Hierarchy.isPi1Injective_of_isWitness hX hb.witness
  -- a lifted piece is the universal cover of the component
  obtain ⟨w, hw⟩ := hp.surjective ⟨(x : E × ℝ).1, hA'.mapsTo x.2⟩
  let z : LiftedCut hA'.mapsTo.restrict p := ⟨(x, w), hw.symm⟩
  obtain ⟨π, hπ, hπq⟩ := hq.isUniversalCover_vertex_preimage hp w hX' hX hS hbS hinj z
  let eU : connectedComponent x ≃ₜ connectedComponentIn A' (x : E × ℝ) :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)
  have := (isOpen_connectedComponent (x := x)).locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isCoveringMap.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_isLocalHomeomorph
    ((eU.symm.isLocalHomeomorph).comp hρ.isCoveringMap.isLocalHomeomorph)
  obtain ⟨e, he⟩ := hρ.exists_homeomorph
    (p' := eU ∘ π) ⟨hπ.isCoveringMap.homeomorph_comp eU, eU.surjective.comp hπ.surjective,
      hπ.simplyConnectedSpace⟩
  have hfst : ∀ y, (ρ y : E × ℝ).1 = (p (e y).1.1.2 : E) := fun y => by
    rw [← he y]
    show ((π (e y) : A') : E × ℝ).1 = _
    rw [hπq]
    exact congrArg Subtype.val (e y).1.2
  let t : Canon.deckTransformations π := ⟨(e.symm.trans g.1).trans e, fun u => eU.injective <| by
    show eU (π (e (g.1 (e.symm u)))) = eU (π u)
    rw [show eU (π (e (g.1 (e.symm u)))) = ρ (g.1 (e.symm u)) from he _, g.2,
      ← he, e.apply_symm_apply]
    rfl⟩
  have ht : t ≠ 1 := fun h1 => hg (Subtype.ext (Homeomorph.ext fun y => e.injective (by
    have := congrArg (fun s : Canon.deckTransformations π => s.1 (e y)) h1
    simpa [t] using this)))
  set K : Set A := Subtype.val ⁻¹' C
  set Q : Set Y := ρ ⁻¹' (Subtype.val ⁻¹'
    (connectedComponentIn A' (x : E × ℝ) ∩ (A' ∩ Prod.fst ⁻¹' C)))
  have hQ : ∀ y, y ∈ Q ↔ p (e y).1.1.2 ∈ K := fun y => by
    refine ⟨fun hy => ?_, fun hy => ⟨(ρ y).2, connectedComponentIn_subset _ _ (ρ y).2, ?_⟩⟩
    · show (p (e y).1.1.2 : E) ∈ C
      rw [← hfst]
      exact hy.2.2
    · show (ρ y : E × ℝ).1 ∈ C
      rw [hfst]
      exact hy
  have himg : ∀ {y}, y ∈ Q → e '' connectedComponentIn Q y =
      connectedComponentIn {u | p u.1.1.2 ∈ K} (e y) := fun {y} hy => by
    rw [e.image_connectedComponentIn hy, show e '' Q = {u | p u.1.1.2 ∈ K} from ?_]
    ext u
    obtain ⟨y, rfl⟩ := e.surjective u
    exact e.injective.mem_set_image.trans (hQ y)
  have hkeep : ∀ {y}, y ∈ Q → g • connectedComponentIn Q y = connectedComponentIn Q y →
      t • connectedComponentIn {u | p u.1.1.2 ∈ K} (e y) =
        connectedComponentIn {u | p u.1.1.2 ∈ K} (e y) := fun {y} hy hgy => by
    rw [← himg hy]
    conv_rhs => rw [← hgy]
    ext u
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨g • s, smul_mem_smul_set hs, (congrArg (e ∘ g.1) (e.symm_apply_apply s)).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨e s, mem_image_of_mem e hs, congrArg (e ∘ g.1) (e.symm_apply_apply s)⟩
  have haQ : a ∈ Q := ha
  have hbQ : b ∈ Q := hb'
  have heq := hq.eq_of_preserved hp w hX' hX (K := K) (hn.once W p hp) (hmal W p hp) z hπ hπq ht
    ((hQ a).1 haQ) ((hQ b).1 hbQ) (hkeep haQ hga) (hkeep hbQ hgb)
  rw [← himg haQ, ← himg hbQ] at heq
  exact e.injective.image_injective heq

end Manifold3.Hyperbolisation

end
