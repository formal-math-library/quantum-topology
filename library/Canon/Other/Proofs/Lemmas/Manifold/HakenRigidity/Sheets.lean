import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Region
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Analysis.Complex.Tietze

/-!
# The sheets over an incompressible surface

Over a collared surface that is π₁-injective each piece is a simply connected surface in the
universal cover; with an infinite stabiliser it is not compact, so it is a plane and maps into it
extend from closed sets.

## Main results

* `Canon.TwoSidedCut.simplyConnectedSpace_pieceSet`
* `Canon.TwoSidedCut.tietzeExtension_pieceSet`
-/

noncomputable section

open Set Topology Filter
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval

namespace Canon.TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W)

/-- A piece over a π₁-injective surface is simply connected. -/
theorem simplyConnectedSpace_pieceSet (hinj : IsPi1Injective C.surface)
    (e : Piece (p w₀) C.surface) : SimplyConnectedSpace (hp.pieceSet w₀ e) := by
  have := hp.simplyConnectedSpace
  have hq : IsCoveringMap (C.surface.restrictPreimage p) :=
    hp.isCoveringMap.restrictPreimage C.surface
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 (hp.isPathConnected_pieceSet w₀ e), fun a γ => ?_⟩
  let j : C(hp.pieceSet w₀ e, p ⁻¹' C.surface) :=
    ⟨fun z => ⟨z.1, z.2.1⟩, by fun_prop⟩
  let η := (γ.map j.continuous).map hq.continuous
  -- the loop below dies in the surface
  have hη : η.Homotopic (Path.refl _) := by
    have h1 := (SimplyConnectedSpace.paths_homotopic (γ.map continuous_subtype_val)
      (Path.refl (a : W))).map ⟨p, hp.isCoveringMap.continuous⟩
    refine Path.Homotopic.Quotient.eq.1 (hinj (C.surface.restrictPreimage p (j a))
      (a₁ := FundamentalGroup.fromPath (qmk η))
      (a₂ := FundamentalGroup.fromPath (qmk (Path.refl _))) ?_)
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h1)
  -- so it dies over the surface
  obtain ⟨H⟩ : (γ.map j.continuous).Homotopic (Path.refl (j a)) :=
    (hq.homotopicRel_iff_comp ⟨0, .inl rfl, by simp⟩).2 hη
  have hH : ∀ z, (H z : W) ∈ hp.pieceSet w₀ e := fun z => by
    refine ⟨(H z).2, (a.2.2.symm.trans ((hp.pieceAt_eq_iff w₀ a.2.1 (H z).2).2 ?_)).symm⟩
    let Γ : Path ((0, 0) : I × I) z :=
      { toFun := fun t => (t * z.1, t * z.2)
        source' := by simp
        target' := by simp }
    refine ⟨((Γ.map H.continuous).map continuous_subtype_val).cast ?_ rfl, fun t => (H _).2⟩
    simp [j]
  refine ⟨{ toFun := fun z => ⟨H z, hH z⟩
            continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
            map_zero_left := fun t => Subtype.ext (by simp [j])
            map_one_left := fun t => Subtype.ext (by simp [j])
            prop' := fun t s hs => Subtype.ext ?_ }⟩
  have h : (H (t, s) : p ⁻¹' C.surface) = j (γ s) := H.prop' t s hs
  exact (congrArg Subtype.val h :)

variable [T2Space M]

omit [T2Space M] in
/-- The restriction of the cover to a piece is a local homeomorphism onto the surface. -/
theorem isLocalHomeomorph_pieceSet [LocallyPathConnectedSpace W] (e : Piece (p w₀) C.surface) :
    IsLocalHomeomorph fun z : hp.pieceSet w₀ e => (⟨p z, z.2.1⟩ : C.surface) := by
  have h := (hp.isCoveringMap.restrictPreimage C.surface).isLocalHomeomorph
  let j : hp.pieceSet w₀ e → p ⁻¹' C.surface := fun z => ⟨z.1, z.2.1⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.inclusion (fun z hz => hz.1), ?_⟩
    have hr : range j = Subtype.val ⁻¹' C.slab hp w₀ e := by
      ext ⟨z, hz⟩
      refine ⟨?_, fun ⟨_, h⟩ => ⟨⟨z, hz, (C.edgeOver_of_mem hp w₀ hz).symm.trans h⟩, rfl⟩⟩
      rintro ⟨⟨z', hz', he⟩, h⟩
      cases congrArg Subtype.val h
      exact ⟨C.surface_subset_range hz, (C.edgeOver_of_mem hp w₀ hz).trans he⟩
    rw [hr]
    exact (C.isOpen_slab hp w₀ e).preimage continuous_subtype_val
  exact h.comp hj.isLocalHomeomorph

omit [T2Space M] in
/-- A piece over a surface without boundary has charts in the plane. -/
theorem hasPlaneCharts_pieceSet [LocallyPathConnectedSpace W]
    (hS : manifoldInterior 2 C.surface = univ) (e : Piece (p w₀) C.surface) :
    HasPlaneCharts (hp.pieceSet w₀ e) := fun z => by
  obtain ⟨φ, hz, -⟩ := C.isLocalHomeomorph_pieceSet hp w₀ e z
  obtain ⟨c, hc⟩ := hasPlaneCharts_of_manifoldInterior_eq_univ hS (φ z)
  exact ⟨φ.trans c, hz, hc⟩

/-- A piece with infinite stabiliser is not compact. -/
theorem not_compactSpace_pieceSet [LocallyPathConnectedSpace W] (e : Piece (p w₀) C.surface)
    [Infinite (MulAction.stabilizer (FundamentalGroup M (p w₀)) e)] :
    ¬ CompactSpace (hp.pieceSet w₀ e) := fun hc => by
  have := hp.simplyConnectedSpace
  obtain ⟨w, hw⟩ := (hp.isPathConnected_pieceSet w₀ e).nonempty
  choose δ hδ using hp.deckLoop_surjective w₀
  have hmem : ∀ g : MulAction.stabilizer (FundamentalGroup M (p w₀)) e,
      δ g.1 • w ∈ hp.pieceSet w₀ e ∩ p ⁻¹' {p w} := fun g => by
    refine ⟨⟨((δ g.1).2 w).symm ▸ hw.1, ?_⟩, (δ g.1).2 w⟩
    rw [hp.pieceAt_deck w₀ _ w hw.1, hδ, hw.2]
    exact g.2
  have hinj : Function.Injective fun g : MulAction.stabilizer (FundamentalGroup M (p w₀)) e =>
      (δ g.1 • w) := fun g g' h => by
    have hd : δ g.1 = δ g'.1 := by
      have := (isQuotientCoveringMap_deckTransformations hp.isCoveringMap hp.surjective
        ).isCancelSMul
      exact IsCancelSMul.right_cancel _ _ _ h
    exact Subtype.ext (by rw [← hδ g.1, hd, hδ])
  refine (Set.infinite_range_of_injective hinj).mono (range_subset_iff.2 hmem) ?_
  have hK : IsCompact (hp.pieceSet w₀ e ∩ p ⁻¹' {p w}) :=
    (isCompact_iff_compactSpace.2 hc).inter_right
      (isClosed_singleton.preimage hp.isCoveringMap.continuous)
  have : DiscreteTopology (p ⁻¹' {p w}) :=
    (hp.isCoveringMap (p w)).1
  exact hK.finite ((isDiscrete_iff_discreteTopology.2 this).mono inter_subset_right)

/-- Maps into a piece with infinite stabiliser over an incompressible closed surface extend from
closed sets. -/
theorem tietzeExtension_pieceSet [LocallyPathConnectedSpace W] [T2Space W] [LocallyCompactSpace W]
    [SecondCountableTopology W] (hS : manifoldInterior 2 C.surface = univ)
    (hinj : IsPi1Injective C.surface) (e : Piece (p w₀) C.surface)
    [Infinite (MulAction.stabilizer (FundamentalGroup M (p w₀)) e)] :
    TietzeExtension.{u} (hp.pieceSet w₀ e) := by
  have := C.simplyConnectedSpace_pieceSet hp w₀ hinj e
  have : SigmaCompactSpace (hp.pieceSet w₀ e) :=
    (C.isClosed_pieceSet hp w₀ e).isClosedEmbedding_subtypeVal.sigmaCompactSpace
  obtain ⟨φ⟩ := (C.hasPlaneCharts_pieceSet hp w₀ hS e).nonempty_homeomorph_complex
    (C.not_compactSpace_pieceSet hp w₀ e)
  exact TietzeExtension.of_homeo φ.symm

end Canon.TwoSidedCut

end
