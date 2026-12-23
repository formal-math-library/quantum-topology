/-
The normal surfaces of the tower induction.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Returning
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.LeastComplexity
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.StageCopy
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CrossingInput
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspFrontier
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NoAnnulus
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalDiscRim
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalRim
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalMeasure
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TopLevel
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.Children
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.Corners
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerStrips
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerExists

/-!
# Least surfaces are normal

With cut surfaces measured by `normalMeasure` and discs by the least weight of their copies, a
least disc with essential rim and a least cut surface of a stage have normal copies.

## Main results

* `Manifold3.Hyperbolisation.hasNormalSurfaces_towerInvariant`
-/

noncomputable section

open Set Function Topology
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff Pointwise

namespace Manifold3.Hyperbolisation

/-- A null-homotopic map of the unit sphere extends over the closed unit ball. -/
private theorem exists_extend_closedBall {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] [TopologicalSpace X] {f : C(Metric.sphere (0 : E) 1, X)}
    (hf : f.Nullhomotopic) :
    ∃ G : C(Metric.closedBall (0 : E) 1, X), ∀ p : Metric.sphere (0 : E) 1,
      G ⟨p, Metric.sphere_subset_closedBall p.2⟩ = f p := by
  obtain ⟨x, ⟨H⟩⟩ := hf
  have hn : ∀ (t : unitInterval) (p : Metric.sphere (0 : E) 1),
      ‖(1 - (t : ℝ)) • (p : E)‖ = 1 - (t : ℝ) := fun t p => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
  let q : C(unitInterval × Metric.sphere (0 : E) 1, Metric.closedBall (0 : E) 1) :=
    ⟨fun z => ⟨(1 - (z.1 : ℝ)) • (z.2 : E), mem_closedBall_zero_iff.2
      ((hn z.1 z.2).trans_le (sub_le_self _ z.1.2.1))⟩, by fun_prop⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨y, hy⟩
    have hy' := mem_closedBall_zero_iff.1 hy
    rcases eq_or_ne y 0 with rfl | h0
    · obtain ⟨p, hp⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
        NormedSpace.sphere_nonempty.2 zero_le_one
      exact ⟨(1, ⟨p, hp⟩), Subtype.ext (show (1 - (1 : ℝ)) • p = 0 by simp)⟩
    · have hp : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      refine ⟨(⟨1 - ‖y‖, sub_nonneg.2 hy', sub_le_self _ (norm_nonneg y)⟩, ⟨_, hp⟩),
        Subtype.ext ?_⟩
      show (1 - (1 - ‖y‖)) • ‖y‖⁻¹ • y = y
      rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
  have h1 : ∀ u, H (1, u) = x := fun u => H.apply_one u
  have hfac : Function.FactorsThrough H.toContinuousMap q := by
    rintro ⟨s, u⟩ ⟨t, v⟩ h
    have h' : (1 - (s : ℝ)) • (u : E) = (1 - (t : ℝ)) • (v : E) := congrArg Subtype.val h
    have hts : t = s := Subtype.ext (by
      have := congrArg norm h'
      rw [hn, hn] at this
      linarith)
    rw [hts] at h' ⊢
    by_cases hs : s = 1
    · rw [hs]
      exact (h1 u).trans (h1 v).symm
    · have hne : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.2 fun h => hs (Subtype.ext h.symm)
      have huv : u = v := Subtype.ext (by
        rw [← inv_smul_smul₀ hne (u : E), h', inv_smul_smul₀ hne])
      rw [huv]
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  refine ⟨hq.lift H.toContinuousMap hfac, fun p => ?_⟩
  have h0 : q (0, p) = ⟨p, Metric.sphere_subset_closedBall p.2⟩ :=
    Subtype.ext (show (1 - (0 : ℝ)) • (p : E) = p by simp)
  rw [← h0]
  exact (DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hfac) (0, p)).trans (H.apply_zero p)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A loop of the boundary of a side with injective edge is null-homotopic there if it is in the
side. -/
theorem nullhomotopic_of_hasInjectiveEdge {k : N → ℝ}
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
    (h : Canon.Chartwise.HasInjectiveEdge k)
    (hbd : Canon.manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (γ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Canon.manifoldBoundary 3 {x // 0 ≤ k x}))
    (hγ : ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, {x // 0 ≤ k x})).comp γ).Nullhomotopic) :
    γ.Nullhomotopic := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  obtain ⟨G, hG⟩ := exists_extend_closedBall hγ
  let F : EuclideanSpace ℝ (Fin 2) → N := fun y =>
    if hy : y ∈ Metric.closedBall 0 1 then (G ⟨y, hy⟩ : N)
    else G ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hF : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, F y = G y :=
    fun y => dif_pos y.2
  let e : C({x // k x = 0}, Canon.manifoldBoundary 3 {x // 0 ≤ k x}) :=
    ⟨fun x => ⟨⟨x, x.2.ge⟩, hbd.ge x.2⟩, by fun_prop⟩
  let γ' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // k x = 0}) :=
    ⟨fun p => ⟨(γ p : {x // 0 ≤ k x}), hbd.le (γ p).2⟩, by fun_prop⟩
  have : γ = e.comp γ' := rfl
  rw [this]
  refine (h F γ' ?_ (fun p hp => ?_) fun p => ?_).comp_right e
  · rw [continuousOn_iff_continuous_domRestrict, show Set.domRestrict _ F = fun y => (G y : N) from
      funext hF]
    exact continuous_subtype_val.comp G.continuous
  · rw [show F p = G ⟨p, hp⟩ from dif_pos hp]
    exact (G ⟨p, hp⟩).2
  · exact ((hF ⟨p, Metric.sphere_subset_closedBall p.2⟩).trans
      (congrArg Subtype.val (hG p))).symm

/-- **Least surfaces have normal copies.** -/
theorem hasNormalSurfaces_towerInvariant (oN : Canon.ManifoldOrientation (𝓡 3) N) :
    HasNormalSurfaces towerInvariant N := by
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    fun k d T => normalMeasure d T, fun k d J => copyComplexity d (Subtype.val ⁻¹' J), ?_⟩
  intro k _ _ S D d hk hbk hS hSc hw hval hbdk hinv hsub hleast
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hor : Canon.IsOrientableManifold 3 {x // 0 ≤ k x} :=
    hk.isOrientableManifold (Canon.isOrientableManifold_of_manifoldOrientation oN)
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have hB : TopManifold.boundary 3 {x // 0 ≤ k x} = Canon.manifoldBoundary 3 {x // 0 ≤ k x} :=
    TopManifold.boundary_eq_other_of_chartedSpace
  have hbd : TopManifold.boundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} :=
    hB.trans hbdk
  obtain ⟨hrim, hdisc⟩ : (S ∩ TopManifold.boundary 3 {x // 0 ≤ k x}).Nonempty ∧
      ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 {x // 0 ≤ k x})
        (S ∩ TopManifold.boundary 3 {x // 0 ≤ k x}) := by
    rw [hB]
    rcases hleast with ⟨-, hess, -⟩ | ⟨-, hcut, -⟩
    · rw [← hB] at hess ⊢
      obtain ⟨e, -, he, -⟩ := id hess
      exact ⟨(image_nonempty (f := Subtype.val)).1
        (he ▸ (NormedSpace.sphere_nonempty.2 zero_le_one).image _),
        not_boundsDiscIn_of_isEssentialRim hbd hess⟩
    · exact ⟨hcut.2.2.2.1, hcut.not_boundsDiscIn⟩
  obtain ⟨S', H, hcopy, hmin, -⟩ := exists_leastCopy hor hS.1.isCompact D hw hSc d hsub
  have hA : IsCompact d.carrier :=
    Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.isCompactPolyhedron
  have hC : IsClosed d.cusp :=
    (Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.cusp).isClosed
  have hrim' := hcopy.rim_nonempty hsub hrim
  have hdisc' := hcopy.not_boundsDiscIn hsub hdisc
  have horA := hcopy.isOrientableManifold hor hsub
  obtain ⟨T, hT, hst⟩ : ∃ T : Canon.TwoSidedCut d.carrier, T.surface = Subtype.val ⁻¹' S' ∧
      IsRimStage T (TopManifold.boundary 3 d.carrier) (Subtype.val ⁻¹' d.cusp)
        (Subtype.val ⁻¹' (d.cusp ∩ outerBoundary d.carrier d.cusp))
        (Subtype.val ⁻¹' d.sides) := by
    rcases hleast with ⟨hd, hess, hν⟩ | ⟨hstage, hcut, hμ⟩
    · refine hcopy.exists_rimStage_disc oN hk hbd hsub hd hdisc hmin fun e he hne => ?_
      have := hν e he hne
      dsimp only at this
      rwa [preimage_image_eq _ Subtype.val_injective] at this
    · have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hstage.isConnected
      obtain ⟨o⟩ := Canon.Chartwise.nonempty_orientation_side oN hval hinv
      exact hcopy.exists_rimStage hsub hmin hcut (hasReturningArcs_of_least
        (_root_.Manifold.Orientation.ofOther o) hcut
        (nullhomotopic_of_hasInjectiveEdge hstage.hasInjectiveEdge hbdk) fun U hU hUT =>
          surfaceComplexity_le_of_normalMeasure_le hcut hUT (hμ U hU))
  obtain ⟨hfront, honce, hspan⟩ := hst.rim_normal d.level.isManifold hcopy.isConnected_carrier hT
    d.level.cusp_subset
  have hrimmed : ∀ e : C(Circle, TopManifold.boundary 3 d.carrier), IsEmbedding e →
      (∀ u, (e u : d.E) ∈ S') → ¬ e.Nullhomotopic := fun e he heS =>
    hst.rimmed.essential e he fun u => hT.ge (heS u)
  have hn : IsNormalCut d.carrier d.cusp d.sides S' :=
    { rim_frontier := hfront
      once := honce
      span := hspan
      noAnnulus := by
        intro W _ p hp g hg e v he hv hgS hgC
        rcases hleast with ⟨hd, -, -⟩ | ⟨hstage, hcut, hμ⟩
        · obtain ⟨ψ⟩ := hcopy.nonempty_disc hsub hd
          have := (convex_closedBall (0 : ℂ) 1).contractibleSpace
            (Metric.nonempty_closedBall.2 zero_le_one)
          have : ContractibleSpace (Subtype.val ⁻¹' S' : Set d.carrier) :=
            ψ.toHomotopyEquiv.contractibleSpace
          have : LocallyPathConnectedSpace (Subtype.val ⁻¹' S' : Set d.carrier) :=
            hcopy.band.witness.2.2.2.1.toOther.locallyPathConnectedSpace
          exact absurd (eq_one_of_smul_disc hp (S := Subtype.val ⁻¹' S') he hgS) hg
        · exact hcopy.noAnnulus oN hstage hval hbdk hinv hmin hcut hμ hfront honce
            (fun W _ p hp w hw =>
              (d.property.1.rim_arc d.level hcopy.band hfront hspan hrimmed W p hp w hw).1)
            W p hp g hg e v he hv hgS hgC
      rim_arc := d.property.1.rim_arc d.level hcopy.band hfront hspan hrimmed
      crossing := d.property.1.crossing d.level hcopy.band hfront hspan hrimmed honce
      outside_connected := d.property.1.outside_connected d.level
      cusp_sides := fun W _ p hp => d.property.1.cusp_sides d.level W p hp
      strips := d.property.1.strips d.level hcopy.band hfront honce hspan hrimmed
      hyperbolic := exists_hyperbolicPoints_of_malnormal d.level horA hcopy.band hrim'
        d.property.1.injective d.property.2 honce hdisc'
      noProduct := by
        intro W _ p hp e v _ hv hmeet
        rcases hleast with ⟨hd, -, -⟩ | ⟨hstage, hcut, hμ⟩
        · exact .inr <| noProduct_of_rim_leaves hA d.level.isManifold hcopy.isConnected_carrier
            hcopy.band hC (hcopy.disc_not_rim_subset hsub hd hdisc) p hp e v hv hmeet
        have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hstage.isConnected
        obtain ⟨g, hg⟩ := hcopy.exists_homeomorph
        have huniv : connectedComponent d.point = univ :=
          PreconnectedSpace.connectedComponent_eq_univ _
        let g' : {x // 0 ≤ k x} ≃ₜ d.carrier :=
          ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr huniv.symm)).trans g
        have hg' : g' '' S = Subtype.val ⁻¹' S' := by
          rw [← hg]
          exact Subset.antisymm (image_subset_iff.2 fun z hz => ⟨⟨z, hsub hz⟩, hz, rfl⟩)
            (image_subset_iff.2 fun z hz => ⟨z.1, hz, rfl⟩)
        refine noProduct_of_normalSurface hcopy.band hC g' D hg' (.inr ⟨hcut, fun hsub' => ?_⟩)
          p hp e v hv hmeet
        obtain ⟨hX, hT, -⟩ := isTopCutSurface_of_normalMeasure_le oN hstage d hcut hμ hsub'
        refine ⟨hor, ?_, hT, hcopy.exists_eulerChar_neg hor hsub hrim hdisc honce
          (inter_subset_right.trans hsub')⟩
        exact hasToroidalBoundary_of_forall_component
          (TopManifold.IsTopologicalManifold.ofOther hor.1) fun x hx => by
            rw [hB] at hx ⊢
            exact hX.nonempty_torus x hx }
  exact hcopy.hasNormalCopy hsub hrim hn fun A' hA' x => isTowerShape_child d.level d.property.1
    hcopy.isConnected_carrier hcopy.band hn hcopy.transverse_sides.1
    (disjoint_corners d.level d.property.1 hcopy.band hcopy.transverse_sides) hA' x

end Manifold3.Hyperbolisation

end
