/-
Fundamental cycles of a piece and of the ambient manifold agree up to a sign.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.TopologicalTheories.Rank.Closed.GlueChains
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.LocalClass
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.Squeeze
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# A piece carries the orientation of the manifold around it

A relative fundamental cycle of a manifold agrees, on the interior of a connected piece, with
plus or minus any relative fundamental cycle of the piece.

Route: at one interior point of the piece the two cycles generate, so differ by a unit there, and
by connectedness the difference vanishes at every such point; detection on a compact part of the
interior and squeezing a collar give the chains.

## Main results

* `FarTopology.Rank.exists_agrees`: the sign is a unit.
* `FarTopology.Rank.exists_agrees_one`: some relative fundamental cycle agrees with sign one.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open TopManifold TopManifold.IsRhoInvariant FarTopology.Rho

noncomputable section

namespace FarTopology.Rank

variable {P W : Type} [TopologicalSpace P] [TopologicalSpace W]

/-- The push of the fundamental cycle of a piece has its boundary off the open piece. -/
theorem boundary_push_mem {e : C(P, W)} (he : Function.Injective e) {z' : singularChain P 4}
    (hz' : IsRelativeFundamentalCycle z') :
    singularChainBoundary W 4 (singularChainPush 4 e z') ∈
      singularChainsIn W (e '' (boundary 4 P)ᶜ)ᶜ 3 := by
  rw [singularChainBoundary_singularChainPush]
  refine singularChainPush_mem_singularChainsIn 3 e (S := boundary 4 P) ?_ hz'.1
  rintro p hp ⟨q, hq, hqp⟩
  exact hq (he hqp ▸ hp)

/-- **A piece carries the orientation.** -/
theorem exists_agrees [CompactSpace P] [ConnectedSpace P] (hP : IsTopologicalManifold 4 P)
    (hW : IsTopologicalManifold 4 W) {e : C(P, W)} (he : IsPiece e) {z' : singularChain P 4}
    (hz' : IsRelativeFundamentalCycle z') {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) : ∃ s : ℤ, IsUnit s ∧ Agrees e s z' z := by
  have := hW.2.1
  obtain ⟨hce, hmap, hop⟩ := id he
  set U := e '' (boundary 4 P)ᶜ with hUdef
  have hUW : ∀ x ∈ U, x ∉ boundary 4 W := by
    rintro _ ⟨p, hp, rfl⟩
    exact hmap hp
  have hne : ((boundary 4 P)ᶜ : Set P).Nonempty := by
    have := hP.pathConnectedSpace_manifoldInterior
    obtain ⟨q⟩ := (inferInstance : Nonempty ↥(manifoldInterior 4 P))
    exact ⟨q, fun h => q.2 h⟩
  have hpre : IsPreconnected U := (isPreconnected_compl_boundary hP).image _
    e.continuous.continuousOn
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀U : e p₀ ∈ U := mem_image_of_mem e hp₀
  have hchart : ∀ x ∈ U, ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source :=
    fun x hx => exists_chart_of_notMem_boundary hW (hUW x hx)
  obtain ⟨s, hs0, hs⟩ := GeneratesAt.exists_unit (generatesAt_push hP he hz' hp₀U)
    (generatesAt_of_isRelativeFundamentalCycle hz (hUW _ hp₀U)) (hchart _ hp₀U)
  set d := z - s • singularChainPush 4 e z' with hd
  have hdb : singularChainBoundary W 4 d ∈ singularChainsIn W Uᶜ 3 := by
    rw [hd, map_sub, map_smul]
    exact Submodule.sub_mem _ (singularChainsIn_mono (fun y hy hyU => hUW y hyU hy) _ hz.1)
      (Submodule.smul_mem _ _ (boundary_push_mem hce.injective hz'))
  have hd0 : HomologousRel {e p₀}ᶜ d 0 := by
    simpa [hd, sub_eq_add_neg] using
      hs.add (HomologousRel.refl _ (-(s • singularChainPush 4 e z')))
  have hall : ∀ x ∈ U, HomologousRel {x}ᶜ d 0 := fun x hx =>
    homologousRel_zero_of_isPreconnected hpre hchart hdb hp₀U hd0 hx
  -- detection on a compact part and squeezing
  obtain ⟨H, K, hK, hKU, hH0, hHfix, hH1⟩ := exists_squeeze hP hce hop
  have hdet : IsLocallyDetected 4 K := isLocallyDetected_of_isCompact hK fun x hx => by
    obtain ⟨Φ, hΦ⟩ := exists_chart_of_notMem_boundary hW (hUW x (hKU hx))
    exact exists_homeomorph_euclideanSpace_of_mem_source hΦ
  obtain ⟨w, u, hu, hw⟩ := hdet.2 d (singularChainsIn_mono (compl_subset_compl.2 hKU) _ hdb)
    fun x hx => hall x (hKU hx)
  have hG : HomologousRel Uᶜ (singularChainPush 4 (homotopySlice H 1) d) 0 := by
    refine ⟨singularChainPush 5 (homotopySlice H 1) w,
      singularChainPush 4 (homotopySlice H 1) u,
      singularChainPush_mem_singularChainsIn 4 _ (fun x hx => hH1 x hx) hu, ?_⟩
    rw [singularChainBoundary_singularChainPush]
    show singularChainPush 4 (homotopySlice H 1) (singularChainBoundary W 5 w) = _
    rw [hw, map_sub, map_sub, map_zero]
  have hid : singularChainPush 4 (homotopySlice H 0) d = d := by
    rw [show homotopySlice H 0 = ContinuousMap.id W from ContinuousMap.ext hH0]
    exact Finsupp.mapDomain_id
  obtain ⟨w', u', hu', hw'⟩ : HomologousRel Uᶜ d 0 := by
    refine HomologousRel.trans ⟨prismOperator H 4 d,
      prismOperator H 3 (singularChainBoundary W 4 d),
      prismOperator_mem_singularChainsIn H 3 (fun x hx t => (hHfix t x hx).symm ▸ hx) hdb, ?_⟩ hG
    rw [singularChainBoundary_prismOperator_succ, hid]
  refine ⟨s, hs0, -u', -w', Submodule.neg_mem _ hu', ?_⟩
  have e2 : singularChainPush 4 e z' =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋4⦌)) z' := rfl
  rw [map_neg, hw', ← e2, hd]
  abel

/-- Some relative fundamental cycle of the manifold agrees with sign one with that of the
piece. -/
theorem exists_agrees_one [CompactSpace P] [ConnectedSpace P] (hP : IsTopologicalManifold 4 P)
    (hW : IsTopologicalManifold 4 W) {e : C(P, W)} (he : IsPiece e) {z' : singularChain P 4}
    (hz' : IsRelativeFundamentalCycle z') {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) :
    ∃ z₁ : singularChain W 4, IsRelativeFundamentalCycle z₁ ∧ Agrees e 1 z' z₁ := by
  obtain ⟨s, hs, u, w, hu, hw⟩ := exists_agrees hP hW he hz' hz
  refine ⟨s • z, isRelativeFundamentalCycle_zsmul hz hs, s • u, s • w,
    Submodule.smul_mem _ _ hu, ?_⟩
  rw [hw, smul_add, smul_add, smul_smul, Int.isUnit_mul_self hs, map_smul]

end FarTopology.Rank

end
