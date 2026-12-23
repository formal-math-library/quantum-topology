import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.CrossingLoop

/-!
# Homomorphisms of the group of a link and meridians

A labelling of the arcs that obeys the Wirtinger relations gives a homomorphism with the labels
as values at the meridians, and the meridians generate the group.

## Main results

* `Canon.LinkDiagram.Visits.exists_hom_meridian`
* `Canon.LinkDiagram.Visits.eq_top_of_meridian_mem`
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {x₀ : ↥L.complement}
  (hx₀ : x₀ ∈ L.upperRegion)

/-- A labelling of the arcs that obeys the Wirtinger relations is the image of the meridians
under a homomorphism. -/
theorem exists_hom_meridian {G : Type*} [Group G] {M : Fin L.numComponents → ℝ → G}
    {g : Fin D.numCrossings × Fin 4 → G} (hM : V.IsArcFunction M) (hg : V.HasEndValues M g)
    (hl : D.IsWirtingerLabelling g) :
    ∃ ψ : FundamentalGroup ↥L.complement x₀ →* G,
      ∀ i u, ¬ V.IsUnder i u → ψ (L.meridian hx₀ V.generic i u) = M i u := by
  obtain ⟨ψ, hψ⟩ := V.exists_hom_of_isWirtingerLabelling hM hg hl hx₀
  refine ⟨ψ, fun i u hu => ?_⟩
  obtain ⟨q, hq⟩ := V.exists_onlyUnder hu
  obtain ⟨S, hqS, -, hSp, hSs⟩ := Link.exists_simpleBox V.generic hq (O := univ) univ_mem
  obtain ⟨a, b, ha, hb, hab⟩ := S.isMeridianLoop_meridian hx₀
  rw [← hSp, Link.meridian_eq hx₀ V.generic S hqS hSs]
  exact hψ i S q a b _ hqS hSs ha hb hab

include V in
/-- A subgroup that contains the meridians is everything. -/
theorem eq_top_of_meridian_mem {H : Subgroup (FundamentalGroup ↥L.complement x₀)}
    (hH : ∀ i u, ¬ V.IsUnder i u → L.meridian hx₀ V.generic i u ∈ H) : H = ⊤ := by
  obtain ⟨g, hg⟩ := (V.isArcFunction_meridian hx₀).exists_hasEndValues
  have hmem : ∀ c s, g (c, s) ∈ H := by
    intro c s
    fin_cases s
    · obtain ⟨u, h, h'⟩ := ((hg.before c).and ((V.eventually_not_isUnder _ _).filter_mono
        (nhdsWithin_mono _ fun u hu => ne_of_lt hu))).exists
      exact h ▸ hH _ _ h'
    · exact hg.upper_left c ▸ hH _ _ (by simpa using V.not_isUnder_upper c 0)
    · obtain ⟨u, h, h'⟩ := ((hg.after c).and ((V.eventually_not_isUnder _ _).filter_mono
        (nhdsWithin_mono _ fun u hu => ne_of_gt hu))).exists
      exact h ▸ hH _ _ h'
    · exact hg.upper_right c ▸ hH _ _ (by simpa using V.not_isUnder_upper c 0)
  have : LocallyPathConnectedSpace ↥L.complement :=
    L.isCompact_image.isClosed.isOpen_compl.locallyPathConnectedSpace
  refine top_le_iff.1 ?_
  rw [← closure_edgeLoop_eq_top V.isOpen_chartSet V.exists_mem_chartSet
    L.isPathConnected_upperRegion L.dense_upperRegion hx₀,
    Subgroup.closure_le]
  rintro γ ⟨k, a, b, hγ⟩
  have hR := L.isSimplyConnected_upperRegion
  rcases k with _ | ⟨i, S⟩ | ⟨c, C⟩
  · rw [hγ.eq_one hR hR]
    · exact H.one_mem
    · simpa [chartSet, inter_self] using L.isPathConnected_upperRegion.joinedIn a hγ.left_mem.2 b
        hγ.right_mem.2
  · obtain ⟨p, hp, hs⟩ := S.exists_center
    have hS : S.meridian hx₀ ∈ H := by
      rw [← Link.meridian_eq hx₀ V.generic S hp hs]
      exact hH _ _ (V.not_isUnder_of_onlyUnder (S.onlyUnder hp hs))
    have ha := (S.mem_upperRegion_iff hγ.left_mem.1).1 hγ.left_mem.2
    have hb := (S.mem_upperRegion_iff hγ.right_mem.1).1 hγ.right_mem.2
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · rw [hγ.eq_one hR S.isSimplyConnected
        (S.joinedIn hγ.left_mem.1 hγ.right_mem.1 (mul_pos_of_neg_of_neg ha' hb'))]
      exact H.one_mem
    · rw [Link.SimpleBox.IsMeridianLoop.unique ⟨a, b, ha', hb', hγ⟩
        (S.isMeridianLoop_meridian hx₀)]
      exact hS
    · obtain ⟨δ, hδ⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
        S.isSimplyConnected.isPathConnected hx₀ hγ.right_mem hγ.left_mem
      have h1 : γ * δ = 1 := (hδ.mul hR hγ).unique hR S.isSimplyConnected
        (.refl L.isPathConnected_upperRegion hx₀ hγ.right_mem)
      rw [eq_inv_of_mul_eq_one_left h1, Link.SimpleBox.IsMeridianLoop.unique
        ⟨b, a, hb', ha', hδ⟩ (S.isMeridianLoop_meridian hx₀)]
      exact H.inv_mem hS
    · rw [hγ.eq_one hR S.isSimplyConnected
        (S.joinedIn hγ.left_mem.1 hγ.right_mem.1 (mul_pos ha' hb'))]
      exact H.one_mem
  · exact C.edgeLoop_mem hx₀ hg (H := H) (hmem c) hγ

end Canon.LinkDiagram.Visits
