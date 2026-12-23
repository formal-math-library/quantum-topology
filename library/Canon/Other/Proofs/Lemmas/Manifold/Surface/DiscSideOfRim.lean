import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc

/-!
# The side of its rim on which a disc of a surface lies

If near each point of the rim of a disc of a surface a set and its complement leave preconnected
traces on the surface off the rim, then along the whole rim the disc is the set or its complement.

## Main results

* `Canon.IsDiscMap.exists_side_of_rim`
-/

noncomputable section

open Set Metric Filter Function Topology

namespace Canon.IsDiscMap

variable {N : Type*} [TopologicalSpace N] [T2Space N] {X A : Set N} {g : ℂ → N}

/-- A disc of a surface lies along its rim on one side, if the two sides are read by a set. -/
theorem exists_side_of_rim (hg : IsDiscMap g) (hX : HasPlaneCharts X)
    (hm : MapsTo g (closedBall 0 1) X)
    (hA : ∀ x ∈ g '' sphere 0 1, ∃ V ∈ 𝓝 x,
      IsPreconnected ((V ∩ X ∩ A) \ g '' sphere 0 1) ∧
      IsPreconnected ((V ∩ X ∩ Aᶜ) \ g '' sphere 0 1)) :
    (∀ x ∈ g '' sphere 0 1, ∀ᶠ y in 𝓝 x, y ∈ X → y ∉ g '' sphere 0 1 →
      (y ∈ g '' closedBall 0 1 ↔ y ∈ A)) ∨
    ∀ x ∈ g '' sphere 0 1, ∀ᶠ y in 𝓝 x, y ∈ X → y ∉ g '' sphere 0 1 →
      (y ∈ g '' closedBall 0 1 ↔ y ∉ A) := by
  set rim := g '' sphere 0 1
  set E := g '' closedBall 0 1
  let p : Set N → N → Prop := fun S x =>
    ∀ᶠ y in 𝓝 x, y ∈ X → y ∉ rim → (y ∈ E ↔ y ∈ S)
  -- near each point of the rim there are points inside the disc
  have hin : ∀ x ∈ rim, ∀ V ∈ 𝓝 x, ∃ y ∈ V, y ∈ X ∧ y ∈ E ∧ y ∉ rim := by
    rintro _ ⟨z, hz, rfl⟩ V hV
    obtain ⟨_, hyV, w, hw, rfl⟩ := mem_closure_iff_nhds.1
      (hg.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) V hV
    refine ⟨_, hyV, hm (ball_subset_closedBall hw),
      mem_image_of_mem g (ball_subset_closedBall hw), ?_⟩
    rintro ⟨v, hv, hvw⟩
    rw [hg.injOn (sphere_subset_closedBall hv) (ball_subset_closedBall hw) hvw] at hv
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
  have hboth : ∀ x ∈ rim, ¬ (p A x ∧ p Aᶜ x) := fun x hx ⟨h, h'⟩ => by
    obtain ⟨y, ⟨hy, hy'⟩, hyX, hyE, hyr⟩ := hin x hx _ (inter_mem h h')
    exact (hy' hyX hyr).1 hyE ((hy hyX hyr).1 hyE)
  have hone : ∀ x ∈ rim, p A x ∨ p Aᶜ x := by
    intro x hx
    obtain ⟨V, hV, hVA, hVA'⟩ := hA x hx
    have hsub : ∀ S : Set N, (V ∩ X ∩ S) \ rim ⊆ X := fun S y hy => hy.1.1.2
    have hd : ∀ S : Set N, Disjoint ((V ∩ X ∩ S) \ rim) rim := fun S => disjoint_sdiff_left
    have hball : g '' ball 0 1 ⊆ E := image_mono ball_subset_closedBall
    rcases hg.subset_or_disjoint_of_disjoint_rim hX hm hVA (hsub A) (hd A) with h | h <;>
      rcases hg.subset_or_disjoint_of_disjoint_rim hX hm hVA' (hsub Aᶜ) (hd Aᶜ) with h' | h'
    · -- the disc would be a neighbourhood of a point of its rim
      exfalso
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨G, hG, hGg⟩ := hg.exists_codRestrict hm
      refine hG.notMem_interior hX (mem_sphere_zero_iff_norm.1 hz) (mem_interior_iff_mem_nhds.2 ?_)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((hGg z (sphere_subset_closedBall hz)).symm ▸ hV)] with y hy
      have hyE : (y : N) ∈ E := by
        by_cases hyr : (y : N) ∈ rim
        · exact image_mono sphere_subset_closedBall hyr
        · by_cases hyA : (y : N) ∈ A
          exacts [hball (h ⟨⟨⟨hy, y.2⟩, hyA⟩, hyr⟩), hball (h' ⟨⟨⟨hy, y.2⟩, hyA⟩, hyr⟩)]
      obtain ⟨w, hw, hwy⟩ := hyE
      exact ⟨w, hw, Subtype.ext ((hGg w hw).trans hwy)⟩
    · refine .inl ?_
      filter_upwards [hV] with y hy hyX hyr
      exact ⟨fun hyE => by_contra fun hyA => disjoint_left.1 h' ⟨⟨⟨hy, hyX⟩, hyA⟩, hyr⟩ hyE,
        fun hyA => hball (h ⟨⟨⟨hy, hyX⟩, hyA⟩, hyr⟩)⟩
    · refine .inr ?_
      filter_upwards [hV] with y hy hyX hyr
      exact ⟨fun hyE hyA => disjoint_left.1 h ⟨⟨⟨hy, hyX⟩, hyA⟩, hyr⟩ hyE,
        fun hyA => hball (h' ⟨⟨⟨hy, hyX⟩, hyA⟩, hyr⟩)⟩
    · exfalso
      obtain ⟨y, hy, hyX, hyE, hyr⟩ := hin x hx V hV
      by_cases hyA : y ∈ A
      exacts [disjoint_left.1 h ⟨⟨⟨hy, hyX⟩, hyA⟩, hyr⟩ hyE,
        disjoint_left.1 h' ⟨⟨⟨hy, hyX⟩, hyA⟩, hyr⟩ hyE]
  have hc : IsPreconnected rim :=
    ((isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).image g
      (hg.continuousOn.mono sphere_subset_closedBall)).isPreconnected
  have ho : ∀ S, IsOpen {x | p S x} := fun S => isOpen_setOfPred_eventually_nhds
  by_cases hall : ∀ x ∈ rim, p A x
  · exact .inl hall
  refine .inr fun b hb => by_contra fun hnb => ?_
  obtain ⟨a, ha, hna⟩ : ∃ a, a ∈ rim ∧ ¬ p A a := by
    by_contra h
    exact hall fun x hx => by_contra fun hx' => h ⟨x, hx, hx'⟩
  obtain ⟨x, hx, h, h'⟩ := hc _ _ (ho A) (ho Aᶜ) hone ⟨b, hb, (hone b hb).resolve_right hnb⟩
    ⟨a, ha, (hone a ha).resolve_left hna⟩
  exact hboth x hx ⟨h, h'⟩

end Canon.IsDiscMap

end
