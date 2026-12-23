/-
The covers of the discs by a curve that follows a branched cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Follows
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Proper

/-!
# The covers over the discs

On a curve following a cover, the part of a piece with its collars that lies over the disc of
radius `2‖r‖` about the value at the centres is a double cover when the piece has two sites and a
coordinate disc when it has one; the part of a critical disc over the disc of radius `4‖r‖²` is a
double cover with a critical point.  The critical values are near the centres.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.IsPiece.exists_pair_cover`
* `StableMappingClass.Moduli.CoverDiscs.IsPiece.exists_chart`
* `StableMappingClass.Moduli.CoverDiscs.Follows.exists_crit_cover`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {R η : ℝ} {D : StableNodalCurve g n}
  {h : C.carrier → D.carrier} {G : D.carrier → ℂ} {q : P → D.carrier}
  {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier} {U : Set C.carrier}
  {Φ : C.carrier → D.carrier}

variable (F) in
/-- The lift of the ring `2η < ‖z‖ < 2` of a disc. -/
def liftRing (η : ℝ) (Φ : C.carrier → D.carrier) (s : Cut F.crit C.nodes ⊕ Fin n) :
    Set D.carrier :=
  Φ '' ((F.coord s).symm '' (ball 0 2 \ closedBall 0 (2 * η)))

namespace Follows

variable (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- The ring lies where the lift is defined. -/
theorem ring_subset (s : Cut F.crit C.nodes ⊕ Fin n) :
    (F.coord s).symm '' (ball 0 2 \ closedBall 0 (2 * η)) ⊆ U := by
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  rw [mem_ball_zero_iff] at hz
  rw [mem_closedBall_zero_iff, not_le] at hz'
  exact hF.subset (hF.symm_mem_outside (by linarith [hF.forms.two_lt]) (by linarith [hF.pos]))

/-- The lift of the ring is open. -/
theorem isOpen_liftRing (s : Cut F.crit C.nodes ⊕ Fin n) : IsOpen (F.liftRing η Φ s) :=
  RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
    (F.isOpen_image_symm s (isOpen_ball.sdiff isClosed_closedBall)
      (sdiff_subset.trans ball_subset_closedBall))
    (hF.mdifferentiableOn.mono (hF.ring_subset s)) (hF.injOn.mono (hF.ring_subset s))

/-- Rings of different discs have disjoint lifts. -/
theorem disjoint_liftRing {s s' : Cut F.crit C.nodes ⊕ Fin n} (hne : s ≠ s') :
    Disjoint (F.liftRing η Φ s) (F.liftRing η Φ s') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  obtain rfl := hF.injOn (hF.ring_subset _ hx') (hF.ring_subset _ hx) he
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', hz', he'⟩ := hx'
  exact hne
    (F.eq_of_symm_eq (mem_ball_zero_iff.1 hz'.1).le (mem_ball_zero_iff.1 hz.1).le he').1.symm

/-- Over the ring of a branch or mark `G` is a bijection onto the ring of values. -/
theorem bijOn_liftRing (s : (Fin C.nodes × Bool) ⊕ Fin n) {a : ℂ} (ha : f (F.siteCentre s) = a) :
    BijOn G (F.liftRing η Φ (Sum.map Sum.inr id s))
      (ball a (2 * ‖r‖) \ closedBall a (2 * η * ‖r‖)) := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  set s' := Sum.map Sum.inr id s
  have hval : ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η),
      G (Φ ((F.coord s').symm z)) = a + r * z := fun z hz => by
    rw [hF.apply_symm ((mem_ball_zero_iff.1 hz.1).le.trans hF.forms.two_lt.le)
      (hF.ring_subset s' (mem_image_of_mem _ hz)), normalForm_site,
      show f (F.center s') = a from ha]
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hval z hz, Set.mem_sdiff, mem_ball_iff_norm, mem_closedBall_iff_norm, add_sub_cancel_left,
      norm_mul, not_le]
    obtain ⟨hz, hz'⟩ := hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff, not_le] at hz'
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨z', hz', rfl⟩, rfl⟩ he
    rw [hval z hz, hval z' hz'] at he
    rw [mul_left_cancel₀ hF.scale_ne_zero (add_left_cancel he)]
  · rw [Set.mem_sdiff, mem_ball_iff_norm, mem_closedBall_iff_norm, not_le] at hv
    have hz : (v - a) / r ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η) := by
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, norm_div,
        div_lt_iff₀ hr, lt_div_iff₀ hr]
      exact hv
    refine ⟨_, mem_image_of_mem Φ (mem_image_of_mem _ hz), ?_⟩
    rw [hval _ hz, mul_div_cancel₀ _ hF.scale_ne_zero, add_sub_cancel]

/-- The point at coordinate `z` of a disc with `‖z‖ = 1` is in the ring. -/
theorem mem_ring_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η) := by
  rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hz]
  exact ⟨one_lt_two, by linarith [hF.small]⟩

end Follows

namespace IsPiece

variable {σ : Set ((Fin C.nodes × Bool) ⊕ Fin n)} {a : ℂ} {M O : Set D.carrier}
  (hF : F.Follows f P r R η D h G q neck cap U Φ) (hM : F.IsPiece f η D h σ a M O)
include hF hM

omit hM in
/-- The lift of the ring of a site of the piece lies in its region. -/
theorem liftRing_subset {s : (Fin C.nodes × Bool) ⊕ Fin n} (hs : s ∈ σ) :
    F.liftRing η Φ (Sum.map Sum.inr id s) ⊆ F.region R η h σ M := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨v, hv, hv', -, hΦ⟩ := hF.exists_apply_eq (s := Sum.map Sum.inr id s)
    (mem_ball_zero_iff.1 hz.1).le (le_of_lt (not_le.1 fun hle => hz.2
      (mem_closedBall_zero_iff.2 hle)))
  exact Or.inr (mem_iUnion₂.2 ⟨s, hs, _, ⟨v, ⟨mem_closedBall_zero_iff.2 hv'.le,
    fun hlt => hv.not_gt (mem_ball_zero_iff.1 hlt)⟩, rfl⟩, hΦ.symm⟩)

/-- On the region `G` is nowhere constant near a point over the disc of values. -/
theorem not_eventually_eq {y : D.carrier} (hy : y ∈ F.region R η h σ M)
    (hv : G y ∈ closedBall a (2 * ‖r‖)) : ¬∀ᶠ y' in 𝓝 y, G y' = G y := fun hev => by
  obtain ⟨s, hs⟩ := hM.nonempty
  have h0 : 0 ≤ (2 + R) / 2 := by linarith [hF.forms.two_lt]
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).2 h0
  rw [mem_sphere_zero_iff_norm] at hz
  have hmem : h ((F.siteCoord s).symm z) ∈ F.region R η h σ M :=
    Or.inr (mem_iUnion₂.2 ⟨s, hs, _, ⟨z, ⟨mem_closedBall_zero_iff.2 hz.le, fun hlt => by
      rw [mem_ball_zero_iff, hz] at hlt
      linarith [hF.radii.1, hF.radii.2.2]⟩, rfl⟩, rfl⟩)
  have hG := (eventually_eq_of_isPreconnected Follows.isOpen_compl_range hF.polar.1
    (disjoint_left.1 (hM.region_disjoint_range hF)) (hM.isPreconnected_region hF) hy hev
      hmem).self_of_nhds
  have h1 := hM.lt_norm_sub_of_sphere hF hs hz
  rw [hG] at h1
  exact h1.not_ge (mem_closedBall_iff_norm.1 hv)

/-- The region is in the set where `G` is holomorphic. -/
theorem region_subset : F.region R η h σ M ⊆ (range q)ᶜ :=
  disjoint_left.1 (hM.region_disjoint_range hF)

/-- **The cover over a piece with two sites**: it has an even number of critical points, with
values near the centres, and one when the piece is connected to both rims. -/
theorem exists_pair_cover {s : Bool → (Fin C.nodes × Bool) ⊕ Fin n}
    (hinj : Injective s) (hσ : σ = range s) :
    ∃ Q : Finset D.carrier, Necks.IsFiniteCover G (F.region R η h σ M ∩ G ⁻¹' ball a (2 * ‖r‖))
      (ball a (2 * ‖r‖)) Q 2 ∧ Even Q.card ∧ (∀ y ∈ Q, ‖G y - a‖ < 3 * η * ‖r‖) ∧
      Q.Nonempty := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hη := hF.pos
  have hmem : ∀ b, s b ∈ σ := fun b => hσ ▸ mem_range_self b
  have hctr : ∀ b, f (F.siteCentre (s b)) = a := fun b => hM.centre_eq _ (hmem b)
  obtain ⟨Q, hQ, heven, hval, hne⟩ := Necks.exists_neck_cover (m := a) (ρ := 2 * ‖r‖)
    Follows.isOpen_compl_range hF.polar.1 (hM.isCompact_region hF) (hM.region_subset hF)
    (hM.frontier_region_subset hF) (fun y hy hv => hM.not_eventually_eq hF hy hv)
    (r₁ := 2 * η * ‖r‖) (r := 3 * η * ‖r‖) (by positivity) (by nlinarith)
    (by nlinarith [hF.small]) (C := fun b => F.liftRing η Φ (Sum.map Sum.inr id (s b)))
    (fun b => hF.isOpen_liftRing _) (fun b => liftRing_subset hF (hmem b))
    (hF.disjoint_liftRing fun he => Bool.false_ne_true (hinj (F.siteIndex_injective he)))
    (fun b => hF.bijOn_liftRing (s b) (hctr b)) (fun y hy hnot => by
      rcases hM.mem_region_cases hF hy with ⟨t, ht, z, hz, hz', rfl⟩ | h1 | h1
      · obtain ⟨b, rfl⟩ := hσ.subset ht
        exact absurd (mem_image_of_mem Φ (mem_image_of_mem _
          (show z ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η) from
            ⟨mem_ball_zero_iff.2 hz', by simpa using hz⟩))) (hnot b)
      · exact Or.inl (mem_ball_iff_norm.2 (h1.trans_lt (by nlinarith)))
      · exact Or.inr (by rwa [dist_eq_norm]))
  refine ⟨Q, hQ, heven, fun y hy => mem_ball_iff_norm.1 (hval y hy), hne ?_⟩
  -- the piece with its collars up to radius one joins the rings
  set T : Bool → Set D.carrier := fun b =>
    h '' ((F.siteCoord (s b)).symm '' (closedBall 0 1 \ ball 0 η))
  have hη1 : η ≤ 1 := by linarith [hF.small]
  have hsub1 : closedBall (0 : ℂ) 1 \ ball 0 η ⊆ closedBall 0 ((2 + R) / 2) \ ball 0 η :=
    sdiff_subset_sdiff_left (closedBall_subset_closedBall (by linarith [hF.forms.two_lt]))
  have hTc : ∀ b, IsPreconnected (T b) := fun b =>
    ((isPreconnected_closedRing hη 1).image _ ((F.siteCoord (s b)).continuousOn_symm.mono
      (sdiff_subset.trans ((closedBall_subset_closedBall (by linarith [hF.forms.two_lt])).trans
        (hF.forms.subset_target _))))).image _ (hF.continuousOn.mono ((image_mono hsub1).trans
          ((collar_subset_core hF _).trans (core_antitone (by linarith)))))
  have hηmem : (η : ℂ) ∈ closedBall (0 : ℂ) 1 \ ball 0 η := by
    simp [abs_of_pos hη, hη1]
  have hpt : ∀ b, h ((F.siteCoord (s b)).symm η) ∈ M ∩ T b := fun b =>
    ⟨hM.rim_subset _ (hmem b) ⟨_, ⟨(η : ℂ), by simp [abs_of_pos hη], rfl⟩, rfl⟩,
      mem_image_of_mem _ (mem_image_of_mem _ hηmem)⟩
  refine ⟨T false ∪ M ∪ T true, ((hTc false).union' ⟨_, (hpt false).symm⟩ hM.isPreconnected).union'
    ⟨h ((F.siteCoord (s true)).symm η), Or.inr (hpt true).1, (hpt true).2⟩ (hTc true), ?_,
      fun b => ?_⟩
  · have hTsub : ∀ b, T b ⊆ F.region R η h σ M ∩ G ⁻¹' ball a (2 * ‖r‖) := by
      rintro b _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨s b, hmem b, _, ⟨z, hsub1 hz, rfl⟩, rfl⟩), ?_⟩
      have hz1 := mem_closedBall_zero_iff.1 hz.1
      obtain ⟨u, hu, hd, huU, hΦ⟩ := hF.exists_lift_eq (s := Sum.map Sum.inr id (s b))
        (by linarith [hF.forms.two_lt] : ‖z‖ ≤ (2 + R) / 2)
        (not_lt.1 fun hlt => hz.2 (mem_ball_zero_iff.2 hlt))
      rw [mem_preimage, mem_ball_iff_norm]
      change ‖G (h ((F.coord (Sum.map Sum.inr id (s b))).symm z)) - a‖ < _
      rw [← hΦ, hF.apply_symm hu.le huU, normalForm_site,
        show f (F.center (Sum.map Sum.inr id (s b))) = a from hctr b, add_sub_cancel_left,
        norm_mul]
      have := norm_sub_norm_le u z
      nlinarith [hF.small]
    refine union_subset (union_subset (hTsub false) fun y hy => ⟨Or.inl hy, ?_⟩) (hTsub true)
    rw [mem_preimage, mem_ball_iff_norm]
    exact (hM.norm_sub_le hF hy).trans_lt (by nlinarith [hF.small])
  · obtain ⟨u, hu, hd, huU, hΦ⟩ := hF.exists_lift_eq (s := Sum.map Sum.inr id (s b)) (z := 1)
      (by rw [norm_one]; linarith [hF.forms.two_lt]) (by rw [norm_one]; exact hη1)
    have hu1 := norm_sub_norm_le u 1
    have hu2 := norm_sub_norm_le 1 u
    rw [norm_sub_rev 1 u] at hu2
    rw [norm_one] at hu1 hu2
    refine ⟨h ((F.siteCoord (s b)).symm 1), ?_, ?_⟩
    · have : h ((F.siteCoord (s b)).symm 1) ∈ T b :=
        mem_image_of_mem _ (mem_image_of_mem _ ⟨by simp, by simpa using hη1⟩)
      cases b
      exacts [Or.inl (Or.inl this), Or.inr this]
    · refine ⟨_, mem_image_of_mem _ ⟨?_, ?_⟩, hΦ⟩
      · rw [mem_ball_zero_iff]
        linarith [hF.small]
      · rw [mem_closedBall_zero_iff, not_le]
        linarith [hF.small]

/-- **The cover over a piece with one site** is a coordinate disc. -/
theorem exists_chart {s : (Fin C.nodes × Bool) ⊕ Fin n} (hσ : σ = {s}) :
    ∃ e : OpenPartialHomeomorph D.carrier ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier ∧
      e.source = F.region R η h σ M ∩ G ⁻¹' ball a (2 * ‖r‖) ∧ e.target = ball a (2 * ‖r‖) ∧
      ∀ y, e y = G y := by
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hs : s ∈ σ := hσ ▸ mem_singleton s
  have ha := hM.centre_eq s hs
  set C₀ := F.liftRing η Φ (Sum.map Sum.inr id s)
  have hbij := hF.bijOn_liftRing s ha
  have hv : a + r ∈ ball a (2 * ‖r‖) \ closedBall a (2 * η * ‖r‖) := by
    rw [Set.mem_sdiff, mem_ball_iff_norm, mem_closedBall_iff_norm, add_sub_cancel_left, not_le]
    exact ⟨by linarith, by nlinarith [hF.small]⟩
  have hfib : ∀ y ∈ F.region R η h σ M, G y = a + r → y ∈ C₀ := fun y hy hyv => by
    rcases hM.mem_region_cases hF hy with ⟨t, ht, z, hz, hz', rfl⟩ | h1 | h1
    · obtain rfl : t = s := by rwa [hσ, mem_singleton_iff] at ht
      exact mem_image_of_mem Φ (mem_image_of_mem _
        ⟨mem_ball_zero_iff.2 hz', by simpa using hz⟩)
    · rw [hyv, add_sub_cancel_left] at h1
      nlinarith [hF.small]
    · rw [hyv, add_sub_cancel_left] at h1
      linarith
  obtain ⟨Q, hQ⟩ := Necks.exists_isFiniteCover Follows.isOpen_compl_range hF.polar.1
    (hM.isCompact_region hF) (hM.region_subset hF) (hM.frontier_region_subset hF)
    (fun y hy hv => hM.not_eventually_eq hF hy hv) hv.1
    fun y hy => ⟨C₀, (hF.isOpen_liftRing _).mem_nhds (hfib y hy.1 hy.2), hbij.injOn⟩
  obtain ⟨c, hc, hcv⟩ := hbij.surjOn hv
  have hsing : F.region R η h σ M ∩ G ⁻¹' {a + r} = {c} :=
    Subset.antisymm (fun y hy => hbij.injOn (hfib y hy.1 hy.2) hc (hy.2.trans hcv.symm))
      (singleton_subset_iff.2 ⟨liftRing_subset hF hs hc, hcv⟩)
  rw [hsing, ncard_singleton] at hQ
  exact hQ.exists_chart_of_degree_one isOpen_ball (convex_ball _ _)

end IsPiece

namespace Follows

variable (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- A point of a critical disc in the middle radius is in the core. -/
theorem crit_disc_subset_core (j : Fin F.crit) :
    F.disc (.inl (.inl j)) ((2 + R) / 2) ⊆ Moduli.core F.siteCoord η := by
  rintro _ ⟨z, hz, rfl⟩
  refine hF.symm_mem_core ((mem_closedBall_zero_iff.1 hz).trans hF.radii.2.1.le) le_rfl
    fun s' he => ?_
  rcases s' with p | i <;> simp at he

/-- The frontier of the image of a critical disc is the image of its circle. -/
theorem frontier_crit_disc_subset (j : Fin F.crit) :
    frontier (h '' F.disc (.inl (.inl j)) ((2 + R) / 2)) ⊆
      h '' ((F.coord (.inl (.inl j))).symm '' sphere 0 ((2 + R) / 2)) := by
  obtain ⟨hR1, hR2, hη2⟩ := hF.radii
  have hη := hF.pos
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith)
  have hd := hF.crit_disc_subset_core j
  set B : Set C.carrier :=
    Moduli.core F.siteCoord η \ F.openDisc (.inl (.inl j)) ((2 + R) / 2)
  have hB : IsCompact B := hF.isCompact_core.diff (hF.forms.isOpen_openDisc _ hR2.le)
  have hrest : IsClosed (h '' B ∪ ((⋃ k, neck k) ∪ ⋃ i, cap i)) :=
    ((hB.image_of_continuousOn
      (hF.continuousOn.mono (sdiff_subset.trans hmono))).isClosed).union
      ((isClosed_iUnion_of_finite fun k => by
        rcases hF.isNeck k with ⟨c, -, he, -⟩ | ⟨p₁, p₂, A₁, A₂, -, -, he, ⟨c₁, -, he₁, -⟩,
          ⟨c₂, -, he₂, -⟩⟩
        · exact he ▸ (isCompact_range c.continuous).isClosed
        · have : CompactSpace (closedBall (0 : ℂ) 1) :=
            isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
          exact he ▸ (he₁ ▸ (isCompact_range c₁.continuous).isClosed).union
            (he₂ ▸ (isCompact_range c₂.continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun i => by
        obtain ⟨c, -, he, -⟩ := hF.isCap i
        have : CompactSpace (closedBall (0 : ℂ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
        exact he ▸ (isCompact_range c.continuous).isClosed))
  have hN : IsClosed (h '' F.disc (.inl (.inl j)) ((2 + R) / 2)) :=
    ((hF.forms.isCompact_disc _ hR2.le).image_of_continuousOn
      (hF.continuousOn.mono (hd.trans hmono))).isClosed
  intro y hy
  obtain ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hy'⟩ := frontier_subset_inter_of_union_eq_univ hN hrest
    (eq_univ_of_forall fun y => by
      rcases hF.cover.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | hy) | hy
      · by_cases hxB : x ∈ F.openDisc (.inl (.inl j)) ((2 + R) / 2)
        · exact Or.inl (mem_image_of_mem h (image_mono ball_subset_closedBall hxB))
        · exact Or.inr (Or.inl (mem_image_of_mem h ⟨hx, hxB⟩))
      · exact Or.inr (Or.inr (Or.inl hy))
      · exact Or.inr (Or.inr (Or.inr hy))) hy
  have hz' := mem_closedBall_zero_iff.1 hz
  have hzc := hd ⟨z, hz, rfl⟩
  have hrim : ∀ s' x, x ∈ rim (F.siteCoord s') η → h x ≠ h ((F.coord (.inl (.inl j))).symm z) := by
    rintro s' _ ⟨v, hv, rfl⟩ he
    rw [mem_sphere_zero_iff_norm] at hv
    have hvR : ‖v‖ ≤ R := by linarith
    obtain ⟨h1, -⟩ := hF.forms.eq_of_symm_eq hvR (hz'.trans hR2.le)
      (hF.injOn_core (hmono (hF.symm_mem_core hvR le_rfl fun _ _ => hv.ge)) (hmono hzc) he)
    rcases s' with p | i <;> simp at h1
  rcases hy' with ⟨x, hx, he⟩ | hy'
  · obtain rfl := hF.injOn_core (hmono hx.1) (hmono hzc) he
    exact mem_image_of_mem _ ⟨z, mem_sphere_zero_iff_norm.2 (hz'.antisymm (not_lt.1 fun hlt =>
      hx.2 ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩)), rfl⟩
  · rcases hy' with hy' | hy' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
    · rcases (hF.neck_inter i).subset ⟨hi, _, hzc, rfl⟩ with ⟨x, hx, he⟩ | ⟨x, hx, he⟩ <;>
        exact absurd he (hrim _ x hx)
    · obtain ⟨x, hx, he⟩ := (hF.cap_inter i).subset ⟨hi, _, hzc, rfl⟩
      exact absurd he (hrim _ x hx)

/-- **The cover over a critical disc**: it is double, with a critical point, and the critical
values are near the centre's. -/
theorem exists_crit_cover (j : Fin F.crit) :
    ∃ Q : Finset D.carrier, Necks.IsFiniteCover G
      (h '' F.disc (.inl (.inl j)) ((2 + R) / 2) ∩
        G ⁻¹' ball (f (F.center (.inl (.inl j)))) (4 * ‖r‖ ^ 2))
      (ball (f (F.center (.inl (.inl j)))) (4 * ‖r‖ ^ 2)) Q 2 ∧
      (∀ y ∈ Q, ‖G y - f (F.center (.inl (.inl j)))‖ < 2 * ‖r‖ ^ 2 * η ^ 2) ∧ Q.Nonempty := by
  obtain ⟨hR1, hR2, hη2⟩ := hF.radii
  have hη := hF.pos
  have hr := norm_pos_iff.2 hF.scale_ne_zero
  have hr2 : 0 < ‖r‖ ^ 2 := by positivity
  set s : Cut F.crit C.nodes ⊕ Fin n := .inl (.inl j)
  set a := f (F.center s)
  have hd := hF.crit_disc_subset_core j
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith)
  set N := h '' F.disc s ((2 + R) / 2)
  have hNc : IsCompact N := (hF.forms.isCompact_disc _ hR2.le).image_of_continuousOn
    (hF.continuousOn.mono (hd.trans hmono))
  have hNp : IsPreconnected N := ((convex_closedBall (0 : ℂ) _).isPreconnected.image _
    ((F.coord s).continuousOn_symm.mono ((closedBall_subset_closedBall hR2.le).trans
      (hF.forms.subset_target s)))).image _ (hF.continuousOn.mono (hd.trans hmono))
  have hNq : N ⊆ (range q)ᶜ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hF.notMem_range ((mem_closedBall_zero_iff.1 hz).trans hR2.le) (hd ⟨z, hz, rfl⟩)
  -- off the small disc the points are lifts
  have hlift : ∀ z : ℂ, ‖z‖ ≤ (2 + R) / 2 → η ≤ ‖z‖ → ∃ u : ℂ, ‖u - z‖ < η / 4 ∧ ‖u‖ < R ∧
      (F.coord s).symm u ∈ U ∧ Φ ((F.coord s).symm u) = h ((F.coord s).symm z) ∧
      G (h ((F.coord s).symm z)) = a + r ^ 2 * u ^ 2 := fun z hz hz' => by
    obtain ⟨u, hu, hd', huU, hΦ⟩ := hF.exists_lift_eq (s := s) hz hz'
    exact ⟨u, hd', hu, huU, hΦ, by rw [← hΦ, hF.apply_symm hu.le huU]; rfl⟩
  have hfront : ∀ y ∈ frontier N, G y ∉ closedBall a (4 * ‖r‖ ^ 2) := fun y hy hball => by
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hF.frontier_crit_disc_subset j hy
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨u, hd', -, -, -, hG⟩ := hlift z hz.le (hz ▸ by linarith)
    rw [hG, mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_pow] at hball
    have := norm_sub_norm_le z u
    rw [norm_sub_rev] at this
    have h2 : 2 < ‖u‖ := by linarith
    have h4 : 4 < ‖u‖ ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left h4 hr2]
  have hne : ∀ y ∈ N, G y ∈ closedBall a (4 * ‖r‖ ^ 2) → ¬∀ᶠ y' in 𝓝 y, G y' = G y := by
    intro y hy hv hev
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).2
      (show 0 ≤ (2 + R) / 2 by linarith)
    have hmem : h ((F.coord s).symm z) ∈ N :=
      mem_image_of_mem _ ⟨z, sphere_subset_closedBall hz, rfl⟩
    have hG := (eventually_eq_of_isPreconnected isOpen_compl_range hF.polar.1 hNq hNp hy hev
      hmem).self_of_nhds
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨u, hd', -, -, -, hGu⟩ := hlift z hz.le (hz ▸ by linarith)
    rw [hGu] at hG
    rw [← hG, mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_pow] at hv
    have := norm_sub_norm_le z u
    rw [norm_sub_rev] at this
    have h2 : 2 < ‖u‖ := by linarith
    have h4 : 4 < ‖u‖ ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left h4 hr2]
  -- near a coordinate off the centre the lift is a local inverse
  have hreg : ∀ u : ℂ, (F.coord s).symm u ∈ U → ‖u‖ < R → u ≠ 0 →
      ∃ V ∈ 𝓝 (Φ ((F.coord s).symm u)), InjOn G V := fun u huU hu hu0 => by
    set W : Set C.carrier := (F.coord s).symm '' (ball u ‖u‖ ∩ ball 0 R) ∩ U
    have hW : IsOpen W := ((F.coord s).isOpen_image_symm_of_subset_target
      (isOpen_ball.inter isOpen_ball) (inter_subset_right.trans
        (ball_subset_closedBall.trans (hF.forms.subset_target s)))).inter hF.isOpen
    refine ⟨Φ '' W, (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hW
      (hF.mdifferentiableOn.mono inter_subset_right) (hF.injOn.mono inter_subset_right)).mem_nhds
      (mem_image_of_mem _ ⟨⟨u, ⟨mem_ball_self (norm_pos_iff.2 hu0), mem_ball_zero_iff.2 hu⟩, rfl⟩,
        huU⟩), ?_⟩
    rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hvU⟩, rfl⟩ _ ⟨_, ⟨⟨v', hv', rfl⟩, hvU'⟩, rfl⟩ he
    rw [hF.apply_symm (mem_ball_zero_iff.1 hv.2).le hvU,
      hF.apply_symm (mem_ball_zero_iff.1 hv'.2).le hvU'] at he
    have he' : r ^ 2 * v ^ 2 = r ^ 2 * v' ^ 2 := add_left_cancel he
    rcases sq_eq_sq_iff_eq_or_eq_neg.1
      (mul_left_cancel₀ (pow_ne_zero 2 hF.scale_ne_zero) he') with rfl | rfl
    · rfl
    · have h1 := mem_ball_iff_norm.1 hv.1
      have h2 := mem_ball_iff_norm.1 hv'.1
      have h3 := norm_add_le (-v' - u) (v' - u)
      rw [show -v' - u + (v' - u) = -(2 * u) by ring, norm_neg, norm_mul, Complex.norm_ofNat] at h3
      linarith
  have hpts : ∀ z : ℂ, ‖z‖ = 1 → Φ ((F.coord s).symm z) ∈ N ∧
      G (Φ ((F.coord s).symm z)) = a + r ^ 2 * z ^ 2 := fun z hz => by
    have hzR := hF.ring_subset s (mem_image_of_mem _ (hF.mem_ring_of_norm_one hz))
    obtain ⟨v, -, hv, -, hΦ⟩ := hF.exists_apply_eq (s := s) (z := z) (by rw [hz]; norm_num)
      (by rw [hz]; linarith [hF.small])
    exact ⟨hΦ ▸ mem_image_of_mem _ ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩,
      (hF.apply_symm (by rw [hz]; linarith) hzR).trans rfl⟩
  have hsmallv : ∀ z : ℂ, ‖z‖ ≤ η →
      ‖G (h ((F.coord s).symm z)) - a‖ < 2 * ‖r‖ ^ 2 * η ^ 2 := hF.crit_close j
  have hfib : N ∩ G ⁻¹' {a + r ^ 2} =
      {Φ ((F.coord s).symm 1), Φ ((F.coord s).symm (-1))} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hGz⟩
      rw [mem_preimage, mem_singleton_iff] at hGz
      rcases le_or_gt ‖z‖ η with h1 | h1
      · have := hsmallv z h1
        rw [hGz, add_sub_cancel_left, norm_pow] at this
        have h4 : 2 * η ^ 2 < 1 := by nlinarith [hF.small]
        linarith [mul_lt_mul_of_pos_left h4 hr2]
      · obtain ⟨u, -, -, -, hΦ, hG⟩ := hlift z (mem_closedBall_zero_iff.1 hz) h1.le
        rw [hG, add_right_inj, mul_eq_left₀ (pow_ne_zero 2 hF.scale_ne_zero), sq_eq_one_iff]
          at hGz
        rcases hGz with rfl | rfl
        exacts [Or.inl hΦ.symm, Or.inr hΦ.symm]
    · rintro _ (rfl | rfl)
      · exact ⟨(hpts 1 norm_one).1, by simpa using (hpts 1 norm_one).2⟩
      · exact ⟨(hpts (-1) (by simp)).1, by simpa using (hpts (-1) (by simp)).2⟩
  obtain ⟨Q, hQ⟩ := Necks.exists_isFiniteCover isOpen_compl_range hF.polar.1 hNc hNq hfront hne
    (z₀ := a + r ^ 2) (by rw [mem_ball_iff_norm, add_sub_cancel_left, norm_pow]; linarith)
    (fun y hy => by
      rw [hfib] at hy
      rcases hy with rfl | rfl
      · exact hreg 1 (hF.ring_subset s (mem_image_of_mem _ (hF.mem_ring_of_norm_one norm_one)))
          (by rw [norm_one]; linarith) one_ne_zero
      · exact hreg (-1) (hF.ring_subset s (mem_image_of_mem _
          (hF.mem_ring_of_norm_one (by simp)))) (by rw [norm_neg, norm_one]; linarith) (by simp))
  have hR1mem : ((1 : ℂ)) ∈ (F.coord s).target := hF.forms.subset_target s (by simp; linarith)
  have hneg1 : ((-1 : ℂ)) ∈ (F.coord s).target := hF.forms.subset_target s (by simp; linarith)
  have hdist : Φ ((F.coord s).symm 1) ≠ Φ ((F.coord s).symm (-1)) := fun he => by
    have h1 := (F.coord s).symm.injOn hR1mem hneg1 (hF.injOn
      (hF.ring_subset s (mem_image_of_mem _ (hF.mem_ring_of_norm_one norm_one)))
      (hF.ring_subset s (mem_image_of_mem _ (hF.mem_ring_of_norm_one (by simp)))) he)
    norm_num at h1
  rw [hfib, ncard_pair hdist] at hQ
  refine ⟨Q, hQ, fun y hy => ?_, Finset.nonempty_iff_ne_empty.2 fun hQ0 => ?_⟩
  · obtain ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, -⟩ := hQ.subset hy
    rcases le_or_gt ‖z‖ η with h1 | h1
    · exact hsmallv z h1
    · obtain ⟨u, hd', hu, huU, hΦ, -⟩ := hlift z (mem_closedBall_zero_iff.1 hz) h1.le
      have hu0 : u ≠ 0 := fun h0 => by
        rw [h0, zero_sub, norm_neg] at hd'
        linarith
      obtain ⟨V, hV, hinj⟩ := hreg u huU hu hu0
      exact absurd hinj (hQ.not_injOn _ hy V (hΦ ▸ hV))
  · subst hQ0
    -- without critical points the two sheets would not meet in the ring
    have hT := ((Necks.isPreconnected_ring (0 : ℂ) (show 0 ≤ 1 / 2 by norm_num) (3 / 2)).image _
      ((F.coord s).continuousOn_symm.mono (sdiff_subset.trans ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))).trans (hF.forms.subset_target s)))))
    have hTsub : (F.coord s).symm '' (ball 0 (3 / 2) \ closedBall 0 (1 / 2)) ⊆
        (F.coord s).symm '' (ball 0 2 \ closedBall 0 (2 * η)) := image_mono
      (sdiff_subset_sdiff (ball_subset_ball (by norm_num))
        (closedBall_subset_closedBall (by linarith [hF.small])))
    refine hdist (Necks.eq_of_isPreconnected hQ (by positivity)
      (hT.image _ (hF.mdifferentiableOn.continuousOn.mono (hTsub.trans (hF.ring_subset s)))) ?_
      (mem_image_of_mem _ (mem_image_of_mem _ (by simp; norm_num)))
      (mem_image_of_mem _ (mem_image_of_mem _ (by simp; norm_num))) ?_)
    · rintro _ ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, rfl⟩
      rw [mem_ball_zero_iff] at hz
      rw [mem_closedBall_zero_iff, not_le] at hz'
      have hmem : z ∈ ball (0 : ℂ) 2 \ closedBall 0 (2 * η) :=
        ⟨mem_ball_zero_iff.2 (by linarith), fun hle => by
          rw [mem_closedBall_zero_iff] at hle
          linarith [hF.small]⟩
      obtain ⟨v, -, hv, -, hΦ⟩ := hF.exists_apply_eq (s := s) (z := z) (by linarith)
        (by linarith [hF.small])
      refine ⟨hΦ ▸ mem_image_of_mem _ ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩, ?_⟩
      rw [mem_preimage, hF.apply_symm (by linarith) (hF.ring_subset s (mem_image_of_mem _ hmem)),
        mem_ball_iff_norm, add_sub_cancel_left]
      change ‖r ^ 2 * z ^ 2‖ < _
      rw [norm_mul, norm_pow, norm_pow]
      have h4 : ‖z‖ ^ 2 < 4 := by nlinarith [norm_nonneg z]
      linarith [mul_lt_mul_of_pos_left h4 hr2]
    · rw [(hpts 1 norm_one).2, (hpts (-1) (by simp)).2]
      ring

end Follows

end StableMappingClass.Moduli.CoverDiscs
