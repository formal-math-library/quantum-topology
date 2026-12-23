import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.KindCrossing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Kinds.Arcs
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Motion
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.MovedDisc

/-!
# The kinds are open at regular pairs

Near a regular pair of a window the motion of the level of the knot keeps the knot and the traces,
so it moves a low disc to a low disc. The motion of the level of the dual knot, read on the side of
the knot, fixes the knot, keeps the levels near the pair and moves the traces; near the knot it
turns each sheet of a trace by a constant, so it keeps the arc of a disc smooth up to its ends.
Hence the low and the high kind are open at regular pairs, and arcs trivial on the dual level give
stable kinds.

## Main results

* `Canon.GordonLuecke.LevelWindow.eventually_hasLowDisc`
* `Canon.GordonLuecke.LevelWindow.eventually_hasHighDisc`
* `Canon.GordonLuecke.LevelWindow.hasStableKinds`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open ThinPosition

/-- The points of the circle with power in a finite set are finitely many. -/
private theorem finite_zpow_preimage {n : ℤ} (hn : n ≠ 0) {F : Set Circle} (hF : F.Finite) :
    {u : Circle | u ^ n ∈ F}.Finite := by
  classical
  have h : ∀ u : Circle, u ^ n ∈ F → u ^ n.natAbs ∈ F ∪ F⁻¹ := fun u hu => by
    rcases Int.natAbs_eq n with e | e
    · left
      rwa [← zpow_natCast, ← e]
    · right
      rw [Set.mem_inv, ← zpow_natCast, ← zpow_neg, ← e]
      exact hu
  refine Set.Finite.subset ?_ fun u hu => h u hu
  refine Set.Finite.of_finite_image ?_ (Circle.coe_injective.injOn)
  refine ((hF.union hF.inv).biUnion fun v _ =>
    (Polynomial.nthRoots n.natAbs (v : ℂ)).toFinset.finite_toSet).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine mem_biUnion hu ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_nthRoots (Int.natAbs_pos.2 hn), Circle.coe_pow]

/-- A continuous move that reaches the level only from the level keeps the side of it. -/
private theorem sub_pos_iff {γ : ℝ → ℝ} {t : ℝ} (hγ : ContinuousOn γ (uIcc 0 t))
    (h : ∀ s ∈ uIcc 0 t, γ s ≠ 0) : 0 < γ t ↔ 0 < γ 0 := by
  have key : ∀ s ∈ uIcc 0 t, ∀ u ∈ uIcc 0 t, 0 < γ s → 0 < γ u := fun s hs u hu hpos => by
    by_contra hle
    obtain ⟨v, hv, hv0⟩ := (isPreconnected_uIcc.image γ hγ).ordConnected.out
      (mem_image_of_mem γ hu) (mem_image_of_mem γ hs) (mem_Icc.2 ⟨not_lt.1 hle, hpos.le⟩)
    exact h v hv hv0
  exact ⟨key t right_mem_uIcc 0 left_mem_uIcc, key 0 left_mem_uIcc t right_mem_uIcc⟩

namespace SurgeryPair

variable {S : SurgeryPair} {lo hi lo' hi' : ℝ}

/-- The interior of the arc in the level of a disc in a trace is off the knot, in the trace. -/
private theorem arc_mem_trace {a b : ℝ} {D : LevelDisc S.knot a}
    (hD : D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b}) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    toSphereThree (D.arc y) ∉ coreCircle S.tube ∧
      (S.map (toSphereThree (D.arc y))).1 3 = b := by
  obtain ⟨x, hx, e⟩ := D.image_arc.subset
    (mem_image_of_mem _ (mem_image_of_mem D.arc (Ioo_subset_Icc_self hy)))
  have e : D.thick ((x : ℂ), 0) = toSphereThree (D.arc y) := e
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := by
    have hne : ∀ {c : ℝ}, c ∈ Icc (-1 : ℝ) 1 → y ≠ c →
        toSphereThree (D.arc c) = D.thick ((c : ℂ), 0) → x ≠ c := fun {c} hc hyc hend hxc => hyc
      (D.injOn_arc (Ioo_subset_Icc_self hy) hc (toSphereThree_injective
        (e.symm.trans (hxc ▸ hend.symm))))
    exact ⟨hx.1.lt_of_ne (hne ⟨le_rfl, by norm_num⟩ hy.1.ne' (by simpa using D.arc_neg_one)).symm,
      hx.2.lt_of_ne (hne ⟨by norm_num, le_rfl⟩ hy.2.ne (by simpa using D.arc_one))⟩
  have hhalf : (x : ℂ) ∈ halfDisc :=
    ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx, by simp⟩
  have hoff : D.thick ((x : ℂ), 0) ∉ S.knot.1.sphereImage := fun hK => by
    obtain ⟨z, hz, hze⟩ := D.inter_knot.subset ⟨mem_image_of_mem _ hhalf, hK⟩
    have := congrArg Prod.fst (D.isOpenEmbedding.injective hze)
    rw [show z = (x : ℂ) from this] at hz
    have h1 := hz.1
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact (abs_lt.2 hx').ne h1
  rw [← e, S.coreCircle_tube]
  exact ⟨hoff, (hD (mem_image_of_mem _ hhalf)).resolve_left hoff⟩

/-- Near a regular pair a disc moves with the level of the knot. -/
theorem exists_disc_of_near_level (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {p : ℝ × ℝ} (hp : p ∈ Ioo lo hi ×ˢ Ioo lo' hi')
    (hreg : S.IsRegularPair p) :
    ∃ r > 0, ∀ a a' b : ℝ, |a - p.1| ≤ r → |a' - p.1| ≤ r → |b - p.2| ≤ r →
      ∀ D : LevelDisc S.knot a, D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b} →
        ∃ D' : LevelDisc S.knot a', (D.IsLow → D'.IsLow) ∧ (D.IsHigh → D'.IsHigh) ∧
          D'.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b} := by
  obtain ⟨ε, hε, hεW, Φ, hΦc, hΦ0, hΦneg, hev⟩ := exists_motion hk hd hp hreg
  obtain ⟨τ, hτ, hτΦ⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (τ / 3), lt_min hε (by positivity), fun a a' b ha ha' hb D hD => ?_⟩
  have hrε : min ε (τ / 3) ≤ ε := min_le_left _ _
  have hrτ : min ε (τ / 3) ≤ τ / 3 := min_le_right _ _
  set t := a' - a
  have habs : |t| ≤ 2 * (τ / 3) := by
    have := abs_sub_le a' p.1 a
    rw [abs_sub_comm p.1 a] at this
    linarith
  have hgood : ∀ s ∈ uIcc 0 t, dist s (0 : ℝ) < τ ∧ dist (-s) (0 : ℝ) < τ := fun s hs => by
    have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    simp only [Real.dist_eq, sub_zero, abs_neg, and_self]
    linarith
  obtain ⟨hlev, hcore, hkeep, -⟩ := hτΦ (hgood t right_mem_uIcc).1
  have hlevel : ∀ x : SphereThree, x.1 3 = a → (Φ t x).1 3 = a' := fun x hx => by
    rw [hlev x (hx ▸ ha.trans hrε), hx, add_sub_cancel]
  have hK : ∀ x, Φ t x ∈ S.knot.1.sphereImage ↔ x ∈ S.knot.1.sphereImage := by
    simpa only [S.coreCircle_tube] using hcore
  have hside : ∀ x : SphereThree, x.1 3 ≠ a → (a' < (Φ t x).1 3 ↔ a < x.1 3) := fun x hx => by
    have hc : ContinuousOn (fun s => (Φ s x).1 3 - (a + s)) (uIcc 0 t) :=
      ((PropertyR.SurgerySphere.contMDiff_sphereHeight.continuous.comp (hΦc x)).sub
        (continuous_const.add continuous_id)).continuousOn
    have h := sub_pos_iff hc fun s hs h0 => hx <| by
      obtain ⟨hlev', -⟩ := hτΦ (hgood s hs).2
      have h0 : (Φ s x).1 3 = a + s := sub_eq_zero.1 h0
      have hmem : a + s ∈ uIcc a a' := by
        have := image_const_add_uIcc a 0 t
        rw [add_zero, show a + t = a' from add_sub_cancel a a'] at this
        exact this ▸ mem_image_of_mem _ hs
      have hs' : |a + s - p.1| ≤ ε := by
        have hsub : uIcc a a' ⊆ Icc (p.1 - ε) (p.1 + ε) := uIcc_subset_Icc
          (by rw [mem_Icc]; constructor <;> linarith [abs_le.1 ha])
          (by rw [mem_Icc]; constructor <;> linarith [abs_le.1 ha'])
        have := hsub hmem
        exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      have e := hlev' (Φ s x) (by rw [h0]; exact hs')
      rw [hΦneg, h0] at e
      linarith
    simpa [hΦ0, sub_pos, show a + t = a' from add_sub_cancel a a'] using h
  have hr1 : a' ≠ 1 := by
    have h : a' ∈ Ioo lo hi := (hεW (show ((a', p.2) : ℝ × ℝ) ∈ closedBall p ε by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le (ha'.trans hrε) (by simpa using hε.le))).1
    exact (hk.subset (Ioo_subset_Icc_self h)).2.ne
  obtain ⟨D', hthick, hdisc, -⟩ := D.exists_moved (Φ t).toHomeomorph hK hlevel hr1
    fun x _ => ⟨univ, univ_mem, fun y => Φ t (toSphereThree (D.arc y)),
      ((Φ t).contMDiff.comp (contMDiff_toSphereThree.comp
        D.contDiff_arc.contMDiff)).contMDiffOn, fun y _ => rfl⟩
  refine ⟨D', fun h z hz him => ?_, fun h z hz him => ?_, ?_⟩
  · have h' := h z hz him
    show (D'.thick (z, 0)).1 3 < a'
    rw [hthick]
    have hs := hside _ h'.ne
    refine lt_of_le_of_ne (not_lt.1 fun hlt => (hs.1 hlt).not_gt h') fun heq => h'.ne ?_
    have e := (hτΦ (hgood t right_mem_uIcc).2).1 (Φ t (D.thick (z, 0)))
      (by rw [show (Φ t (D.thick (z, 0))).1 3 = a' from heq]; exact ha'.trans hrε)
    rw [hΦneg, show (Φ t (D.thick (z, 0))).1 3 = a' from heq] at e
    linarith
  · have h' := h z hz him
    show a' < (D'.thick (z, 0)).1 3
    rw [hthick]
    exact (hside _ h'.ne').2 h'
  · rw [hdisc]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxc : x ∈ S.knot.1.sphereImage
    · exact .inl ((hK x).2 hxc)
    refine .inr ?_
    have hxb : (S.map x).1 3 = b := (hD hx).resolve_left hxc
    exact (hkeep x (S.coreCircle_tube ▸ hxc) (hxb ▸ hb.trans hrε)).trans hxb

/-- Near a regular pair the motion of the level of the dual knot gives homeomorphisms that fix the
knot, keep the nearby levels, move the traces and turn the meridian discs near the knot. -/
private theorem exists_dual_motion (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {p : ℝ × ℝ} (hp : p ∈ Ioo lo hi ×ˢ Ioo lo' hi')
    (hreg : S.IsRegularPair p) :
    ∃ ε > 0, closedBall p ε ⊆ Ioo lo hi ×ˢ Ioo lo' hi' ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ Ψ : SphereThree ≃ₜ SphereThree, EqOn Ψ id (coreCircle S.tube) ∧
        (∀ x, Ψ x ∈ coreCircle S.tube ↔ x ∈ coreCircle S.tube) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ (coreCircle S.tube)ᶜ ∧
        (∀ x : SphereThree, |x.1 3 - p.1| ≤ ε → (Ψ x).1 3 = x.1 3) ∧
        (∀ x ∉ coreCircle S.tube, |(S.map x).1 3 - p.2| ≤ ε →
          (S.map (Ψ x)).1 3 = (S.map x).1 3 + t) ∧
        ∀ z : Circle, ∀ w : ℂ, ‖w‖ < 1 / 4 →
          ∃ w', ‖w'‖ = ‖w‖ ∧ Ψ (S.tube (z, w)) = S.tube (z, w') := by
  classical
  have hf := S.seifert.1.isOpenEmbedding
  obtain ⟨ε, hε, hεW, Φ, -, hΦ0, hΦneg, hev⟩ := exists_motion (S := S.symm) hd hk
    (p := p.swap) ⟨hp.2, hp.1⟩ hreg.symm
  refine ⟨ε, hε, fun q hq => ?_, ?_⟩
  · have := hεW (show q.swap ∈ closedBall p.swap ε by
      rw [mem_closedBall, Prod.dist_eq] at hq ⊢
      rwa [Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap, max_comm])
    exact ⟨this.2, this.1⟩
  filter_upwards [hev, (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev]
    with t hA hB
  obtain ⟨hlev, hcore, hkeep, htube⟩ := hA
  obtain ⟨-, hcore', -, htube'⟩ := hB
  let f : ℝ → SphereThree → SphereThree := fun s x =>
    if x ∈ coreCircle S.tube then x else S.invMap (Φ s (S.map x))
  have hmap : ∀ s, (∀ y, Φ s y ∈ coreCircle S.dualTube ↔ y ∈ coreCircle S.dualTube) →
      ∀ x ∉ coreCircle S.tube, f s x = S.invMap (Φ s (S.map x)) ∧
        f s x ∉ coreCircle S.tube ∧ S.map (f s x) = Φ s (S.map x) := by
    intro s hs x hx
    have h : Φ s (S.map x) ∉ coreCircle S.dualTube := fun h =>
      S.image_map.subset ⟨x, hx, rfl⟩ ((hs _).1 h)
    simp only [f, if_neg hx, true_and]
    exact ⟨S.invMap_notMem h, S.map_invMap h⟩
  have hnear : ∀ s, (∀ y ∈ S.dualTube '' (univ ×ˢ closedBall 0 (1 / 4)),
      y ∉ coreCircle S.dualTube → ∃ z w w', ‖w'‖ = ‖w‖ ∧ S.invMap y = S.tube (z, w) ∧
        S.invMap (Φ s y) = S.tube (z, w')) →
      ∀ z : Circle, ∀ w : ℂ, ‖w‖ < 1 / 4 → ∃ w', ‖w'‖ = ‖w‖ ∧
        f s (S.tube (z, w)) = S.tube (z, w') := by
    intro s hs z w hw
    by_cases hx : S.tube (z, w) ∈ coreCircle S.tube
    · exact ⟨w, rfl, if_pos hx⟩
    have hw0 : w ≠ 0 := fun h => hx ⟨z, by rw [h]⟩
    obtain ⟨z₁, w₁, w', hn, e, e'⟩ := hs (S.map (S.tube (z, w)))
      ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩, (S.map_tube z w hw0).symm⟩
      (S.image_map.subset ⟨_, hx, rfl⟩)
    rw [S.invMap_map hx] at e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hf.injective e)
    exact ⟨w', hn, (if_neg hx).trans e'⟩
  have hsmooth : ∀ s, (∀ y, Φ s y ∈ coreCircle S.dualTube ↔ y ∈ coreCircle S.dualTube) →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f s) (coreCircle S.tube)ᶜ := fun s hs x hx => by
    have h : Φ s (S.map x) ∉ coreCircle S.dualTube := fun h =>
      S.image_map.subset ⟨x, hx, rfl⟩ ((hs _).1 h)
    exact ((S.contMDiffAt_invMap h).comp x ((Φ s).contMDiff.contMDiffAt.comp x
      (S.contMDiffOn_map.contMDiffAt
        (S.isReciprocalGluing.isOpen_compl.mem_nhds hx)))).contMDiffWithinAt.congr
      (fun u hu => (hmap s hs u hu).1) (hmap s hs x hx).1
  have hcont : ∀ s, (∀ y, Φ s y ∈ coreCircle S.dualTube ↔ y ∈ coreCircle S.dualTube) →
      (∀ z : Circle, ∀ w : ℂ, ‖w‖ < 1 / 4 → ∃ w', ‖w'‖ = ‖w‖ ∧
        f s (S.tube (z, w)) = S.tube (z, w')) → Continuous (f s) := by
    intro s hs hn
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ coreCircle S.tube
    swap
    · exact ((hsmooth s hs).continuousOn.continuousAt
        (S.isReciprocalGluing.isOpen_compl.mem_nhds hx))
    obtain ⟨z₀, rfl⟩ := hx
    show Tendsto (f s) (𝓝 (S.tube (z₀, 0))) (𝓝 (f s (S.tube (z₀, 0))))
    rw [show f s (S.tube (z₀, 0)) = S.tube (z₀, 0) from if_pos ⟨z₀, rfl⟩]
    intro N hN
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hf.continuous.continuousAt hN)
    obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.1 hB
    rw [← hf.map_nhds_eq, Filter.mem_map, Filter.mem_map]
    refine mem_of_superset (prod_mem_nhds hA
      (ball_mem_nhds (0 : ℂ) (lt_min hη (by norm_num : (0 : ℝ) < 1 / 4)))) ?_
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_ball_zero_iff, lt_min_iff] at hw
    obtain ⟨w', hn', he⟩ := hn z w hw.2
    rw [mem_preimage, mem_preimage, he]
    exact hAB ⟨hz, hηB (mem_ball_zero_iff.2 (hn'.trans_lt hw.1))⟩
  have hinv : ∀ s, (∀ y, Φ s y ∈ coreCircle S.dualTube ↔ y ∈ coreCircle S.dualTube) →
      ∀ x, f (-s) (f s x) = x := fun s hs x => by
    by_cases hx : x ∈ coreCircle S.tube
    · simp [f, hx]
    · obtain ⟨-, hn, he⟩ := hmap s hs x hx
      show (if f s x ∈ coreCircle S.tube then _ else _) = x
      rw [if_neg hn, he, hΦneg, S.invMap_map hx]
  refine ⟨⟨⟨f t, f (-t), hinv t hcore, fun x => by simpa using hinv (-t) hcore' x⟩,
    hcont t hcore (hnear t htube), hcont (-t) hcore' (hnear (-t) htube')⟩,
    fun x hx => if_pos hx, fun x => ?_, hsmooth t hcore, fun x hx => ?_, fun x hx hxp => ?_,
    hnear t htube⟩
  · show f t x ∈ _ ↔ _
    by_cases hx : x ∈ coreCircle S.tube
    · rw [show f t x = x from if_pos hx]
    · exact iff_of_false (hmap t hcore x hx).2.1 hx
  · by_cases hxc : x ∈ coreCircle S.tube
    · exact congrArg (fun u : SphereThree => u.1 3) (if_pos hxc : f t x = x)
    · show (f t x).1 3 = x.1 3
      rw [(hmap t hcore x hxc).1]
      have := hkeep (S.map x) (S.image_map.subset ⟨x, hxc, rfl⟩)
        (show |(S.invMap (S.map x)).1 3 - p.1| ≤ ε by rw [S.invMap_map hxc]; exact hx)
      exact this.trans (congrArg (fun u : SphereThree => u.1 3) (S.invMap_map hxc))
  · show (S.map (f t x)).1 3 = _
    rw [(hmap t hcore x hx).2.2]
    exact hlev (S.map x) hxp

/-- Near a regular pair a disc moves with the level of the dual knot. -/
theorem exists_disc_of_near_dualLevel (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {p : ℝ × ℝ} (hp : p ∈ Ioo lo hi ×ˢ Ioo lo' hi')
    (hreg : S.IsRegularPair p) :
    ∃ r > 0, ∀ a b b' : ℝ, |a - p.1| ≤ r → |b - p.2| ≤ r → |b' - p.2| ≤ r →
      ∀ D : LevelDisc S.knot a, D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b} →
        ∃ D' : LevelDisc S.knot a, (D.IsLow → D'.IsLow) ∧ (D.IsHigh → D'.IsHigh) ∧
          D'.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b'} := by
  classical
  obtain ⟨ε, hε, hεW, hev⟩ := exists_dual_motion hk hd hp hreg
  obtain ⟨τ, hτ, hτΦ⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (τ / 3), lt_min hε (by positivity), fun a b b' ha hb hb' D hD => ?_⟩
  have hrε : min ε (τ / 3) ≤ ε := min_le_left _ _
  obtain ⟨Ψ, hfix, hcore, hsm, hlev, hmove, hturn⟩ := hτΦ (y := b' - b) (by
    rw [Real.dist_eq, sub_zero]
    have := abs_sub_le b' p.2 b
    rw [abs_sub_comm p.2 b] at this
    linarith [min_le_right ε (τ / 3)])
  have hwin : ∀ {u v : ℝ}, |u - p.1| ≤ ε → |v - p.2| ≤ ε →
      u ∈ Ioo lo hi ∧ v ∈ Ioo lo' hi' := fun {u v} h h' =>
    hεW (show (u, v) ∈ closedBall p ε by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le h h')
  have hf := S.seifert.1.isOpenEmbedding
  have hK : ∀ x, Ψ x ∈ S.knot.1.sphereImage ↔ x ∈ S.knot.1.sphereImage := by
    simpa only [S.coreCircle_tube] using hcore
  have hlevel : ∀ x : SphereThree, x.1 3 = a → (Ψ x).1 3 = a := fun x hx =>
    (hlev x (hx ▸ ha.trans hrε)).trans hx
  set γ : ℝ → SphereThree := fun y => toSphereThree (D.arc y)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := contMDiff_toSphereThree.comp D.contDiff_arc.contMDiff
  have hγh : ∀ y ∈ Icc (-1 : ℝ) 1, (γ y).1 3 = a := fun y hy => by
    obtain ⟨x, hx, e⟩ := D.image_arc.subset (mem_image_of_mem _ (mem_image_of_mem D.arc hy))
    exact (congrArg (fun q : SphereThree => q.1 3) e.symm).trans (D.height_diameter x hx)
  have hsmooth : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ U ∈ 𝓝 x, ∃ F : ℝ → SphereThree,
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ F U ∧ ∀ y ∈ U ∩ Icc (-1) 1, F y = Ψ (γ y) := by
    intro x hx
    by_cases hxc : γ x ∈ coreCircle S.tube
    swap
    · exact ⟨γ ⁻¹' (coreCircle S.tube)ᶜ, hγ.continuous.continuousAt.preimage_mem_nhds
        (S.isReciprocalGluing.isOpen_compl.mem_nhds hxc), Ψ ∘ γ,
        hsm.comp hγ.contMDiffOn fun y hy => hy, fun y _ => rfl⟩
    have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
    obtain ⟨z₀, hz₀⟩ := hxc
    have hx1 : x ∉ Ioo (-1 : ℝ) 1 := fun h => (arc_mem_trace hD h).1 ⟨z₀, hz₀⟩
    -- an interval about the end inside the tube
    obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 (hγ.continuous.continuousAt.preimage_mem_nhds
      ((hf.isOpenMap _ (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 4)))).mem_nhds
        (show γ x ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 4)) from
          ⟨(z₀, 0), ⟨trivial, mem_ball_self (by norm_num)⟩, hz₀⟩)))
    set J := ball x (min η 1) ∩ Ioo (-1 : ℝ) 1
    have hJ : IsPreconnected J := ((convex_ball x _).inter (convex_Ioo _ _)).isPreconnected
    set Q : ℝ → Circle × ℂ := fun y => invFun S.tube (γ y)
    have hball : ∀ y ∈ ball x (min η 1), S.tube (Q y) = γ y ∧ ‖(Q y).2‖ < 1 / 4 := fun y hy => by
      obtain ⟨q, ⟨-, hq⟩, e⟩ := hηsub (ball_subset_ball (min_le_left _ _) hy)
      have hQ : Q y = q := by simp only [Q, ← e, leftInverse_invFun hf.injective q]
      rw [hQ]
      exact ⟨e, mem_ball_zero_iff.1 hq⟩
    -- the turn along the end of the arc
    have hc : ContinuousOn (fun y => (invFun S.tube (Ψ (γ y))).2 / (Q y).2) J := by
      have hi : ContinuousOn (invFun S.tube) (range S.tube) :=
        (PropertyR.contMDiffOn_invFun_range S.seifert.1.isLocalDiffeomorph
          hf.injective).continuousOn
      refine ((continuous_snd.comp_continuousOn (hi.comp
        (Ψ.continuous.comp hγ.continuous).continuousOn fun y hy => ?_))).div
        (continuous_snd.comp_continuousOn (hi.comp hγ.continuous.continuousOn fun y hy =>
          ⟨_, (hball y hy.1).1⟩)) fun y hy h0 => ?_
      · obtain ⟨w', -, e⟩ := hturn (Q y).1 (Q y).2 (hball y hy.1).2
        exact ⟨_, e.symm.trans (congrArg Ψ (hball y hy.1).1)⟩
      · exact (arc_mem_trace hD hy.2).1 ⟨(Q y).1,
          (congrArg S.tube (show ((Q y).1, (0 : ℂ)) = Q y from Prod.ext rfl h0.symm)).trans
            (hball y hy.1).1⟩
    have hbW : b ∈ Icc lo' hi' ∧ b' ∈ Icc lo' hi' :=
      ⟨Ioo_subset_Icc_self (hwin (ha.trans hrε) (hb.trans hrε)).2,
        Ioo_subset_Icc_self (hwin (ha.trans hrε) (hb'.trans hrε)).2⟩
    obtain ⟨C, hC, hCmem⟩ : ∃ C : Set ℂ, C.Finite ∧
        MapsTo (fun y => (invFun S.tube (Ψ (γ y))).2 / (Q y).2) J C := by
      refine ⟨(fun u : Circle => (u : ℂ)) '' {u : Circle | u ^ (-S.framing) ∈
        (fun q : Circle × Circle => q.1 * q.2⁻¹) ''
          ({ζ | (S.dualTube (ζ, 0)).1 3 = b'} ×ˢ {ζ | (S.dualTube (ζ, 0)).1 3 = b})},
        (finite_zpow_preimage (neg_ne_zero.2 S.framing_ne_zero)
          (((hd.finite_points hbW.2).prod (hd.finite_points hbW.1)).image _)).image _,
        fun y hy => ?_⟩
      obtain ⟨e, hw⟩ := hball y hy.1
      obtain ⟨hoff, hyb⟩ := arc_mem_trace hD hy.2
      obtain ⟨w', hn, e'⟩ := hturn (Q y).1 (Q y).2 hw
      rw [e] at e'
      set z := (Q y).1
      set w := (Q y).2
      have hoff : γ y ∉ coreCircle S.tube := hoff
      have hyb : (S.map (γ y)).1 3 = b := hyb
      have hw0 : w ≠ 0 := fun h => hoff ⟨z, by rw [← e, ← h]⟩
      have hw0' : w' ≠ 0 := fun h => hw0 (norm_eq_zero.1 (by rw [← hn, h, norm_zero]))
      have hyb' : (S.map (Ψ (γ y))).1 3 = b' := by
        rw [hmove _ hoff (hyb.symm ▸ hb.trans hrε), hyb, add_sub_cancel]
      have eQ : γ y = S.tube (z, w) := e.symm
      rw [eQ, S.map_tube z w hw0] at hyb
      rw [e', S.map_tube z w' hw0'] at hyb'
      have hpt : ∀ {ζ : Circle} {v : ℂ} {c : ℝ}, ‖v‖ ≤ 1 → c ∈ Icc lo' hi' →
          (S.dualTube (ζ, v)).1 3 = c → (S.dualTube (ζ, 0)).1 3 = c := fun {ζ v c} hv hcW hc =>
        (hd.straight ζ v hv (.inl (hc.symm ▸ hcW))).symm.trans hc
      refine ⟨Circle.exp w'.arg * (Circle.exp w.arg)⁻¹, ⟨(_, _),
        ⟨hpt (by linarith) hbW.2 hyb', hpt (by linarith) hbW.1 hyb⟩, ?_⟩, ?_⟩
      · show z * _ * (z * _)⁻¹ = _
        rw [mul_zpow, inv_zpow, ← div_eq_mul_inv, mul_div_mul_left_eq_div, div_eq_mul_inv]
      · show ((Circle.exp w'.arg * (Circle.exp w.arg)⁻¹ : Circle) : ℂ) =
          (invFun S.tube (Ψ (γ y))).2 / w
        rw [e', leftInverse_invFun hf.injective, Circle.coe_mul, Circle.coe_inv,
          ← div_eq_mul_inv, Circle.coe_exp, Circle.coe_exp]
        conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w', ← Complex.norm_mul_exp_arg_mul_I w,
          hn, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))]
    obtain ⟨c, hceq⟩ : ∃ c, ∀ y ∈ J, (invFun S.tube (Ψ (γ y))).2 / (Q y).2 = c := by
      rcases J.eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
      · exact ⟨0, fun y hy => absurd hy (h ▸ notMem_empty y)⟩
      · exact ⟨_, fun y hy => hJ.constant_of_mapsTo hC.isDiscrete hc hCmem hy hy₀⟩
    refine ⟨ball x (min η 1), ball_mem_nhds _ (lt_min hη one_pos),
      fun y => S.tube ((Q y).1, c * (Q y).2), ?_, fun y hy => ?_⟩
    · have hQ : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Q (ball x (min η 1)) :=
        (PropertyR.contMDiffOn_invFun_range S.seifert.1.isLocalDiffeomorph hf.injective).comp
          hγ.contMDiffOn fun y hy => ⟨_, (hball y hy).1⟩
      exact S.seifert.1.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
        ((contMDiff_fst.comp_contMDiffOn hQ).prodMk
          (contDiff_mul.contMDiff.comp_contMDiffOn
            (contMDiffOn_const.prodMk_space (contMDiff_snd.comp_contMDiffOn hQ))))
    obtain ⟨e, hw⟩ := hball y hy.1
    by_cases hyI : y ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨w', -, e'⟩ := hturn (Q y).1 (Q y).2 hw
      have hcy := hceq y ⟨hy.1, hyI⟩
      rw [show Q y = ((Q y).1, (Q y).2) from rfl] at e
      rw [e] at e'
      rw [e', leftInverse_invFun hf.injective] at hcy
      have hw0 : (Q y).2 ≠ 0 := fun h => (arc_mem_trace hD hyI).1 ⟨(Q y).1, by
        show S.tube ((Q y).1, 0) = γ y
        rw [← e, h]⟩
      simp only at hcy ⊢
      rw [e', ← hcy, div_mul_cancel₀ _ hw0]
    · have hyx : y = x := by
        have h1 := Metric.mem_ball.1 hy.1
        rw [Real.dist_eq, lt_min_iff] at h1
        have h2 := abs_lt.1 h1.2
        rcases not_and_or.1 hx1 with h | h <;> rcases not_and_or.1 hyI with h' | h' <;>
          linarith [hx.1, hx.2, hy.2.1, hy.2.2, not_lt.1 h, not_lt.1 h']
      subst hyx
      have hQ : Q y = (z₀, 0) := by simp only [Q, ← hz₀, leftInverse_invFun hf.injective (z₀, 0)]
      simp only [hQ, mul_zero]
      exact hz₀.trans (hfix ⟨z₀, hz₀⟩).symm
  obtain ⟨D', hthick, hdisc, -⟩ := D.exists_moved Ψ hK hlevel
    (hk.subset (Ioo_subset_Icc_self (hwin (ha.trans hrε) (hb.trans hrε)).1)).2.ne hsmooth
  have hrim : ∀ z ∈ halfCircle, D'.thick (z, 0) = D.thick (z, 0) := fun z hz => by
    rw [hthick]
    exact hfix (S.coreCircle_tube ▸ (D.inter_knot.symm.subset (mem_image_of_mem _ hz)).2)
  refine ⟨D', fun h z hz him => (congrArg (fun q : SphereThree => q.1 3) (hrim z hz)).trans_lt
    (h z hz him), fun h z hz him => (h z hz him).trans_eq
    (congrArg (fun q : SphereThree => q.1 3) (hrim z hz).symm), ?_⟩
  rw [hdisc]
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxc : x ∈ S.knot.1.sphereImage
  · exact .inl ((hK x).2 hxc)
  refine .inr ?_
  have hxb : (S.map x).1 3 = b := (hD hx).resolve_left hxc
  show (S.map (Ψ x)).1 3 = b'
  rw [hmove x (S.coreCircle_tube ▸ hxc) (hxb ▸ hb.trans hrε), hxb, add_sub_cancel]

end SurgeryPair

namespace LevelWindow

variable {S : SurgeryPair} (W : LevelWindow S)

/-- Near a regular pair of a window a disc in the trace moves to every nearby pair. -/
private theorem exists_nhds_disc {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p) :
    ∀ᶠ q in 𝓝 p, ∀ D : LevelDisc S.knot p.1,
      D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = p.2} →
      ∃ D' : LevelDisc S.knot q.1, (D.IsLow → D'.IsLow) ∧ (D.IsHigh → D'.IsHigh) ∧
        D'.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = q.2} := by
  obtain ⟨r, hr, h₁⟩ := SurgeryPair.exists_disc_of_near_level W.knot_interval W.dual_interval hp hR
  obtain ⟨r', hr', h₂⟩ :=
    SurgeryPair.exists_disc_of_near_dualLevel W.knot_interval W.dual_interval hp hR
  filter_upwards [closedBall_mem_nhds p (lt_min hr hr')] with q hq D hD
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, le_min_iff,
    le_min_iff] at hq
  obtain ⟨D₁, hl₁, hh₁, hD₁⟩ :=
    h₂ p.1 p.2 q.2 (by simpa using hr'.le) (by simpa using hr'.le) hq.2.2 D hD
  obtain ⟨D₂, hl₂, hh₂, hD₂⟩ := h₁ p.1 q.1 q.2 (by simpa using hr.le) hq.1.1 hq.2.1 D₁ hD₁
  exact ⟨D₂, hl₂ ∘ hl₁, hh₂ ∘ hh₁, hD₂⟩

/-- The low kind is open at regular pairs. -/
theorem eventually_hasLowDisc {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p)
    (h : S.HasLowDisc p.1 p.2) : ∀ᶠ q in 𝓝 p, S.HasLowDisc q.1 q.2 := by
  obtain ⟨D, hD, hsub⟩ := h
  exact (exists_nhds_disc W hp hR).mono fun q hq =>
    let ⟨D', hl, _, hsub'⟩ := hq D hsub
    ⟨D', hl hD, hsub'⟩

/-- The high kind is open at regular pairs. -/
theorem eventually_hasHighDisc {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p)
    (h : S.HasHighDisc p.1 p.2) : ∀ᶠ q in 𝓝 p, S.HasHighDisc q.1 q.2 := by
  obtain ⟨D, hD, hsub⟩ := h
  exact (exists_nhds_disc W hp hR).mono fun q hq =>
    let ⟨D', _, hh, hsub'⟩ := hq D hsub
    ⟨D', hh hD, hsub'⟩

/-- Arcs trivial on the dual level give stable kinds. -/
theorem hasStableKinds : W.HasStableKinds := fun _ hp hR h =>
  (hasLowDisc_or_hasHighDisc hp hR h).imp (W.eventually_hasLowDisc hp hR)
    (W.eventually_hasHighDisc hp hR)

end LevelWindow

end Canon.GordonLuecke

end
