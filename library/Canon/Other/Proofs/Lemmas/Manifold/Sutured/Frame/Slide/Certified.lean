import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.ArcSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.OneSided
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Good
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Levels

/-!
# The screen of a slide is certified

Let a frame agree with the slid frame near a set that holds what a slide keeps and, for each ray,
a two sided set that starts just below the copy of the top arc, and let the sheet afterwards be
transversal to it. A component of the discs off the sheet that comes up to this set reaches a core
or holds a part of a two sided set: beyond a copy it reaches the core, and below one it runs along
the segment at `t = 5/2` into the witness. So at small width it is no negative piece.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.certifiedOn`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ}
  {B : Set S.Index} {b : S.Index} {m : ℝ} {F' : Frame O P} {K : Set N} {y : N} {τ : ℝ}

namespace IsSlid

/-- A component of the discs off the sheet that reaches no core has no point beyond a top copy. -/
private theorem notMem_above (h : S.IsSlid F₂ G σ ψ φ') (hK : S.keptOn F₂ φ' B ⊆ K)
    (hag : F₂.AgreesNear F' K)
    (hY : ∀ i, Disjoint (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y)
      {z | F'.core i z = 0})
    (hb : b ∈ B) (hm : m ∈ S.slopes b) {q : ℝ × ℝ} (hq : q ∈ slidStrip (S.shape b) m)
    (ha : S.arc b (slidRay (S.shift b) m q).1.re < q.2) :
    S.point b m q ∉ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y := by
  intro hqY
  have he := S.isSlideChart b
  set U := {q ∈ slidStrip (S.shape b) m | S.arc b (slidRay (S.shift b) m q).1.re < q.2}
  have hU : S.point b m '' U ⊆ discSet P F'.core F'.disc \ φ' ⁻¹' {1} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hag.2 _ (hK (.inr (mem_biUnion hb (mem_biUnion hm
      (mem_image_of_mem _ ⟨hp.1, hp.2.le⟩)))))).self_of_nhds.2 (h.point_mem hm hp.1),
      h.ne_one_of_lt hm hp.1 hp.2⟩
  set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  obtain ⟨ht0, ht1, -⟩ := he.norm_ray_mem (m := m)
  have hI : (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := hq.2
  have ht : (t₁, q.2) ∈ U := ⟨⟨⟨le_rfl, by linarith⟩, hI⟩, he.lt_of_eq_norm_inv hm hI⟩
  obtain ⟨hbox, -⟩ := he.slidRay_mem hm ht.1
  obtain ⟨j, -, -, hzero, -⟩ := h.box b _ hbox hI.1
  have hcore : F₂.core j (S.point b m (t₁, q.2)) = 0 := by
    refine hzero.2 ?_
    have hn : 0 < ‖S.shape b ⟨-m, 1⟩‖ := inv_pos.1 ht0
    rw [show (slidRay (S.shift b) m (t₁, q.2)).1 - S.shift b (slidRay (S.shift b) m (t₁, q.2)).2 =
      t₁ • (⟨-m, 1⟩ : ℂ) from Complex.ext (by
        simp [slidRay, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]; ring)
        (by simp [slidRay]), map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨e, he'⟩ := hag.1
  refine disjoint_left.1 (hY (e.symm j)) ?_ (show F'.core (e.symm j) (S.point b m (t₁, q.2)) = 0
    from (Set.ext_iff.1 (he' (e.symm j)).2.1 _).2 (by rw [e.apply_symm_apply]; exact hcore))
  rw [connectedComponentIn_eq hqY]
  exact ((he.isPreconnected_above hm).image _
    ((S.continuousOn_point hm).mono fun p hp => hp.1)).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨hq, ha⟩) hU (mem_image_of_mem _ ht)

/-- A component that sees the edge with one sign and the sheet from one side holds no point of a
two sided set. -/
private theorem notMem_of_isTwoSided {T V : Set N} (hV : P.IsTwoSided φ' T V)
    (hVd : V ⊆ discSet P F'.core F'.disc)
    (hedge : ∀ w ∈ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y,
      P.height w = 0 → 0 < τ * P.sign w)
    (hseen : ∀ v ∈ closure (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y),
      φ' v = 1 → 0 < P.height v → ∀ᶠ w in 𝓝 v,
        w ∈ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y → τ * (φ' w).im < 0)
    {w : N} (hwV : w ∈ V) :
    w ∉ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y := fun hwY => by
  set Y := connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y
  have hw1 : φ' w ≠ 1 := (connectedComponentIn_subset _ _ hwY).2
  have hC : connectedComponentIn (V \ φ' ⁻¹' {1}) w ⊆ Y := by
    rw [show Y = _ from connectedComponentIn_eq hwY]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left hVd)
  obtain ⟨t, ht, htτ⟩ : ∃ t : ℝ, t ≠ 0 ∧ (τ = t ∨ τ = 0) := by
    rcases eq_or_ne τ 0 with h0 | h0
    · exact ⟨1, one_ne_zero, .inr h0⟩
    · exact ⟨τ, h0, .inl rfl⟩
  rcases hV.seen w hwV hw1 t ht with ⟨u, hu, hu0, hus⟩ | ⟨z, hzV, hz1, hfr⟩
  · have := hedge u (hC hu) hu0
    rcases htτ with rfl | rfl
    · exact this.not_ge hus
    · simp at this
  · obtain ⟨u, ⟨hu, hus⟩, hlt⟩ := (hfr.and_eventually (hseen z (mem_closure_iff_frequently.2
      (hfr.mono fun u hu => hC hu.1)) hz1 (hV.sides z hzV hz1).1)).exists
    have := hlt (hC hu)
    rcases htτ with rfl | rfl
    · exact this.not_ge hus
    · simp at this

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A component of the discs off the sheet that comes up to a point of the sheet comes up to it
from one side. -/
private theorem exists_side (hφ : P.IsSheet φ') {z : N}
    (hz : z ∈ closure (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y))
    (hz1 : φ' z = 1) : ∃ s : ℝ, s ≠ 0 ∧ ∃ᶠ w in 𝓝 z,
      w ∈ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y ∧
        0 < s * (φ' w).im := by
  by_contra! hno
  have hre : ∀ᶠ w in 𝓝 z, 0 < (φ' w).re := continuousAt_const.eventually_lt
    (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt (by simp [hz1])
  obtain ⟨w, hwY, hwre, hp, hn⟩ := ((mem_closure_iff_frequently.1 hz).and_eventually
    (hre.and ((hno 1 one_ne_zero).and (hno (-1) (by norm_num))))).exists
  obtain ⟨hwd, hw1⟩ := connectedComponentIn_subset _ _ hwY
  rcases lt_trichotomy (φ' w).im 0 with hi | hi | hi
  · linarith [hn hwY]
  · exact hw1 (hφ.eq_one_of_im_eq_zero hwd.1.1 hi hwre.le)
  · linarith [hp hwY]

/-- On that side the component is all of the discs, along the whole arc. -/
private theorem eventually_mem_of_side (hφ : P.IsSheet φ') (htr : F'.IsTransversal φ')
    (hy : y ∈ discSet P F'.core F'.disc \ φ' ⁻¹' {1}) {z : N}
    (hz : z ∈ closure (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y))
    (hz1 : φ' z = 1) {s : ℝ} (hs : s ≠ 0) (hfr : ∃ᶠ w in 𝓝 z,
      w ∈ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y ∧ 0 < s * (φ' w).im)
    {p : N} (hp : p ∈ connectedComponentIn (discSet P F'.core F'.disc ∩ φ' ⁻¹' {1}) z) :
    ∀ᶠ w in 𝓝 p, w ∈ discSet P F'.core F'.disc → 0 < s * (φ' w).im →
      w ∈ connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y := by
  set D := connectedComponentIn (discSet P F'.core F'.disc) y
  set Y := connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y
  have hD : D ∈ F'.discs := mem_image_of_mem _ hy.1
  have hYD : Y ⊆ D := connectedComponentIn_mono _ sdiff_subset
  have hzD : z ∈ D :=
    (F'.isCompact_of_mem_discs hD).isClosed.closure_subset (closure_mono hYD hz)
  have hYeq : Y = connectedComponentIn (D \ φ' ⁻¹' {1}) y :=
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy) fun w hw => show w ∈ D \ φ' ⁻¹' {1} from
        ⟨hYD hw, (connectedComponentIn_subset _ _ hw).2⟩).antisymm
      (connectedComponentIn_mono _ fun w hw => ⟨F'.subset_discSet hD hw.1, hw.2⟩)
  have hDz : connectedComponentIn (discSet P F'.core F'.disc ∩ φ' ⁻¹' {1}) z ⊆ D := by
    rw [← F'.eq_of_mem_discs hD hzD]
    exact connectedComponentIn_mono _ inter_subset_left
  have hpA : p ∈ connectedComponentIn (D ∩ φ' ⁻¹' {1}) z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show z ∈ discSet P F'.core F'.disc ∩ φ' ⁻¹' {1} from
        ⟨F'.subset_discSet hD hzD, hz1⟩))
      (show connectedComponentIn _ z ⊆ D ∩ φ' ⁻¹' {1} from
        fun w hw => ⟨hDz hw, (connectedComponentIn_subset _ _ hw).2⟩) hp
  rw [hYeq] at hfr ⊢
  filter_upwards [(htr.eventually_mem_side hφ hD ⟨hzD, hz1⟩ hs hfr hpA).1,
    F'.eventually_mem_of_mem_discs hD (hDz hp)] with w hw hwd hwd'
  exact hw (hwd hwd')

/-- A component that comes up to an arc of the screen, and reaches no core, holds the start of
the witness below the copy. -/
private theorem point_mem_of_screenArc (h : S.IsSlid F₂ G σ ψ φ') (hK : S.keptOn F₂ φ' B ⊆ K)
    (hag : F₂.AgreesNear F' K) (htr : F'.IsTransversal φ')
    (hy : y ∈ discSet P F'.core F'.disc \ φ' ⁻¹' {1})
    (hY : ∀ i, Disjoint (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y)
      {z | F'.core i z = 0})
    (hb : b ∈ B) (hm : m ∈ S.slopes b) {x : ℝ} (hx : x ∈ Ico 0 (S.top b))
    (hlev : ∀ l ∈ S.levels b, l < S.top b → l < x)
    (hseg : S.point b m '' ({5 / 2} ×ˢ Icc x (S.top b)) ⊆ K) {v : N}
    (hv : v ∈ closure (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y))
    (hvA : v ∈ S.screenArc F₂ φ' b m) :
    S.point b m (5 / 2, x) ∈
      connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y := by
  have he := S.isSlideChart b
  set Y := connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) y
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  have htop := S.top_mem_Ioo b
  have hv1 : φ' v = 1 := (connectedComponentIn_subset _ _ hvA).2
  have hptop : S.point b m (5 / 2, S.top b) ∈
      connectedComponentIn (discSet P F'.core F'.disc ∩ φ' ⁻¹' {1}) v := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hvA
      (show S.screenArc F₂ φ' b m ⊆ discSet P F'.core F'.disc ∩ φ' ⁻¹' {1} from fun u hu =>
        ⟨(hag.2 u (hK (.inl (mem_biUnion hb (mem_biUnion hm hu))))).self_of_nhds.2
          (connectedComponentIn_subset _ _ hu).1, (connectedComponentIn_subset _ _ hu).2⟩)
      (h.topArc_mem_screenArc hm hst ha)
  obtain ⟨s, hs0, hfr⟩ := exists_side h.isSheet hv hv1
  obtain ⟨c, hc⟩ := he.climbs
  have hstrip : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → ((5 / 2 : ℝ), u) ∈ slidStrip (S.shape b) m :=
    fun hu => S.mem_slidStrip hu
  have hpc : ContinuousOn (fun u => S.point b m (5 / 2, u)) (Icc 0 1) :=
    (S.continuousOn_point hm).comp (by fun_prop) fun u hu => hstrip hu
  have htI : S.top b ∈ Icc (0 : ℝ) 1 := ⟨htop.1.le, by linarith [htop.2]⟩
  have hdisc : ∀ u ∈ Icc x 1, S.point b m (5 / 2, u) ∈ discSet P F'.core F'.disc := fun u hu => by
    refine (hag.2 _ ?_).self_of_nhds.2 (h.point_mem hm (hstrip ⟨hx.1.trans hu.1, hu.2⟩))
    rcases le_or_gt u (S.top b) with hle | hlt
    · exact hseg (mem_image_of_mem _ ⟨rfl, hu.1, hle⟩)
    · exact hK (.inr (mem_biUnion hb (mem_biUnion hm (mem_image_of_mem _
        ⟨hstrip ⟨hx.1.trans hu.1, hu.2⟩,
          ((S.re_slidRay_of_two_le hm (by norm_num) u).2).trans_le hlt.le⟩))))
  have hside := ((hpc _ htI).tendsto.eventually
    (eventually_mem_of_side h.isSheet htr hy hv hv1 hs0 hfr hptop))
  have hclimb := h.eventually_climb hc hm htI (h.topArc_mem_screen hm hst ha).1
  rw [eventually_nhdsWithin_iff] at hside hclimb
  -- near the top one side of the segment is on the side of the component
  have hnear : ∀ᶠ u in 𝓝 (S.top b), u ≠ S.top b → 0 < s * c (S.top b) * (u - S.top b) →
      S.point b m (5 / 2, u) ∈ Y := by
    filter_upwards [hside, hclimb, Ioo_mem_nhds hx.2 (show S.top b < 1 by linarith [htop.2])]
      with u hu hcl huI hne hpos
    have huI' : u ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans huI.1.le, huI.2.le⟩
    refine hu huI' (hdisc u (Ioo_subset_Icc_self huI)) ?_
    by_contra! hle
    nlinarith [mul_pos hpos (hcl hne huI'),
      mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg (c (S.top b) * (u - S.top b)))]
  have hc0 : c (S.top b) ≠ 0 := fun e => by
    obtain ⟨u, hu, hne, huI⟩ := ((hclimb.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show S.top b < 1 by linarith [htop.2]))).exists
    simpa [e] using hu hne.ne' ⟨htI.1.trans hne.le, huI.le⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hs0 hc0) with hneg | hpos
  · -- below: along the segment to the witness
    obtain ⟨u, hu, hxu, hut⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hx.2)).exists
    have huY := hu hut.ne (mul_pos_of_neg_of_neg hneg (sub_neg.2 hut))
    rw [show Y = _ from connectedComponentIn_eq huY]
    refine ((isPreconnected_Ico (a := x) (b := S.top b)).image (fun u => S.point b m (5 / 2, u))
      (hpc.mono fun w hw => ⟨hx.1.trans hw.1, hw.2.le.trans htI.2⟩)).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨hxu.le, hut⟩) ?_ (mem_image_of_mem _ ⟨le_rfl, hx.2⟩)
    rintro _ ⟨w, hw, rfl⟩
    have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hw.1, hw.2.le.trans htI.2⟩
    refine ⟨hdisc w ⟨hw.1, hwI.2⟩, fun h1 => (hlev w ?_ hw.2).not_ge hw.1⟩
    exact (S.mem_levels_of_two_le hm (hstrip hwI) (by norm_num)).1
      ((h.eventuallyEq _ ⟨(S.height_point_nonneg hm (hstrip hwI)).1, h1⟩
        (.inl (h.point_mem hm (hstrip hwI)))).self_of_nhds.symm.trans h1)
  · -- beyond: the component would reach the core
    obtain ⟨u, hu, htu, hu1⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show S.top b < 1 by linarith [htop.2]))).exists
    exact absurd (hu htu.ne' (mul_pos hpos (sub_pos.2 htu)))
      (notMem_above h hK hag hY hb hm (hstrip ⟨htI.1.trans htu.le, hu1.le⟩)
        (((S.re_slidRay_of_two_le hm (by norm_num) u).2).trans_lt htu))

variable [SigmaCompactSpace N]

/-- The screen is certified: a piece of a frame that agrees near what is kept, lying beside it,
reaches a core or holds a part of a two sided set that is kept, so is not negative. -/
theorem certifiedOn (h : S.IsSlid F₂ G σ ψ φ') (hK : S.keptOn F₂ φ' B ⊆ K)
    (hwit : ∀ b ∈ B, ∀ m ∈ S.slopes b, ∃ x ∈ Ico 0 (S.top b),
      (∀ l ∈ S.levels b, l < S.top b → l < x) ∧
      S.point b m '' ({5 / 2} ×ˢ Icc x (S.top b)) ⊆ K ∧
      ∃ V ⊆ K ∩ discSet P F₂.core F₂.disc, P.IsTwoSided φ' (S.screenOn F₂ φ' B) V ∧
        S.point b m (5 / 2, x) ∈ V)
    (hrest : ∀ z ∈ (K ∩ discSet P F₂.core F₂.disc) \ S.keptOn F₂ φ' B,
      (∃ V, P.IsTwoSided φ' (S.screenOn F₂ φ' B) V ∧ z ∈ V ∧
        V ⊆ K ∩ discSet P F₂.core F₂.disc) ∨
      ∃ W, IsPreconnected W ∧ z ∈ W ∧
        W ⊆ (K ∩ discSet P F₂.core F₂.disc) \ φ' ⁻¹' {1} ∧
        (closure W ∩ S.keptOn F₂ φ' B).Nonempty)
    (F' : Frame O P) (hag : F₂.AgreesNear F' K) (htr : F'.IsTransversal φ') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ' δ y},
      (∀ i, Disjoint (connectedComponentIn
        (discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ' δ y}) x) {y | F'.core i y = 0}) →
      (closure (connectedComponentIn (discSet P F'.core F'.disc \ φ' ⁻¹' {1}) x) ∩
        (K ∩ discSet P F'.core F'.disc)).Nonempty →
      2 ≤ (connectedComponentIn (discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ' δ y}) x ∩
        {y | P.cutHeight φ' δ y = 0 ∧ P.cutSign φ' y = 0}).ncard := by
  filter_upwards [htr.eventually_one_sided h.isSheet, self_mem_nhdsWithin]
    with δ hone (hδ : 0 < δ) x hx hfree ⟨z, hz, hzK, hzd⟩
  by_contra! hlt
  obtain ⟨hY, τ, hedge, hseen⟩ := hone x hx hfree hlt
  set A := discSet P F'.core F'.disc \ φ' ⁻¹' {1}
  set Y := connectedComponentIn A x
  have hxA : x ∈ A := ⟨hx.1, fun h1 => by
    have := hx.2
    simp [Piece.cutHeight, Piece.cutGauge, show φ' x = 1 from h1] at this
    linarith⟩
  have hdisc : ∀ {V : Set N}, V ⊆ K ∩ discSet P F₂.core F₂.disc →
      V ⊆ discSet P F'.core F'.disc := fun hV w hw =>
    (hag.2 w (hV hw).1).self_of_nhds.2 (hV hw).2
  have hmemY : ∀ w ∈ closure Y, w ∈ A → w ∈ Y := fun w hw hwA =>
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert w _)
      (insert_subset hw subset_closure)).subset_connectedComponentIn
      (.inr (mem_connectedComponentIn hxA))
      (insert_subset hwA (connectedComponentIn_subset _ _)) (mem_insert _ _)
  suffices hkey : ∃ v ∈ closure Y, v ∈ S.keptOn F₂ φ' B by
    obtain ⟨v, hv, hvk⟩ := hkey
    have hscreen : ∀ b ∈ B, ∀ m ∈ S.slopes b, v ∈ S.screenArc F₂ φ' b m → False :=
      fun b hb m hm hvA => by
        obtain ⟨x₀, hx₀, hlev, hseg, V, hVK, hV, hxV⟩ := hwit b hb m hm
        exact notMem_of_isTwoSided hV (hdisc hVK) hedge hseen hxV
          (point_mem_of_screenArc h hK hag htr hxA hY hb hm hx₀ hlev hseg hv hvA)
    simp only [keptOn, screenOn, mem_union, mem_iUnion] at hvk
    rcases hvk with ⟨b, hb, m, hm, hvA⟩ | ⟨b, hb, m, hm, q, ⟨hqs, hqa⟩, rfl⟩
    · exact hscreen b hb m hm hvA
    rcases hqa.eq_or_lt with heq | hlt'
    · exact hscreen b hb m hm (h.topArc_mem_screenArc hm hqs heq.symm)
    refine notMem_above h hK hag hY hb hm hqs hlt' (hmemY _ hv ⟨?_, h.ne_one_of_lt hm hqs hlt'⟩)
    exact (hag.2 _ (hK (.inr (mem_biUnion hb (mem_biUnion hm
      (mem_image_of_mem _ ⟨hqs, hqa⟩)))))).self_of_nhds.2 (h.point_mem hm hqs)
  by_cases hzk : z ∈ S.keptOn F₂ φ' B
  · exact ⟨z, hz, hzk⟩
  rcases hrest z ⟨⟨hzK, (hag.2 z hzK).self_of_nhds.1 hzd⟩, hzk⟩ with
    ⟨V, hV, hzV, hVK⟩ | ⟨W, hW, hzW, hWsub, v, hv, hvk⟩
  · exfalso
    have hVd := hdisc hVK
    by_cases hz1 : φ' z = 1
    · -- both sides are in the set, one of them is in the component
      obtain ⟨s, hs, hfr⟩ := exists_side h.isSheet hz hz1
      obtain ⟨w, ⟨hwV, hws⟩, hw⟩ :=
        ((((hV.sides z hzV hz1).2.resolve_left fun hzT => hzk (.inl hzT)) s hs).and_eventually
          (eventually_mem_of_side h.isSheet htr hxA hz hz1 hs hfr
            (mem_connectedComponentIn ⟨hzd, hz1⟩))).exists
      exact notMem_of_isTwoSided hV hVd hedge hseen hwV (hw (hVd hwV) hws)
    · exact notMem_of_isTwoSided hV hVd hedge hseen hzV (hmemY z hz ⟨hzd, hz1⟩)
  · have hWA : W ⊆ A := fun w hw =>
      ⟨(hag.2 w (hWsub hw).1.1).self_of_nhds.2 (hWsub hw).1.2, (hWsub hw).2⟩
    refine ⟨v, closure_mono ?_ hv, hvk⟩
    rw [show Y = _ from connectedComponentIn_eq (hmemY z hz (hWA hzW))]
    exact hW.subset_connectedComponentIn hzW hWA

end IsSlid

end Canon.Sutured.Frame.Slides

end
