import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Rays

/-!
# Push patterns in the boxes of slides

A push pattern in the box of a slide sits astride the copy of the top arc where that ends at the
edge: on the bottom face the part left of the sheet holds the mouth, so lies beyond the end of the
arc. So the lines of the pattern cross the sheet in the screen, and whatever the pattern adds to
the discs comes up to what is kept, off the sheet.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.pattern_touches_keptOn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {j : Fin F₂.card}
  {n : ℕ} {c : Fin n → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {B : Set S.Index}

namespace Frame.Slides.IsSlid

/-- The lines of a pattern cross the sheet in the screen. -/
private theorem line_mem_screen (h : S.IsSlid F₂ G σ ψ φ') (hb : b ∈ B) (hj : σ j = S.core b)
    (hp : F₂.HasPushPattern φ' j c e) (hbox : e '' pushBox ⊆ S.chart b '' slideBox (S.len b))
    {k : Fin n} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    e (⟨0, c k⟩, x) ∈ S.screenOn F₂ φ' B := by
  have he := S.isSlideChart b
  have hk : |c k| ≤ 1 := (hp.abs_lt k).le.trans (by norm_num)
  have hbot : ∀ u ∈ Icc (-2 : ℝ) 0, ∀ v ∈ Icc (-1 : ℝ) 1, ((⟨u, v⟩ : ℂ), (0 : ℝ)) ∈ pushBox :=
    fun u hu v hv => ⟨abs_le.2 ⟨hu.1, hu.2.trans two_pos.le⟩, abs_le.2 hv, by simp⟩
  -- the place on the slide of a point of the bottom face
  set Y : ℝ × ℝ → ℝ := fun w => ((S.chart b).symm (e (⟨w.1, w.2⟩, 0))).1.re with hYdef
  have hpre : ∀ u ∈ Icc (-2 : ℝ) 0, ∀ v ∈ Icc (-1 : ℝ) 1, ∃ p ∈ slideBox (S.len b),
      p.2 = 0 ∧ S.chart b p = e (⟨u, v⟩, 0) ∧ Y (u, v) = p.1.re := by
    intro u hu v hv
    obtain ⟨p, hps, hpe⟩ := hbox (mem_image_of_mem e (hbot u hu v hv))
    refine ⟨p, hps, (he.isLevelChart.eq_zero_iff _ (he.box_subset hps)).1 ?_, hpe, ?_⟩
    · rw [hpe]
      exact (hp.isLevelChart.eq_zero_iff _ (hp.box_subset (hbot u hu v hv))).2 rfl
    · simp only [hYdef, ← hpe, (S.chart b).left_inv (he.box_subset hps)]
  have hYc : ContinuousOn Y (Icc (-2) 0 ×ˢ Icc (-1) 1) := by
    have h1 : ContinuousOn (fun w : ℝ × ℝ => e (⟨w.1, w.2⟩, 0)) (Icc (-2) 0 ×ˢ Icc (-1) 1) :=
      e.continuousOn.comp ((Complex.equivRealProdCLM.symm.continuous).prodMk
        continuous_const).continuousOn fun w hw => hp.box_subset (hbot _ hw.1 _ hw.2)
    refine Complex.continuous_re.comp_continuousOn (continuous_fst.comp_continuousOn
      ((S.chart b).continuousOn_symm.comp h1 fun w hw => ?_))
    obtain ⟨p, hps, hpe⟩ := hbox (mem_image_of_mem e (hbot _ hw.1 _ hw.2))
    exact hpe ▸ (S.chart b).map_source (he.box_subset hps)
  have hsheet : ∀ {p}, p ∈ slideBox (S.len b) → p.2 = 0 →
      (φ' (S.chart b p) = 1 ↔ S.sheet b (0, p.1.re) = 0) := fun {p} hps h0 => by
    rw [h.eqOn_edge ((he.isLevelChart.eq_zero_iff _ (he.box_subset hps)).2 h0),
      he.sheet_iff p hps h0.ge, h0]
  -- left of the sheet the bottom face does not come to the end of the top arc
  have hne : ∀ u ∈ Ico (-2 : ℝ) 0, ∀ v ∈ Icc (-1 : ℝ) 1, Y (u, v) ≠ S.reach b := by
    intro u hu v hv hY
    obtain ⟨p, hps, h0, hpe, hYp⟩ := hpre u (Ico_subset_Icc_self hu) v hv
    obtain ⟨-, har, -⟩ := he.top_edge
    have hg : S.sheet b (0, S.reach b) = 0 := by
      refine (he.top_iff 0 (left_mem_Icc.2 zero_le_one) (S.reach b) ?_ ?_ har.le).2 har.symm
      · linarith [he.top_edge.1, he.one_le]
      · linarith [he.right_lt (y := S.shift b 0) (by norm_num)]
    have h1 : φ' (e (⟨u, v⟩, 0)) = 1 := hpe ▸ (hsheet hps h0).2 (by rw [← hYp, hY]; exact hg)
    exact hu.2.ne ((hp.sheet_iff _ (hbot u (Ico_subset_Icc_self hu) v hv) le_rfl).1 h1)
  -- it holds the mouth, which lies beyond
  have hmouth : ∃ u ∈ Ico (-2 : ℝ) 0, ∃ v ∈ Icc (-1 : ℝ) 1, S.reach b < Y (u, v) := by
    have hL := (he.profile_mem 0).1
    have hms : ((S.shift b 0 : ℂ), (0 : ℝ)) ∈ slideBox (S.len b) :=
      ⟨abs_le.2 ⟨show -S.len b ≤ S.shift b 0 by linarith [he.one_le, hL.1],
        show S.shift b 0 ≤ S.len b by linarith [hL.2]⟩, by simp, by simp⟩
    obtain ⟨j', hj', hle, -⟩ := h.box b _ hms le_rfl
    obtain rfl : j' = j := σ.injective (hj'.trans hj.symm)
    have hcore : 0 ≤ F₂.core j' (S.chart b ((S.shift b 0 : ℂ), 0)) := hle.2 (by simp)
    obtain ⟨p, hpp, hpe⟩ := hp.mouth_subset _
      ((he.isLevelChart.eq_zero_iff _ (he.box_subset hms)).2 rfl) hcore
    have hp0 : p.2 = 0 := (hp.isLevelChart.eq_zero_iff _ (hp.box_subset hpp)).1
      (hpe ▸ (he.isLevelChart.eq_zero_iff _ (he.box_subset hms)).2 rfl)
    obtain ⟨-, -, hl, hr⟩ := hp.core_left j' p hpp hp0.ge (hpe ▸ hcore)
    refine ⟨p.1.re, ⟨by linarith, by linarith⟩, p.1.im, abs_le.1 hpp.2.1, ?_⟩
    have hY : Y (p.1.re, p.1.im) = S.shift b 0 := by
      rw [hYdef]
      simp only
      rw [show ((⟨p.1.re, p.1.im⟩ : ℂ), (0 : ℝ)) = p from Prod.ext rfl hp0.symm, hpe,
        (S.chart b).left_inv (he.box_subset hms), Complex.ofReal_re]
    rw [hY]
    exact he.right_lt (by norm_num)
  have hgt : ∀ u ∈ Ico (-2 : ℝ) 0, ∀ v ∈ Icc (-1 : ℝ) 1, S.reach b < Y (u, v) := by
    intro u hu v hv
    obtain ⟨u₀, hu₀, v₀, hv₀, hY₀⟩ := hmouth
    by_contra! hle
    obtain ⟨w, hw, hw'⟩ := (isPreconnected_Ico.prod isPreconnected_Icc).intermediate_value
      (mk_mem_prod hu hv) (mk_mem_prod hu₀ hv₀)
      (hYc.mono (prod_mono Ico_subset_Icc_self Subset.rfl)) ⟨hle, hY₀.le⟩
    exact hne _ hw.1 _ hw.2 hw'
  have h00 : ((0, c k) : ℝ × ℝ) ∈ Icc (-2 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨by norm_num, le_rfl⟩, abs_le.1 hk⟩
  have hge : S.reach b ≤ Y (0, c k) := by
    have hcl : ((0, c k) : ℝ × ℝ) ∈ closure (Ico (-2 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) := by
      rw [closure_prod_eq, closure_Ico (by norm_num), closure_Icc]
      exact h00
    have hmem := ((hYc _ h00).mono (prod_mono Ico_subset_Icc_self Subset.rfl)).mem_closure_image hcl
    exact closure_minimal (image_subset_iff.2 fun w hw => (hgt _ hw.1 _ hw.2).le) isClosed_Ici hmem
  -- so the line starts on the copy of the top arc
  have hline : ∀ y ∈ Icc (0 : ℝ) 1, ((⟨0, c k⟩ : ℂ), y) ∈ pushBox := fun y hy =>
    ⟨by simp, hk, abs_le.2 ⟨by linarith [hy.1], hy.2⟩⟩
  have hγ : (fun y => e (⟨0, c k⟩, y)) '' Icc 0 1 ⊆
      discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hp.disc_iff _ (hline y hy) hy.1 (show -(1 / 2) ≤ (0 : ℝ) by norm_num)).2 ⟨k, rfl⟩,
      (hp.sheet_iff _ (hline y hy) hy.1).2 rfl⟩
  obtain ⟨p, hps, h0, hpe, hY⟩ := hpre 0 h00.1 _ h00.2
  have h0m := mem_image_of_mem (fun y => e (⟨0, c k⟩, y)) (left_mem_Icc.2 zero_le_one)
  obtain ⟨m, hm, hq, heq⟩ := h.exists_eq_point hps h0.ge (hpe ▸ (hγ h0m).1)
  have hpt : S.point b m (p.1.im, p.2) = e (⟨0, c k⟩, 0) := by rw [point, heq, hpe]
  have hre : (slidRay (S.shift b) m (p.1.im, p.2)).1.re = p.1.re := by rw [heq]
  have hle : S.arc b (slidRay (S.shift b) m (p.1.im, p.2)).1.re ≤ p.2 := by
    rw [hre, h0]
    exact (he.antitone_top (hY ▸ hge)).trans he.top_edge.2.1.le
  have hφ : φ (S.point b m (p.1.im, p.2)) = 1 := by
    rw [← h.eqOn_edge ((S.height_point_nonneg hm hq).2.2 h0), hpt]
    exact (hγ h0m).2
  have hmem := h.topArc_mem_screenArc hm hq ((he.sheet_slidRay_iff hm hq hle).1 hφ)
  rw [hpt] at hmem
  refine mem_biUnion hb (mem_biUnion hm ?_)
  rw [screenArc, connectedComponentIn_eq hmem]
  exact (isPreconnected_Icc.image _ (e.continuousOn.comp (Continuous.prodMk continuous_const
    continuous_id).continuousOn fun y hy => hp.box_subset (hline y hy)
      )).subset_connectedComponentIn h0m hγ (mem_image_of_mem _ hx)

/-- A point at a core in the box of a slide lies on the strip beyond the copy, so is kept. -/
private theorem mem_keptOn_of_core (h : S.IsSlid F₂ G σ ψ φ') (hb : b ∈ B)
    (hj : σ j = S.core b) {p : ℂ × ℝ}
    (hps : p ∈ slideBox (S.len b)) (h0 : 0 ≤ p.2)
    (hd : S.chart b p ∈ discSet P F₂.core F₂.disc) (hy : F₂.core j (S.chart b p) = 0) :
    S.chart b p ∈ S.keptOn F₂ φ' B := by
  have he := S.isSlideChart b
  obtain ⟨j', hj', -, hzero, -⟩ := h.box b p hps h0
  obtain rfl : j' = j := σ.injective (hj'.trans hj.symm)
  obtain ⟨m, hm, hq, heq⟩ := h.exists_eq_point hps h0 hd
  have hn := hzero.1 hy
  obtain ⟨hpos, h1, -⟩ := he.norm_ray_mem (m := m)
  -- the ray meets the core once only
  have ht : p.1.im = ‖S.shape b ⟨-m, 1⟩‖⁻¹ := by
    have him : |p.1.im| < 1 := by simpa using (he.core_small _ hn.le).2
    have heq' : p.1 - S.shift b p.2 = p.1.im • (⟨-m, 1⟩ : ℂ) := Complex.ext (by
      conv_lhs => rw [← heq]
      simp [slidRay, Real.smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ 2 - p.1.im by linarith [(abs_lt.1 him).2])]
      ring) (by simp)
    rw [heq', map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos.trans_le hq.1.1)] at hn
    exact eq_inv_of_mul_eq_one_left hn
  have hlt := he.lt_of_eq_norm_inv hm hq.2
  rw [← ht] at hlt
  exact .inr (mem_biUnion hb (mem_biUnion hm ⟨(p.1.im, p.2), ⟨hq, hlt.le⟩,
    congrArg (S.chart b) heq⟩))

/-- Above the edge left of the sheet, the pattern runs to a kept point at the core. -/
private theorem exists_left_path (h : S.IsSlid F₂ G σ ψ φ') (hb : b ∈ B)
    (hj : σ j = S.core b)
    (hp : F₂.HasPushPattern φ' j c e) (hbox : e '' pushBox ⊆ S.chart b '' slideBox (S.len b))
    {p : ℂ × ℝ} (hpb : p ∈ pushBox) (h0 : 0 < p.2) (hre : p.1.re < 0)
    (hd : e p ∈ discSet P F₂.core F₂.disc) :
    ∃ W, IsPreconnected W ∧ e p ∈ W ∧
      W ⊆ (e '' pushBox ∩ P.side ∩ discSet P F₂.core F₂.disc) \ φ' ⁻¹' {1} ∧
      (W ∩ S.keptOn F₂ φ' B).Nonempty := by
  obtain ⟨y, hy, hjoin⟩ := hp.reach p hpb h0 hre hd
  refine ⟨range hjoin.somePath, (isConnected_range hjoin.somePath.continuous).isPreconnected,
    ⟨0, hjoin.somePath.source⟩, ?_, y, ⟨1, hjoin.somePath.target⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨hzd, q, ⟨hq, hq0, hqx⟩, hqe⟩ := hjoin.somePath_mem t
    rw [← hqe] at hzd ⊢
    exact ⟨⟨⟨mem_image_of_mem e hq, hzd.1.1⟩, hzd⟩, fun h1 =>
      hqx.ne ((hp.sheet_iff q hq hq0.le).1 h1)⟩
  · obtain ⟨hyd, q, ⟨hq, hq0, -⟩, rfl⟩ := hjoin.target_mem
    obtain ⟨p', hps, hpe⟩ := hbox (mem_image_of_mem e hq)
    rw [← hpe] at hy hyd ⊢
    refine h.mem_keptOn_of_core hb hj hps ?_ hyd hy
    exact ((S.isSlideChart b).nonneg_iff hps).1 hyd.1.1

/-- What a push pattern in a slide box adds to the discs touches what is kept, off the sheet where
it is not kept itself. -/
theorem pattern_touches_keptOn (h : S.IsSlid F₂ G σ ψ φ') (hb : b ∈ B) (hj : σ j = S.core b)
    (hp : F₂.HasPushPattern φ' j c e) (hbox : e '' pushBox ⊆ S.chart b '' slideBox (S.len b))
    {z : N} (hz : z ∈ e '' pushBox ∩ P.side ∩ discSet P F₂.core F₂.disc) :
    ∃ W, IsPreconnected W ∧ z ∈ W ∧
      W ⊆ (S.keptOn F₂ φ' B ∪ e '' pushBox ∩ P.side) ∩ discSet P F₂.core F₂.disc ∧
      (closure W ∩ S.keptOn F₂ φ' B).Nonempty ∧
      (z ∉ S.keptOn F₂ φ' B → Disjoint W (φ' ⁻¹' {1})) := by
  by_cases hk : z ∈ S.keptOn F₂ φ' B
  · exact ⟨{z}, isPreconnected_singleton, rfl, singleton_subset_iff.2 ⟨.inl hk, hz.2⟩,
      ⟨z, subset_closure rfl, hk⟩, fun h' => absurd hk h'⟩
  suffices ∃ W, IsPreconnected W ∧ z ∈ W ∧
      W ⊆ (e '' pushBox ∩ P.side ∩ discSet P F₂.core F₂.disc) \ φ' ⁻¹' {1} ∧
      (closure W ∩ S.keptOn F₂ φ' B).Nonempty by
    obtain ⟨W, hW, hzW, hsub, hne⟩ := this
    exact ⟨W, hW, hzW, fun w hw => ⟨.inr (hsub hw).1.1, (hsub hw).1.2⟩, hne,
      fun _ => disjoint_left.2 fun w hw => (hsub hw).2⟩
  obtain ⟨⟨⟨p, hpb, rfl⟩, hside⟩, hd⟩ := hz
  have hnonneg : ∀ w ∈ pushBox, e w ∈ P.side → 0 ≤ w.2 := fun w hw hside => not_lt.1 fun hlt =>
    (show 0 ≤ P.height (e w) from hside).eq_or_lt.elim
      (fun h' => hlt.ne ((hp.isLevelChart.eq_zero_iff _ (hp.box_subset hw)).1 h'.symm))
      fun h' => hlt.not_gt ((hp.isLevelChart.pos_iff _ (hp.box_subset hw)).1 h')
  have hps := hp.box_subset hpb
  have h0 := hnonneg p hpb hside
  obtain ⟨him, hlo⟩ := hp.disc_narrow p hpb h0 hd
  rcases lt_trichotomy p.1.re 0 with hre | hre | hre
  · rcases h0.eq_or_lt with hp0 | hp0
    · -- from the edge the strip rises into the box
      obtain ⟨p', hps', hpe⟩ := hbox (mem_image_of_mem e hpb)
      have he := S.isSlideChart b
      have h0' : p'.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hps')).1
        (hpe ▸ (hp.isLevelChart.eq_zero_iff _ hps).2 hp0.symm)
      obtain ⟨m, hm, hq, heq⟩ := h.exists_eq_point hps' h0'.ge (hpe ▸ hd)
      rw [h0'] at hq heq
      set B : Set (ℂ × ℝ) := e.source ∩ {w : ℂ × ℝ | |w.1.im| < 1 ∧ w.1.re ∈ Ioo (-2 : ℝ) 0 ∧
        |w.2| < 1}
      have hB : IsOpen B := e.open_source.inter
        ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
          ((isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
            (isOpen_lt continuous_snd.abs continuous_const)))
      have hpt : S.point b m (p'.1.im, 0) = e p := by rw [point, heq, hpe]
      have hU : e '' B ∈ 𝓝 (S.point b m (p'.1.im, 0)) :=
        (e.isOpen_image_of_subset_source hB inter_subset_left).mem_nhds
          ⟨p, ⟨hps, him.trans (by norm_num), ⟨by linarith, hre⟩, by simp [← hp0]⟩, hpt.symm⟩
      have hcont : ContinuousWithinAt (fun x => S.point b m (p'.1.im, x)) (Icc 0 1) 0 :=
        ((S.continuousOn_point hm).comp (Continuous.prodMk continuous_const
          continuous_id).continuousOn fun x hx => ⟨hq.1, hx⟩) 0 (left_mem_Icc.2 zero_le_one)
      obtain ⟨ε, hε, hεU⟩ := (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one' ℝ) ▸ hcont hU :
        (fun x => S.point b m (p'.1.im, x)) ⁻¹' (e '' B) ∈ 𝓝[≥] (0 : ℝ)) |>
          mem_nhdsGE_iff_exists_Icc_subset.1
      set ε' := min ε 1
      have hε' : 0 < ε' := lt_min hε one_pos
      have hseg : ∀ x ∈ Icc 0 ε', (p'.1.im, x) ∈ slidStrip (S.shape b) m ∧
          ∃ w ∈ B, e w = S.point b m (p'.1.im, x) := fun x hx =>
        ⟨⟨hq.1, hx.1, hx.2.trans (min_le_right _ _)⟩, hεU ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩
      have hin : (fun x => S.point b m (p'.1.im, x)) '' Icc 0 ε' ⊆
          (e '' pushBox ∩ P.side ∩ discSet P F₂.core F₂.disc) \ φ' ⁻¹' {1} := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hxs, w, ⟨hws, hw1, hw2, hw3⟩, hwe⟩ := hseg x hx
        have hside' := (S.height_point_nonneg hm hxs).1
        have hwb : w ∈ pushBox := ⟨abs_le.2 ⟨hw2.1.le, by linarith [hw2.2]⟩, hw1.le, hw3.le⟩
        refine ⟨⟨⟨⟨w, hwb, hwe⟩, hside'⟩, h.point_mem hm hxs⟩, fun h1 => ?_⟩
        have hw0 := hnonneg w hwb (hwe.symm ▸ hside')
        exact hw2.2.ne ((hp.sheet_iff w hwb hw0).1 (hwe.symm ▸ h1))
      obtain ⟨hqs, w, ⟨hws, hw1, hw2, hw3⟩, hwe⟩ := hseg ε' ⟨hε'.le, le_rfl⟩
      have hw0 : 0 < w.2 := by
        refine (hp.isLevelChart.pos_iff _ hws).1 ?_
        rw [hwe]
        obtain ⟨h1, h2⟩ := S.height_point_nonneg hm hqs
        exact h1.lt_of_ne fun h' => hε'.ne' (h2.1 h'.symm)
      obtain ⟨W, hW, hwW, hsub, y, hy, hyk⟩ := h.exists_left_path hb hj hp hbox
        (⟨abs_le.2 ⟨hw2.1.le, by linarith [hw2.2]⟩, hw1.le, hw3.le⟩ : w ∈ pushBox) hw0 hw2.2
        (hwe ▸ h.point_mem hm hqs)
      have hWε : S.point b m (p'.1.im, ε') ∈ W := hwe ▸ hwW
      refine ⟨(fun x => S.point b m (p'.1.im, x)) '' Icc 0 ε' ∪ W, IsPreconnected.union _
        (mem_image_of_mem _ (right_mem_Icc.2 hε'.le)) hWε
        (isPreconnected_Icc.image _ ((S.continuousOn_point hm).comp (Continuous.prodMk
          continuous_const continuous_id).continuousOn fun x hx => (hseg x hx).1)) hW,
        .inl ⟨0, ⟨le_rfl, hε'.le⟩, hpt⟩, union_subset hin hsub,
        y, subset_closure (.inr hy), hyk⟩
    · obtain ⟨W, hW, hpW, hsub, y, hy, hyk⟩ := h.exists_left_path hb hj hp hbox hpb hp0 hre hd
      exact ⟨W, hW, hpW, hsub, y, subset_closure hy, hyk⟩
  · -- on the sheet the point would be in the screen
    obtain ⟨k, hc⟩ := (hp.disc_iff p hpb h0 (by linarith)).1 hd
    refine absurd (.inl ?_) hk
    rw [show p = ((⟨0, c k⟩ : ℂ), p.2) from Prod.ext (Complex.ext hre hc.symm) rfl]
    exact h.line_mem_screen hb hj hp hbox ⟨h0, (abs_le.1 hpb.2.2).2⟩
  · -- right of the sheet the line runs back to the screen
    obtain ⟨k, hc⟩ := (hp.disc_iff p hpb h0 (by linarith)).1 hd
    set line : ℝ → N := fun s => e (⟨s, p.1.im⟩, p.2)
    have hmem : ∀ s ∈ Icc 0 p.1.re, ((⟨s, p.1.im⟩ : ℂ), p.2) ∈ pushBox := fun s hs =>
      ⟨abs_le.2 ⟨by linarith [hs.1], hs.2.trans (abs_le.1 hpb.1).2⟩, hpb.2.1, hpb.2.2⟩
    have hcont : ContinuousOn line (Icc 0 p.1.re) := e.continuousOn.comp
      ((Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk continuous_id
        continuous_const)).prodMk continuous_const).continuousOn fun s hs =>
          hp.box_subset (hmem s hs)
    refine ⟨line '' Ioc 0 p.1.re, isPreconnected_Ioc.image _ (hcont.mono Ioc_subset_Icc_self),
      ⟨p.1.re, ⟨hre, le_rfl⟩, rfl⟩, ?_, line 0, ?_, .inl ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      have hb := hmem s (Ioc_subset_Icc_self hs)
      have hdisc : line s ∈ discSet P F₂.core F₂.disc :=
        (hp.disc_iff _ hb h0 (by linarith [hs.1] : -(1 / 2) ≤ s)).2 ⟨k, hc⟩
      exact ⟨⟨⟨mem_image_of_mem e hb, hdisc.1.1⟩, hdisc⟩,
        fun h1 => hs.1.ne' ((hp.sheet_iff _ hb h0).1 h1)⟩
    · exact ((hcont 0 (left_mem_Icc.2 hre.le)).mono Ioc_subset_Icc_self).mem_closure_image
        (by rw [closure_Ioc hre.ne]; exact left_mem_Icc.2 hre.le)
    · show e (⟨0, p.1.im⟩, p.2) ∈ S.screenOn F₂ φ' B
      rw [← hc]
      exact h.line_mem_screen hb hj hp hbox ⟨h0, (abs_le.1 hpb.2.2).2⟩

end Frame.Slides.IsSlid

end Canon.Sutured

end
