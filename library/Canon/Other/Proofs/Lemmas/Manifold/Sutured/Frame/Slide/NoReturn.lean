import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Rays

/-!
# No return to the core

If no component of the sheet on the discs before the slides joins two levels of one core, then
after the slides the segments below the copies at `t = 5/2` meet no arc of the screen: an arc of
the screen followed from its copy outside the boxes stays in the old component of that copy's
segment, so it comes back to the strips at the top level only.

## Main definitions

* `Canon.Sutured.Frame.Slides.NoReturn`

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.segment_notMem_screen`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ} {q : ℝ × ℝ}

namespace Frame.Slides

/-- No component of the sheet on the discs before the slides joins two levels of one core. -/
def NoReturn (S : F.Slides φ) : Prop :=
  ∀ b, ∀ m ∈ S.slopes b, ∀ m' ∈ S.slopes b, ∀ x ∈ S.levels b, ∀ x' ∈ S.levels b,
    S.chart b (slidRay 0 m' (‖S.shape b ⟨-m', 1⟩‖⁻¹, x')) ∈
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
        (S.chart b (slidRay 0 m (‖S.shape b ⟨-m, 1⟩‖⁻¹, x))) → x' = x

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- The strips in one disc are those of one core. -/
theorem eq_of_mem_disc {b' : S.Index} {m' : ℝ} (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b')
    (hq : q ∈ slidStrip (S.shape b') m')
    (hD : S.point b' m' q ∈
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))) :
    b' = b := by
  obtain ⟨W, -, hWs, -, -, y, hyW, j, hj, hy⟩ := h.exists_preconnected_beyond hm
  obtain ⟨W', -, hWs', -, -, y', hyW', j', hj', hy'⟩ := h.exists_preconnected_beyond hm'
  rw [show connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b' m' (5 / 2, S.top b')) =
    connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) from
    (F₂.eq_of_mem_discs (h.disc_mem_discs hm') (h.point_mem_disc hm' hq)).symm.trans
      (F₂.eq_of_mem_discs (h.disc_mem_discs hm) hD)] at hWs'
  refine S.core_injective ?_
  rw [← hj, ← hj', F₂.eq_of_core_eq_zero_of_mem_disc (h.disc_mem_discs hm) (hWs hyW).1 hy
    (hWs' hyW').1 hy']

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The segment at `t = 5/2` meets no arc of the screen below the top. -/
theorem segment_notMem_screen (hret : S.NoReturn) (hm : m ∈ S.slopes b) {x : ℝ}
    (hx : x ∈ Ico 0 (S.top b)) : S.point b m (5 / 2, x) ∉ S.screen F₂ φ' := fun hmem => by
  obtain ⟨b', hmem⟩ := mem_iUnion.1 hmem
  obtain ⟨m₁, hm₁, hmem⟩ := mem_iUnion₂.1 hmem
  have htop := S.top_mem_Ioo b
  have hxst : ((5 / 2 : ℝ), x) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨hx.1, by linarith [hx.2, htop.2]⟩
  obtain rfl : b = b' := h.eq_of_mem_disc hm₁ hm hxst (h.screenArc_subset hm₁ hmem)
  have he := S.isSlideChart b
  have htopL := he.top_mem.1
  set K := S.screenArc F₂ φ' b m₁
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m₁ (5 / 2, S.top b))
  have hD := h.disc_mem_discs hm₁
  have hDs := F₂.subset_discSet hD
  obtain ⟨hst₁, ha₁⟩ := S.top_mem_slidStrip hm₁
  have hK := h.connectedComponentIn_top_eq_screenArc hm₁
  have hKd : ∀ z ∈ K, z ∈ discSet P F₂.core F₂.disc ∧ φ z = 1 := fun z hz => by
    obtain ⟨hzd, hz1⟩ := connectedComponentIn_subset _ _ hz
    exact ⟨hzd, (h.eventuallyEq z ⟨hzd.1.1, hz1⟩ (.inl hzd)).self_of_nhds.symm.trans hz1⟩
  have hloc : ∀ w ∈ K, ∀ U ∈ 𝓝 w, ∃ C, IsPreconnected C ∧ w ∈ C ∧ C ⊆ K ∩ U ∧
      ∀ᶠ y in 𝓝 w, y ∈ K → y ∈ C := fun w hw U hU => by
    simp only [K, ← hK] at hw ⊢
    obtain ⟨htd, ht1⟩ := connectedComponentIn_subset _ _ (h.topArc_mem_screenArc hm₁ hst₁ ha₁)
    exact F₂.exists_preconnected_nhd_arc h.isSheet hD h.isTransversal.off_cores
      (fun z hz => h.isTransversal.transverse z (hDs hz))
      (fun z hz => h.isTransversal.transverse_edge z (hDs hz))
      ⟨mem_connectedComponentIn htd, ht1⟩ (hK ▸ h.isTransversal.arcs _ htd ht1) hw hU
  -- the old component of the segment of the copy
  set A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
    (S.chart b (slidRay 0 m₁ (2, S.top b)))
  have htI : ∀ {s t : ℝ}, 2 ≤ t → t ≤ 3 → t ∈ Icc ‖S.shape b ⟨-s, 1⟩‖⁻¹ 3 := fun {s t} h2 h3 =>
    ⟨by linarith [(he.norm_ray_mem (m := s)).2.1], h3⟩
  have hseg : ∀ {s y t t' : ℝ}, s ∈ S.slopes b → y ∈ S.levels b →
      t ∈ Icc ‖S.shape b ⟨-s, 1⟩‖⁻¹ 3 → t' ∈ Icc ‖S.shape b ⟨-s, 1⟩‖⁻¹ 3 →
      S.chart b (slidRay 0 s (t, y)) ∈ A → S.chart b (slidRay 0 s (t', y)) ∈ A :=
    fun hs hy ht ht' hA => (connectedComponentIn_eq hA).ge (he.ray_mem_component hs hy ht ht')
  have hself : S.chart b (slidRay 0 m₁ (2, S.top b)) ∈ A :=
    mem_connectedComponentIn (connectedComponentIn_subset _ _
      (he.ray_mem_component hm₁ htopL (htI le_rfl (by norm_num)) (htI le_rfl (by norm_num))))
  have hjoin : ∀ {C : Set N}, IsPreconnected C → C ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} →
      ∀ {w}, w ∈ C → w ∈ A → C ⊆ A := fun hC hCs _ hwC hwA =>
    (hC.subset_connectedComponentIn hwC hCs).trans (connectedComponentIn_eq hwA).ge
  set T : ℝ → Set N := fun s =>
    S.point b s '' {q ∈ slidStrip (S.shape b) s | q.2 = S.arc b (slidRay (S.shift b) s q).1.re}
  set copies := ⋃ s ∈ S.slopes b, ⋃ _ : S.chart b (slidRay 0 s (2, S.top b)) ∈ A, T s
  set V := ((K ∩ A) \ S.boxes) ∪ (K ∩ copies)
  have hmemc : ∀ {s : ℝ}, s ∈ S.slopes b → S.chart b (slidRay 0 s (2, S.top b)) ∈ A →
      ∀ {z}, z ∈ T s → z ∈ copies := fun hs hA _ hz =>
    mem_iUnion₂.2 ⟨_, hs, mem_iUnion.2 ⟨hA, hz⟩⟩
  have hKc : IsClosed K := h.isClosed_screenArc hm₁
  have hcopies : IsClosed copies :=
    (S.slopes b).finite_toSet.isClosed_biUnion fun s hs => isClosed_iUnion_of_finite fun _ =>
      (((isCompact_slidStrip _ _).inter_right (isClosed_eq continuous_snd
        (he.contDiff_top.continuous.comp (Complex.continuous_re.comp (continuous_fst.comp
          (continuous_slidRay he.contDiff_profile.continuous s)))))).image_of_continuousOn
        ((S.continuousOn_point hs).mono inter_subset_left)).isClosed
  have hVc : IsClosed V := by
    refine closure_subset_iff_isClosed.1 fun z hz => ?_
    rw [closure_union, (hKc.inter hcopies).closure_eq] at hz
    refine hz.elim (fun hz => ?_) .inr
    have hzK : z ∈ K := hKc.closure_subset (closure_mono (fun _ h' => h'.1.1) hz)
    have hzA : G z = z → z ∈ A := fun hGz => by
      have hzF : z ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} :=
        ⟨(h.mem_discSet_iff_of_fixed hGz).1 (hKd z hzK).1, (hKd z hzK).2⟩
      exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert z A)
        (insert_subset (closure_mono (fun _ h' => h'.1.2) hz) subset_closure))
        |>.subset_connectedComponentIn (mem_insert_of_mem _ hself)
          (insert_subset hzF (connectedComponentIn_subset _ _)) (mem_insert _ _)
    by_cases hzb : z ∈ S.boxes
    swap
    · exact .inl ⟨⟨hzK, hzA (h.eq_of_notMem_boxes hzb).1⟩, hzb⟩
    obtain ⟨b'', p, hp, rfl⟩ := mem_iUnion.1 hzb
    have hp0 := ((S.isSlideChart b'').nonneg_iff hp).1 (hKd _ hzK).1.1.1
    obtain ⟨s, hs, hst, heq⟩ := h.exists_eq_point hp hp0 (hKd _ hzK).1
    have hpt : S.point b'' s (p.1.im, p.2) = S.chart b'' p := congrArg (S.chart b'') heq
    rw [← hpt] at hz hzK hzA ⊢
    obtain rfl : b'' = b := h.eq_of_mem_disc hm₁ hs hst (h.screenArc_subset hm₁ hzK)
    set t := p.1.im
    set y := p.2
    have hy1 : y < 1 := by
      have : y ≤ S.arc b'' (slidRay (S.shift b'') s (t, y)).1.re :=
        not_lt.1 fun hlt => h.ne_one_of_lt hs hst hlt (connectedComponentIn_subset _ _ hzK).2
      linarith [he.top_arc_le (slidRay (S.shift b'') s (t, y)).1.re, htop.2]
    rcases hst.1.2.lt_or_eq with ht3 | ht3
    · obtain ⟨w, ⟨⟨hwK, -⟩, hwb⟩, hw⟩ := ((mem_closure_iff_frequently.1 hz).and_eventually
        (h.eventually_eq_point hs hst ht3 hy1 univ_mem)).exists
      obtain ⟨p', hp', rfl⟩ := hw (hKd _ hwK).1
      exact absurd (mem_iUnion.2 ⟨b'', mem_image_of_mem _ (he.slidRay_mem hs hp'.1).1⟩) hwb
    · replace ht3 : t = 3 := ht3
      rw [ht3] at hst hzK hzA ⊢
      have hray : S.chart b'' (slidRay 0 s (3, y)) = S.point b'' s (3, y) := by
        rw [point, slidRay_of_two_le (by norm_num), slidRay_of_two_le (by norm_num)]
      have hA3 := hzA ((h.eventually_fixed hs hst).self_of_nhds)
      have hyL : y ∈ S.levels b'' :=
        (S.mem_levels_of_two_le hs hst (by norm_num)).1 (hKd _ hzK).2
      rw [← hray] at hA3
      have h₁ := hseg hs hyL (htI (by norm_num) le_rfl)
        (left_mem_Icc.2 (by linarith [(he.norm_ray_mem (m := s)).2.1])) hA3
      have h₂ := hseg hm₁ htopL (htI le_rfl (by norm_num))
        (left_mem_Icc.2 (by linarith [(he.norm_ray_mem (m := m₁)).2.1])) hself
      have hyt : y = S.top b'' := hret b'' m₁ hm₁ s hs (S.top b'') htopL y hyL
        ((connectedComponentIn_eq h₂).le h₁)
      refine .inr ⟨hzK, hmemc hs ?_ (mem_image_of_mem _ ⟨hst, ?_⟩)⟩
      · exact hyt ▸ hseg hs hyL (htI (by norm_num) le_rfl) (htI le_rfl (by norm_num)) hA3
      · exact hyt.trans (S.re_slidRay_of_two_le hs (by norm_num) y).2.symm
  have hVo : ∀ w ∈ V, ∀ᶠ y in 𝓝 w, y ∈ K → y ∈ V := by
    rintro w (⟨⟨hwK, hwA⟩, hwb⟩ | ⟨hwK, hwc⟩)
    · obtain ⟨C, hC, hwC, hCsub, hev⟩ := hloc w hwK _
        ((isClosed_boxes (S := S)).1.isOpen_compl.mem_nhds hwb)
      have hCA := hjoin hC (fun z hz => ⟨((h.eq_of_notMem_boxes (hCsub hz).2).2).1
        (hKd z (hCsub hz).1).1, (hKd z (hCsub hz).1).2⟩) hwC hwA
      filter_upwards [hev] with y hy hyK
      exact .inl ⟨⟨hyK, hCA (hy hyK)⟩, (hCsub (hy hyK)).2⟩
    obtain ⟨s, hs, hwc⟩ := mem_iUnion₂.1 hwc
    obtain ⟨hsA, ⟨t, y⟩, ⟨hst, ha⟩, rfl⟩ := mem_iUnion.1 hwc
    rcases hst.1.2.lt_or_eq with ht3 | ht3
    · filter_upwards [h.eventually_eq_point hs hst ht3
        (by linarith [he.top_arc_le (slidRay (S.shift b) s (t, y)).1.re, htop.2, ha])
        (he.eventually_mem_topArc hs hst ha)] with z hz hzK
      obtain ⟨q', ⟨hq', hq'a⟩, rfl⟩ := hz (hKd z hzK).1
      exact .inr ⟨hzK, hmemc hs hsA (mem_image_of_mem _ ⟨hq', hq'a hq' (hKd _ hzK).2⟩)⟩
    · replace ht3 : t = 3 := ht3
      subst ht3
      obtain rfl : y = S.top b := ha.trans (S.re_slidRay_of_two_le hs (by norm_num) y).2
      have hsrc := he.box_subset (he.slidRay_mem hs hst).1
      have hray : slidRay (S.shift b) s (3, S.top b) = slidRay 0 s (3, S.top b) := by
        rw [slidRay_of_two_le (by norm_num), slidRay_of_two_le (by norm_num)]
      have hwA : S.point b s (3, S.top b) ∈ A := by
        rw [point, hray]
        exact hseg hs htopL (htI le_rfl (by norm_num)) (htI (by norm_num) le_rfl) hsA
      obtain ⟨C, hC, hwC, hCsub, hev⟩ := hloc _ hwK _ (h.eventually_fixed hs hst)
      have hCd : C ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} := fun z hz =>
        ⟨(h.mem_discSet_iff_of_fixed (hCsub hz).2).1 (hKd z (hCsub hz).1).1,
          (hKd z (hCsub hz).1).2⟩
      have hCA := hjoin hC hCd hwC hwA
      have hbox : ∀ᶠ z in 𝓝 (S.point b s (3, S.top b)), z ∈ S.boxes →
          z ∈ discSet P F.core F.disc → φ z = 1 →
          ∃ u ∈ Icc (2 : ℝ) 3, S.chart b (slidRay 0 s (u, S.top b)) = z := by
        have him : ∀ᶠ p in 𝓝 (slidRay (S.shift b) s (3, S.top b)), 2 < (p : ℂ × ℝ).1.im :=
          (Complex.continuous_im.comp continuous_fst).continuousAt.eventually_const_lt
            (show (2 : ℝ) < 3 by norm_num)
        have hother := ((S.chart b).continuousAt hsrc).tendsto.eventually
          (eventually_notMem_box (he.slidRay_mem hs hst).1)
        have hsegment := hray ▸ he.eventually_mem_segment hs hst
        rw [point, ← (S.chart b).map_nhds_eq hsrc, eventually_map]
        filter_upwards [him, hother, hsegment, (S.chart b).open_source.mem_nhds hsrc]
          with p hp2 hpo hps hpsrc hpb hpd hp1
        obtain ⟨b'', p', hp', hpp⟩ := mem_iUnion.1 hpb
        obtain rfl : b'' = b := by_contra fun hne => hpo b'' hne ⟨p', hp', hpp⟩
        obtain rfl := (S.chart b'').injOn (he.box_subset hp') hpsrc hpp
        obtain ⟨hI, heq⟩ := hps hp' hpd hp1
        exact ⟨p'.1.im, ⟨hp2.le, hI.2⟩, congrArg (S.chart b'') heq⟩
      filter_upwards [hev, hbox] with z hzC hz hzK
      have hzC' := hzC hzK
      by_cases hzb : z ∈ S.boxes
      swap
      · exact .inl ⟨⟨hzK, hCA hzC'⟩, hzb⟩
      obtain ⟨u, hu, rfl⟩ := hz hzb (hCd hzC').1 (hKd z hzK).2
      have hust : (u, S.top b) ∈ slidStrip (S.shape b) s :=
        ⟨htI hu.1 hu.2, htop.1.le, by linarith [htop.2]⟩
      refine .inr ⟨hzK, hmemc hs hsA ⟨_, ⟨hust, ?_⟩, ?_⟩⟩
      · exact (S.re_slidRay_of_two_le hs hu.1 _).2.symm
      · exact (h.map_ray hs hust).symm.trans (hCsub hzC').2
  -- so the arc is all in it
  have hnot : S.point b m (5 / 2, x) ∉ V := by
    rintro (⟨-, hb⟩ | ⟨-, hc⟩)
    · exact hb (mem_iUnion.2 ⟨b, mem_image_of_mem _ (he.slidRay_mem hm hxst).1⟩)
    · obtain ⟨s, hs, hc⟩ := mem_iUnion₂.1 hc
      obtain ⟨-, q, ⟨hq, hqa⟩, heq⟩ := mem_iUnion.1 hc
      obtain ⟨-, rfl, rfl⟩ := eq_of_point_eq hs hq hm hxst heq
      exact hx.2.ne (hqa.trans (S.re_slidRay_of_two_le hs (by norm_num) x).2)
  obtain ⟨z, -, hzV, hzcl⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1})
      (x := S.point b m₁ (5 / 2, S.top b))) V (closure (K \ V)) hVc isClosed_closure
    (fun z hz => (em (z ∈ V)).imp id fun hzV => subset_closure ⟨hz, hzV⟩)
    ⟨_, h.topArc_mem_screenArc hm₁ hst₁ ha₁, .inr ⟨h.topArc_mem_screenArc hm₁ hst₁ ha₁,
      hmemc hm₁ hself (mem_image_of_mem _ ⟨hst₁, ha₁⟩)⟩⟩
    ⟨_, hmem, subset_closure ⟨hmem, hnot⟩⟩
  obtain ⟨w, ⟨hwK, hwV⟩, hw⟩ :=
    ((mem_closure_iff_frequently.1 hzcl).and_eventually (hVo z hzV)).exists
  exact hwV (hw hwK)

end IsSlid

end Frame.Slides

end Canon.Sutured

end
