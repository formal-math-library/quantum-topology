import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.ArcSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.NoReturn

/-!
# The sides of the arcs of the screen

After the slides each arc of the screen separates the strip below its copy of a top arc from the
cores, if none returns to the core. So the screen stays out of these strips, the body misses the
far sides, different arcs have disjoint far sides, and the body meets no suture in a box.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.point_notMem_screen`
* `Canon.Sutured.Frame.Slides.IsSlid.disjoint_body_farSide`
* `Canon.Sutured.Frame.Slides.IsSlid.disjoint_farSide`
* `Canon.Sutured.Frame.Slides.IsSlid.body_inter_sutures_subset`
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

/-- Near a point off a closed set the discs stay in one component off it. -/
private theorem eventually_mem_component [IsManifold (𝓡 3) ∞ N] {A : Set N} (hA : IsClosed A)
    {w : N} (hw : w ∈ discSet P F₂.core F₂.disc \ A) :
    ∀ᶠ z in 𝓝 w, z ∈ discSet P F₂.core F₂.disc →
      z ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ A) w := by
  obtain ⟨W, hW, hwW, hWU, hconn, -⟩ :=
    F₂.exists_disc_box hw.1 (hA.isOpen_compl.mem_nhds hw.2)
  filter_upwards [hW.mem_nhds hwW] with z hz hzd
  exact hconn.subset_connectedComponentIn ⟨hwW, hw.1⟩ (fun p hp =>
    show p ∈ discSet P F₂.core F₂.disc \ A from ⟨hp.2, hWU hp.1⟩) ⟨hz, hzd⟩

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable (hret : S.NoReturn)
include hret

/-- The screen stays out of the strips below the copies, which are on the far sides. -/
theorem point_notMem_screen (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m)
    (ha : q.2 < S.arc b (slidRay (S.shift b) m q).1.re) :
    S.point b m q ∉ S.screen F₂ φ' ∧ S.point b m q ∈ S.farSide F₂ φ' b m := by
  have he := S.isSlideChart b
  have key : ∀ q ∈ slidStrip (S.shape b) m, q.2 < S.arc b (slidRay (S.shift b) m q).1.re →
      S.point b m q ∉ S.screen F₂ φ' := by
    intro q hq ha hmem
    have htop : q.2 < S.top b := ha.trans_le (he.top_arc_le _)
    obtain ⟨b', hmem'⟩ := mem_iUnion.1 hmem
    obtain ⟨m', hm', hmem'⟩ := mem_iUnion₂.1 hmem'
    set K := S.screenArc F₂ φ' b' m'
    have hK1 : ∀ z ∈ K, φ z = 1 := fun z hz => by
      obtain ⟨hzd, hz1⟩ := connectedComponentIn_subset _ _ hz
      exact (h.eventuallyEq z ⟨hzd.1.1, hz1⟩ (.inl hzd)).self_of_nhds.symm.trans hz1
    have hsub : K ⊆ S.screen F₂ φ' := fun z hz =>
      mem_iUnion.2 ⟨b', mem_iUnion₂.2 ⟨m', hm', hz⟩⟩
    -- from the time `5/2` on the sheet below the copy runs back to the segment there
    rcases le_or_gt (5 / 2) q.1 with ht | ht
    · have hlev := (S.mem_levels_of_two_le hm hq (by linarith)).1 (hK1 _ hmem')
      have hseg : Icc (5 / 2 : ℝ) q.1 ×ˢ {q.2} ⊆ slidStrip (S.shape b) m := fun p hp =>
        ⟨⟨by linarith [hp.1.1, (he.norm_ray_mem (m := m)).2.1], hp.1.2.trans hq.1.2⟩,
          by rw [show p.2 = q.2 from hp.2]; exact hq.2⟩
      refine h.segment_notMem_screen hret hm ⟨hq.2.1, htop⟩ (hsub ?_)
      refine h.subset_screenArc hm'
        ((isPreconnected_Icc.prod isPreconnected_singleton).image _
          ((S.continuousOn_point hm).mono hseg)) ?_
        (mem_image_of_mem _ ⟨right_mem_Icc.2 ht, rfl⟩) hmem'
        (mem_image_of_mem _ ⟨left_mem_Icc.2 ht, rfl⟩)
      rintro _ ⟨⟨t, x⟩, ⟨htI, rfl⟩, rfl⟩
      exact ⟨h.point_mem hm (hseg ⟨htI, rfl⟩),
        (S.mem_levels_of_two_le hm (hseg ⟨htI, rfl⟩) (by linarith [htI.1])).2 hlev⟩
    set C := {p ∈ slidStrip (S.shape b) m |
      p.2 < S.arc b (slidRay (S.shift b) m p).1.re ∧ p.1 ≤ 5 / 2 ∧ S.point b m p ∈ K}
    have hlt : ∀ p ∈ C, p.1 < 5 / 2 := fun p ⟨hp, hpa, hp52, hpK⟩ =>
      hp52.lt_of_ne fun heq => h.segment_notMem_screen hret hm
        ⟨hp.2.1, hpa.trans_le (he.top_arc_le _)⟩ (hsub (by rwa [← heq]))
    have hKc : IsClosed K :=
      h.isClosed_screenArc hm'
    have hCc : IsCompact C := by
      refine (isCompact_slidStrip _ _).of_isClosed_subset
        (closure_subset_iff_isClosed.1 fun p hp => ?_) fun p hp => hp.1
      have hps : p ∈ slidStrip (S.shape b) m :=
        (isCompact_slidStrip _ _).isClosed.closure_subset (closure_mono (fun _ h => h.1) hp)
      have hre : Continuous fun r : ℝ × ℝ => S.arc b (slidRay (S.shift b) m r).1.re :=
        he.contDiff_top.continuous.comp (Complex.continuous_re.comp
          (continuous_fst.comp (continuous_slidRay he.contDiff_profile.continuous m)))
      refine ⟨hps, ?_, closure_minimal (fun r hr => hr.2.2.1)
        (isClosed_le continuous_fst continuous_const) hp, hKc.closure_subset
          ((S.continuousOn_point hm p hps).mono (fun _ h => h.1) |>.mem_closure hp
            fun r hr => hr.2.2.2)⟩
      refine lt_of_le_of_ne (closure_minimal (fun r hr => hr.2.1.le)
        (isClosed_le continuous_snd hre) hp) fun heq => ?_
      obtain ⟨r, hr, hrC⟩ := ((he.eventually_mem_topArc hm hps heq).and_frequently
        (mem_closure_iff_frequently.1 hp)).exists
      exact hrC.2.1.ne (hr hrC.1 (hK1 _ hrC.2.2.2))
    set A := S.point b m '' C
    have hAc : IsClosed A :=
      (hCc.image_of_continuousOn ((S.continuousOn_point hm).mono fun _ h => h.1)).isClosed
    -- but the arc has points off that part of the strip
    obtain ⟨hst', ha'⟩ := S.top_mem_slidStrip hm'
    have hout : S.point b' m' (5 / 2, S.top b') ∉ A := by
      rintro ⟨p, hpC, heq⟩
      have hmem₁ := (he.slidRay_mem hm hpC.1).1
      have hmem₂ := ((S.isSlideChart b').slidRay_mem hm' hst').1
      by_cases hbb : b = b'
      · subst hbb
        have := congrArg (fun r : ℂ × ℝ => r.1.im)
          ((S.chart b).injOn (he.box_subset hmem₁) (he.box_subset hmem₂) heq)
        simp [slidRay] at this
        linarith [hlt p hpC]
      · exact (S.pairwise_disjoint hbb).le_bot
          ⟨⟨_, hmem₁, heq⟩, mem_image_of_mem _ hmem₂⟩
    obtain ⟨z, hzK, hzA, hzB⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1})
        (x := S.point b' m' (5 / 2, S.top b'))) A (closure (K \ A)) hAc isClosed_closure
      (fun z hz => (em (z ∈ A)).imp id fun hzA => subset_closure ⟨hz, hzA⟩)
      ⟨_, hmem', mem_image_of_mem _ ⟨hq, ha, ht.le, hmem'⟩⟩
      ⟨_, h.topArc_mem_screenArc hm' hst' ha',
        subset_closure ⟨h.topArc_mem_screenArc hm' hst' ha', hout⟩⟩
    obtain ⟨p, hpC, rfl⟩ := hzA
    have hre : Continuous fun r : ℝ × ℝ => S.arc b (slidRay (S.shift b) m r).1.re :=
      he.contDiff_top.continuous.comp (Complex.continuous_re.comp
        (continuous_fst.comp (continuous_slidRay he.contDiff_profile.continuous m)))
    obtain ⟨w, hw, hwK, hwA⟩ := ((h.eventually_eq_point hm hpC.1 (by linarith [hlt p hpC])
      (hpC.2.1.trans_le (he.top_arc_le _) |>.trans (by linarith [(S.top_mem_Ioo b).2]))
      (((isOpen_lt continuous_snd hre).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
        (⟨hpC.2.1, hlt p hpC⟩ : p ∈ _ ∩ {r : ℝ × ℝ | r.1 < 5 / 2}))).and_frequently
      (mem_closure_iff_frequently.1 hzB)).exists
    obtain ⟨p', ⟨hp', hp'a, hp't⟩, rfl⟩ := hw (connectedComponentIn_subset _ _ hwK).1
    exact hwA (mem_image_of_mem _ ⟨hp', hp'a, le_of_lt hp't, hwK⟩)
  refine ⟨key q hq ha, ?_⟩
  have hbot : ((5 / 2 : ℝ), (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨le_rfl, zero_le_one⟩
  refine ((he.isPreconnected_below hm).image (S.point b m)
    ((S.continuousOn_point hm).mono fun _ h => h.1)).subset_connectedComponentIn
    (mem_image_of_mem _ ⟨hbot, ?_⟩) ?_ (mem_image_of_mem _ ⟨hq, ha⟩)
  · rw [(S.re_slidRay_of_two_le hm (by norm_num) 0).2]
    exact (S.top_mem_Ioo b).1
  · rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩
    exact ⟨h.point_mem hm hp, fun hK => key p hp hpa
      (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, hK⟩⟩)⟩

/-- The far side of an arc of the screen meets neither the strip beyond the copy nor the bottom of
its disc. -/
theorem disjoint_farSide_of_beyond (hm : m ∈ S.slopes b) {W : Set N} (hW : IsPreconnected W)
    (hWs : W ⊆ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) \
      φ' ⁻¹' {1})
    (hWa : S.point b m '' {q ∈ slidStrip (S.shape b) m |
      S.arc b (slidRay (S.shift b) m q).1.re < q.2} ⊆ W) :
    Disjoint W (S.farSide F₂ φ' b m) := disjoint_left.2 fun w hwW hw => by
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  set K := S.screenArc F₂ φ' b m
  set Y := S.farSide F₂ φ' b m
  have hD := h.disc_mem_discs hm
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  have hWY : W ⊆ Y := by
    rw [show Y = connectedComponentIn (discSet P F₂.core F₂.disc \ K) w from
      connectedComponentIn_eq hw]
    exact hW.subset_connectedComponentIn hwW fun z hz => ⟨F₂.subset_discSet hD (hWs hz).1,
      fun hzK => (hWs hz).2 (connectedComponentIn_subset _ _ hzK).2⟩
  have hY : Y ⊆ discSet P F₂.core F₂.disc \ K := connectedComponentIn_subset _ _
  have hYD : Y ⊆ D := fun z hz => by
    exact (F₂.eq_of_mem_discs hD (hWs hwW).1).le
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hw
        (fun z hz => (hY hz).1) hz)
  obtain ⟨H, hH, hH0, hHev, -⟩ := h.isTransversal.exists_sideFun h.isSheet hD
    (show S.point b m (5 / 2, S.top b) ∈ D ∩ φ' ⁻¹' {1} from
      ⟨h.point_mem_disc hm hst, (h.topArc_mem_screen hm hst ha).1⟩)
  rw [h.connectedComponentIn_top_eq_screenArc hm] at hH0 hHev
  have htop := S.top_mem_Ioo b
  have hev : ∀ᶠ y in 𝓝[≠] S.top b, y ∈ Icc (0 : ℝ) 1 →
      H (S.point b m (5 / 2, y)) = (φ' (S.point b m (5 / 2, y))).im := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 ?_)
    exact (tendsto_nhdsWithin_iff.2 ⟨((S.continuousOn_point hm).comp (by fun_prop)
      fun y hy => S.mem_slidStrip hy) (S.top b) ⟨htop.1.le, by linarith [htop.2]⟩,
      eventually_nhdsWithin_of_forall fun y hy => h.point_mem_disc hm
        (S.mem_slidStrip hy)⟩).eventually (hHev _ (h.topArc_mem_screenArc hm hst ha))
  obtain ⟨s, hs⟩ := (S.isSlideChart b).climbs
  have hcl := h.eventually_climb hs hm ⟨htop.1.le, by linarith [htop.2]⟩
    (h.topArc_mem_screen hm hst ha).1
  obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := (((hcl.and hev).filter_mono
    (nhdsGT_le_nhdsNE (S.top b))).and
    (Ioo_mem_nhdsGT (show S.top b < 1 by linarith [htop.2]))).exists
  obtain ⟨v, ⟨hv, hv'⟩, hv0, hv1⟩ := (((hcl.and hev).filter_mono
    (nhdsLT_le_nhdsNE (S.top b))).and
    (Ioo_mem_nhdsLT htop.1)).exists
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨(htop.1.trans hu0).le, hu1.le⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv0.le, by linarith [htop.2]⟩
  have hPu : S.point b m (5 / 2, u) ∈ Y := hWY (hWa (mem_image_of_mem _
    ⟨S.mem_slidStrip huI, by rw [(S.re_slidRay_of_two_le hm (by norm_num) u).2]; exact hu0⟩))
  have hPv : S.point b m (5 / 2, v) ∈ Y := (h.point_notMem_screen hret hm (S.mem_slidStrip hvI)
    (by rw [(S.re_slidRay_of_two_le hm (by norm_num) v).2]; exact hv1)).2
  have hsu : 0 < s (S.top b) * H (S.point b m (5 / 2, u)) := by
    rw [hu' huI]
    nlinarith [hu huI, sub_pos.2 hu0]
  have hsv : s (S.top b) * H (S.point b m (5 / 2, v)) < 0 := by
    rw [hv' hvI]
    nlinarith [hv hvI, sub_pos.2 hv1]
  obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hPv hPu
    (f := fun z => s (S.top b) * H z) ((continuousOn_const.mul hH).mono hYD) ⟨hsv.le, hsu.le⟩
  exact (hY hz).2 ((hH0 z (hYD hz)).1
    ((mul_eq_zero.1 hz0).resolve_left fun h0 => by simp [h0] at hsu))

/-- The body is disjoint from the far sides. -/
theorem disjoint_body_farSide (hm : m ∈ S.slopes b) :
    Disjoint (F₂.body (S.screen F₂ φ')) (S.farSide F₂ φ' b m) :=
  disjoint_left.2 fun z ⟨hz, i, y, hy, hi⟩ hzY => by
    obtain ⟨W, hW, hWs, hWb, hWa, -⟩ := h.exists_preconnected_beyond hm
    have hyY : y ∈ S.farSide F₂ φ' b m := by
      rw [show S.farSide F₂ φ' b m = connectedComponentIn (discSet P F₂.core F₂.disc \
        S.screenArc F₂ φ' b m) z from connectedComponentIn_eq hzY]
      exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right fun w hw =>
        mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, hw⟩⟩) hy
    exact (h.disjoint_farSide_of_beyond hret hm hW hWs hWa).le_bot
      ⟨hWb ⟨h.farSide_subset hm hyY, i, hi⟩, hyY⟩

/-- An arc of the screen meets no far side of another. -/
theorem disjoint_screenArc_farSide {b' : S.Index} {m' : ℝ} (hm : m ∈ S.slopes b)
    (hm' : m' ∈ S.slopes b') (hne : S.screenArc F₂ φ' b m ≠ S.screenArc F₂ φ' b' m') :
    Disjoint (S.screenArc F₂ φ' b' m') (S.farSide F₂ φ' b m) :=
  disjoint_left.2 fun u huK huY => by
    set K := S.screenArc F₂ φ' b m
    set K' := S.screenArc F₂ φ' b' m'
    set Y := S.farSide F₂ φ' b m
    have hdisj : Disjoint K' K := disjoint_left.2 fun z hz' hz => hne
      ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
    have hsub : K' ⊆ discSet P F₂.core F₂.disc \ K := fun z hz =>
      ⟨(connectedComponentIn_subset _ _ hz).1, fun h' => hdisj.le_bot ⟨hz, h'⟩⟩
    obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm'
    have hp := h.topArc_mem_screenArc hm' hst ha
    have hpY : S.point b' m' (5 / 2, S.top b') ∈ Y := by
      rw [show Y = connectedComponentIn (discSet P F₂.core F₂.disc \ K) u from
        connectedComponentIn_eq huY]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn huK hsub hp
    have hKc : IsClosed K :=
      h.isClosed_screenArc hm
    -- so a point beyond that copy is there, as is the bottom
    have hnear := eventually_mem_component hKc (hsub hp)
    have htop := S.top_mem_Ioo b'
    have hmem : (S.top b') ∈ Icc (0 : ℝ) 1 := ⟨htop.1.le, by linarith [htop.2]⟩
    obtain ⟨y, hy, hy0, hy1⟩ := (((eventually_nhdsWithin_iff.1
      ((((S.continuousOn_point hm').comp (by fun_prop) fun y hy => S.mem_slidStrip hy)
        (S.top b') hmem).tendsto.eventually hnear)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show S.top b' < 1 by linarith [htop.2]))).exists
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨(htop.1.trans hy0).le, hy1.le⟩
    have hyY : S.point b' m' (5 / 2, y) ∈ Y := by
      rw [show Y = _ from connectedComponentIn_eq hpY]
      exact hy hyI (h.point_mem hm' (S.mem_slidStrip hyI))
    obtain ⟨W, hW, hWs, hWb, hWa, -⟩ := h.exists_preconnected_beyond hm
    obtain ⟨W', hW', hWs', hWb', hWa', v, hvW, j, -, hj⟩ := h.exists_preconnected_beyond hm'
    have hD : connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b' m' (5 / 2, S.top b')) =
        connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) :=
      F₂.eq_of_mem_discs (h.disc_mem_discs hm) (h.farSide_subset hm hpY)
    rw [hD] at hWs' hWb'
    exact (h.disjoint_farSide_of_beyond hret hm
      (IsPreconnected.union v (hWb ⟨(hWs' hvW).1, j, hj⟩) hvW hW hW') (union_subset hWs hWs')
      (hWa.trans subset_union_left)).le_bot
      ⟨.inr (hWa' (mem_image_of_mem _ ⟨S.mem_slidStrip hyI,
        by rw [(S.re_slidRay_of_two_le hm' (by norm_num) y).2]; exact hy0⟩)), hyY⟩

/-- Different arcs of the screen have disjoint far sides. -/
theorem disjoint_farSide {b' : S.Index} {m' : ℝ} (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b')
    (hne : S.screenArc F₂ φ' b m ≠ S.screenArc F₂ φ' b' m') :
    Disjoint (S.farSide F₂ φ' b m) (S.farSide F₂ φ' b' m') :=
  disjoint_left.2 fun z hz hz' => by
    set K := S.screenArc F₂ φ' b m
    set K' := S.screenArc F₂ φ' b' m'
    have hYY : S.farSide F₂ φ' b m ⊆ S.farSide F₂ φ' b' m' := by
      rw [show S.farSide F₂ φ' b' m' = connectedComponentIn (discSet P F₂.core F₂.disc \ K') z from
        connectedComponentIn_eq hz']
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz fun w hw =>
        ⟨(connectedComponentIn_subset _ _ hw).1,
          fun hwK => (h.disjoint_screenArc_farSide hret hm hm' hne).le_bot ⟨hwK, hw⟩⟩
    obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
    have hp := h.topArc_mem_screenArc hm hst ha
    have hpd : S.point b m (5 / 2, S.top b) ∈ discSet P F₂.core F₂.disc \ K' :=
      ⟨h.point_mem hm hst,
        fun h' => hne ((connectedComponentIn_eq hp).trans (connectedComponentIn_eq h').symm)⟩
    have hKc : IsClosed K' :=
      h.isClosed_screenArc hm'
    have htop := S.top_mem_Ioo b
    have hmem : (S.top b) ∈ Icc (0 : ℝ) 1 := ⟨htop.1.le, by linarith [htop.2]⟩
    obtain ⟨y, hy, hy0, hy1⟩ := (((eventually_nhdsWithin_iff.1
      ((((S.continuousOn_point hm).comp (by fun_prop) fun y hy => S.mem_slidStrip hy)
        (S.top b) hmem).tendsto.eventually
        (eventually_mem_component hKc hpd))).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT htop.1)).exists
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, by linarith [htop.2]⟩
    have hyY := hYY (h.point_notMem_screen hret hm (S.mem_slidStrip hyI)
      (by rw [(S.re_slidRay_of_two_le hm (by norm_num) y).2]; exact hy1)).2
    have hpY : S.point b m (5 / 2, S.top b) ∈ S.farSide F₂ φ' b' m' := by
      have hy' : S.point b m (5 / 2, y) ∈ connectedComponentIn
          (discSet P F₂.core F₂.disc \ K') (S.point b m (5 / 2, S.top b)) :=
        hy hyI (h.point_mem hm (S.mem_slidStrip hyI))
      rw [show S.farSide F₂ φ' b' m' = _ from connectedComponentIn_eq hyY,
        ← connectedComponentIn_eq hy']
      exact mem_connectedComponentIn hpd
    exact (h.disjoint_screenArc_farSide hret hm' hm hne.symm).le_bot ⟨hp, hpY⟩

/-- The body meets no suture in a box. -/
theorem body_inter_sutures_subset :
    F₂.body (S.screen F₂ φ') ∩ P.sutures ⊆ (⋃₀ F₂.squares ∩ P.sutures) \ S.boxes := by
  rintro z ⟨hz, hzs⟩
  obtain ⟨⟨hzd, hzT⟩, i, y, hy, hi⟩ := hz
  refine ⟨⟨⟨_, ⟨mem_image_of_mem _ hzd, i, y, connectedComponentIn_mono _ sdiff_subset hy, hi⟩,
    mem_connectedComponentIn hzd⟩, hzs⟩, fun hbox => ?_⟩
  obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hbox
  have he := S.isSlideChart b
  have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 hzs.1
  obtain ⟨m, hm, hst, heq⟩ := h.exists_eq_point hp hp0.ge hzd
  have hC := (he.suture_iff p hp hp0).1 hzs.2
  have ha : (0 : ℝ) ≤ S.arc b p.1.re :=
    he.top_edge.2.1 ▸ he.antitone_top (he.sutures_between _ hC).2.le
  rcases ha.eq_or_lt with ha | ha
  · exact hzT (heq ▸ (h.topArc_mem_screen hm hst (by rw [heq, ← ha]; exact hp0)).2)
  · exact (h.disjoint_body_farSide hret hm).le_bot ⟨⟨⟨hzd, hzT⟩, i, y, hy, hi⟩,
      heq ▸ (h.point_notMem_screen hret hm hst (by rw [heq]; exact hp0.trans_lt ha)).2⟩

end IsSlid

end Frame.Slides

end Canon.Sutured

end
