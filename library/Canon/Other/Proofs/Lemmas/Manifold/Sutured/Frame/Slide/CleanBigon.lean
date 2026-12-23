import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.CleanSides

/-!
# Clean bigons after slides

The straight side of a bigon in the edge that is clean of the slid discs passes a segment at
`t = 5/2`, or is the bottom of a copy and then the bigon is clear of the cores and discs from
before: a core or disc there would lead in the edge to the segment, and a side fixed by the slide
would leave a bigon clean in a least frame.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_bottom_mem_or_copy_of_rimBigon`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {b : S.Index} {m t : ℝ}
  {g : ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- An arc of the discs on the edge covers the strip near each of its inner points on it. -/
private theorem IsSlid.eventually_mem_upper (h : S.IsSlid F₂ G σ ψ φ) (hm : m ∈ S.slopes b)
    (hg : IsDiscMap g)
    (hup : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ discSet P F₂.core F₂.disc ∩ P.edge)
    (hinter : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {g 1, g (-1)})
    (hst : (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m) (ht : t < 3)
    (hv : S.point b m (t, 0) ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hne : φ (S.point b m (t, 0)) ≠ 1) :
    ∀ᶠ t' in 𝓝 t, S.point b m (t', 0) ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
  set c : ℝ → ℂ := fun x => ⟨x, Real.sqrt (1 - x ^ 2)⟩
  have hc : Continuous c := by
    have : c = fun x : ℝ => (x : ℂ) + Real.sqrt (1 - x ^ 2) * Complex.I :=
      funext fun x => Complex.ext (by simp [c]) (by simp [c])
    rw [this]
    fun_prop
  have hcmem : ∀ x ∈ Icc (-1 : ℝ) 1, ‖c x‖ = 1 ∧ 0 ≤ (c x).im := fun x hx => by
    refine ⟨?_, Real.sqrt_nonneg _⟩
    have : Complex.normSq (c x) = 1 := by
      simp only [c, Complex.normSq_mk]
      rw [Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
      ring
    rw [Complex.norm_def, this, Real.sqrt_one]
  obtain ⟨w, ⟨hw, hw0⟩, hwv⟩ := hv
  have hwn : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have hwpos : 0 < w.im := hw0.lt_of_ne fun h0 => hne <| by
    rw [← hwv]
    rw [← h0, mul_zero, add_zero] at hwn
    rcases mul_self_eq_one_iff.1 hwn with h1 | h1
    · rw [show w = 1 from Complex.ext h1 h0.symm]
      exact (hinter.ge (.inl rfl)).2
    · rw [show w = -1 from Complex.ext (by simpa using h1) (by simpa using h0.symm)]
      exact (hinter.ge (.inr rfl)).2
  have hx₀ : w.re ∈ Ioo (-1 : ℝ) 1 := by constructor <;> nlinarith [mul_pos hwpos hwpos]
  have hcw : c w.re = w := Complex.ext rfl (by
    show Real.sqrt (1 - w.re ^ 2) = w.im
    rw [show 1 - w.re ^ 2 = w.im ^ 2 by nlinarith, Real.sqrt_sq hw0])
  have hmaps : MapsTo c (Icc (-1 : ℝ) 1) (closedBall 0 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (hcmem x hx).1.le
  have hgc : ContinuousOn (g ∘ c) (Icc (-1 : ℝ) 1) := hg.continuousOn.comp hc.continuousOn hmaps
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 w.re := Icc_mem_nhds hx₀.1 hx₀.2
  have hgood : ∀ᶠ x in 𝓝 w.re, x ∈ Icc (-1 : ℝ) 1 ∧
      (g (c x) ∈ discSet P F₂.core F₂.disc →
        ∃ q ∈ slidStrip (S.shape b) m ∩ univ, g (c x) = S.point b m q) := by
    have hT : Tendsto (g ∘ c) (𝓝 w.re) (𝓝 (S.point b m (t, 0))) := by
      have := (hgc.continuousAt hnhds).tendsto
      rwa [comp_apply, hcw, hwv] at this
    exact (eventually_mem_set.2 hnhds).and
      (hT.eventually (h.eventually_eq_point hm hst ht zero_lt_one univ_mem))
  obtain ⟨a, a', -, hnear, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hgood
  obtain ⟨ha, ha'⟩ := Icc_mem_nhds_iff.1 hnear
  set τ : ℝ → ℝ := fun x => ((S.chart b).symm (g (c x))).1.im
  have heq : ∀ x ∈ Icc a a', g (c x) = S.point b m (τ x, 0) ∧ g (c x) ∈ (S.chart b).target := by
    intro x hx
    obtain ⟨hxI, himp⟩ := hsub hx
    have hxu := hup (mem_image_of_mem g (hcmem x hxI))
    obtain ⟨q, ⟨hq, -⟩, hqe⟩ := himp hxu.1
    have hsrc := (S.isSlideChart b).box_subset ((S.isSlideChart b).slidRay_mem hm hq).1
    have h0 : q.2 = 0 := (S.height_point_nonneg hm hq).2.1 (hqe ▸ hxu.2)
    have hτ : τ x = q.1 := by
      simp only [τ, hqe, Slides.point, (S.chart b).left_inv hsrc]
      rfl
    refine ⟨?_, hqe ▸ (S.chart b).map_source hsrc⟩
    rw [hqe, hτ]
    exact congrArg (S.point b m) (Prod.ext rfl h0)
  have hτc : ContinuousOn τ (Icc a a') :=
    (Complex.continuous_im.comp continuous_fst).comp_continuousOn
      ((S.chart b).symm.continuousOn.comp (hgc.mono fun x hx => (hsub hx).1)
        fun x hx => (heq x hx).2)
  have hτi : InjOn τ (Icc a a') := fun x hx y hy e => congrArg Complex.re
    (hg.injOn (hmaps (hsub hx).1) (hmaps (hsub hy).1)
      (by rw [(heq x hx).1, (heq y hy).1, e]))
  have hτ₀ : τ w.re = t := by
    simp only [τ, hcw, hwv, Slides.point, (S.chart b).left_inv
      ((S.isSlideChart b).box_subset ((S.isSlideChart b).slidRay_mem hm hst).1)]
    rfl
  have haa : a ≤ a' := (ha.trans ha').le
  have hmem : uIcc (τ a) (τ a') ∈ 𝓝 t := by
    rw [← hτ₀]
    rcases hτc.strictMonoOn_of_injOn_Icc' haa hτi with hmo | hmo
    · exact mem_of_superset (Icc_mem_nhds (hmo (left_mem_Icc.2 haa) ⟨ha.le, ha'.le⟩ ha)
        (hmo ⟨ha.le, ha'.le⟩ (right_mem_Icc.2 haa) ha')) Icc_subset_uIcc
    · exact mem_of_superset (Icc_mem_nhds (hmo ⟨ha.le, ha'.le⟩ (right_mem_Icc.2 haa) ha')
        (hmo (left_mem_Icc.2 haa) ⟨ha.le, ha'.le⟩ ha)) Icc_subset_uIcc'
  filter_upwards [hmem] with t' ht'
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (uIcc_of_le haa ▸ hτc) ht'
  rw [uIcc_of_le haa] at hx
  exact (heq x hx).1 ▸ mem_image_of_mem g (hcmem x (hsub hx).1)

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- An arc of the discs on the edge through a strip left of `re = 1` passes `t = 5/2`. -/
private theorem IsSlid.point_mem_upper (h : S.IsSlid F₂ G σ ψ φ) (hm : m ∈ S.slopes b)
    (hg : IsDiscMap g)
    (hup : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ discSet P F₂.core F₂.disc ∩ P.edge)
    (hinter : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {g 1, g (-1)})
    (hst : (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m) (ht : t < 3)
    (hre : (slidRay (S.shift b) m (t, 0)).1.re ≤ 1)
    (hv : S.point b m (t, 0) ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    S.point b m (5 / 2, 0) ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
  have he := S.isSlideChart b
  set u := g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hu : IsClosed u := by
    have hset : {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} = sphere 0 1 ∩ {w | 0 ≤ w.im} := by ext; simp
    simp only [u, hset]
    exact (((isCompact_sphere (0 : ℂ) 1).inter_right
      (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
      (hg.continuousOn.mono fun w hw => sphere_subset_closedBall hw.1)).isClosed
  have h52 : ((5 / 2 : ℝ), (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨le_rfl, zero_le_one⟩
  have hI : ∀ t' ∈ uIcc t (5 / 2), (t', (0 : ℝ)) ∈ slidStrip (S.shape b) m ∧ t' < 3 ∧
      φ (S.point b m (t', 0)) ≠ 1 := by
    intro t' ht'
    have hst' : (t', (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
      ⟨uIcc_subset_Icc hst.1 h52.1 ht', le_rfl, zero_le_one⟩
    refine ⟨hst', ht'.2.trans_lt (max_lt ht (by norm_num)), fun h1 => ?_⟩
    have hre' : (slidRay (S.shift b) m (t', 0)).1.re ≤ 1 := by
      rcases lt_trichotomy t t' with hlt | rfl | hlt
      · exact (he.re_slidRay_lt hm hlt).le.trans hre
      · exact hre
      · have h5 : 5 / 2 ≤ t' := (min_le_iff.1 ht'.1).resolve_left hlt.not_ge
        exact (S.re_slidRay_of_two_le hm (by linarith) 0).1.le.trans zero_le_one
    exact (he.top_mem.2 0 ((S.phi_point_iff_of_re_le hm hst' hre').1 h1)).1.false
  set A := {t' : ℝ | S.point b m (t', 0) ∈ u}
  have hZ : IsClosed (uIcc t (5 / 2) ∩ A) :=
    ((S.continuousOn_point hm).comp (continuous_id.prodMk continuous_const).continuousOn
      fun t' ht' => (hI t' ht').1).preimage_isClosed_of_isClosed isClosed_Icc hu
  by_contra hno
  obtain ⟨t', ht', hint, hout⟩ := isPreconnected_uIcc (interior A) (uIcc t (5 / 2) ∩ A)ᶜ
    isOpen_interior hZ.isOpen_compl
    (fun t' ht' => (em (t' ∈ A)).imp (fun hA => mem_interior_iff_mem_nhds.2
      (h.eventually_mem_upper hm hg hup hinter (hI t' ht').1 (hI t' ht').2.1 hA (hI t' ht').2.2))
      fun hA h' => hA h'.2)
    ⟨t, left_mem_uIcc, mem_interior_iff_mem_nhds.2
      (h.eventually_mem_upper hm hg hup hinter hst ht hv (hI t left_mem_uIcc).2.2)⟩
    ⟨5 / 2, right_mem_uIcc, fun h' => hno h'.2⟩
  exact hout ⟨ht', interior_subset hint⟩

/-- The straight side of a clean bigon of the slid frame passes a strip at `t = 5/2` on the edge or
is the bottom of a copy, and then the bigon meets no core and no disc from before. -/
theorem IsSlid.exists_bottom_mem_or_copy_of_rimBigon (h : S.IsSlid F₂ G σ ψ φ)
    (hleast : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hslopes : ∀ b, (S.slopes b).Nonempty)
    (hg : IsDiscMap g) (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F₂.core i x < 0)
    (hdisc : g '' closedBall 0 1 ∩ discSet P F₂.core F₂.disc =
      g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hlow : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hinter : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {g 1, g (-1)}) :
    (∃ b, ∃ m ∈ S.slopes b, S.point b m (5 / 2, 0) ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∨
      ∃ b, ∃ m ∈ S.slopes b,
        g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ S.point b m '' {q ∈ slidStrip (S.shape b) m |
          1 < (slidRay (S.shift b) m q).1.re ∧ q.2 = 0} ∧
        (∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
        Disjoint (g '' closedBall 0 1) (discSet P F.core F.disc) := by
  set u := g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hup : u ⊆ discSet P F₂.core F₂.disc ∩ P.edge := fun v hv =>
    ⟨(hdisc.ge hv).2, (hedge (hdisc.ge hv).1).1⟩
  have hupc : IsPreconnected u := isPreconnected_image_upper hg
  refine or_iff_not_imp_left.2 fun hno => ?_
  have hno' : ∀ b, ∀ m ∈ S.slopes b, ∀ t, (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m → t < 3 →
      S.point b m (t, 0) ∈ u → 1 < (slidRay (S.shift b) m (t, 0)).1.re :=
    fun b m hm₁ t hst ht hv => not_le.1 fun hre =>
      hno ⟨b, m, hm₁, h.point_mem_upper hm₁ hg hup hinter hst ht hre hv⟩
  obtain ⟨V, hV, hVe⟩ := hg.exists_isOpen_inter_eq P.hasPlaneCharts_edge
    fun w hw => (hedge (mem_image_of_mem g hw)).1
  -- no core or disc from before comes in
  obtain ⟨hFneg, hFd⟩ : (∀ v ∈ g '' closedBall 0 1, ∀ i, F.core i v < 0) ∧
      g '' closedBall 0 1 ∩ discSet P F.core F.disc ⊆ u := by
    refine h.not_near_finger hslopes (Q := P.edge \ φ ⁻¹' {1}) hg.isCompact_image.isClosed
      (fun v hv => (show P.height v = 0 from (hedge hv).1).ge) hneg hdisc.le
      (fun b p hp hp0 him hpu => ?_) (fun v hv hvu hvQ => ?_) fun b p hp _ _ hpK q hq hqp hqre => ?_
    · have hx : p.2 = 0 :=
        ((S.isSlideChart b).isLevelChart.eq_zero_iff _ ((S.isSlideChart b).box_subset hp)).1
          (hup hpu).2
      obtain ⟨m, hm₁, hst, heq⟩ := h.exists_eq_point hp hp0 (hup hpu).1
      rw [hx] at hst heq
      have := hno' b m hm₁ p.1.im hst (abs_lt.1 him).2 (by rwa [Slides.point, heq])
      rwa [heq] at this
    · obtain ⟨w, hw, rfl⟩ := hv
      have hball : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).lt_of_ne fun h1 =>
        (le_total 0 w.im).elim (fun h2 => hvu ⟨w, ⟨h1, h2⟩, rfl⟩) fun h2 => hvQ.2 (hlow ⟨h1, h2⟩)
      filter_upwards [hV.mem_nhds (hVe.ge (mem_image_of_mem g (mem_ball_zero_iff.2 hball))).2]
        with y hy hyQ
      exact image_mono ball_subset_closedBall (hVe.le ⟨hyQ.1, hy⟩)
    · have he := S.isSlideChart b
      have hq0 : q.2 = 0 :=
        hqp.trans ((he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 (hedge hpK).1)
      refine ⟨(he.isLevelChart.eq_zero_iff _ (he.box_subset hq)).2 hq0, fun h1 => ?_⟩
      have hlev := (he.levels 0 ⟨le_rfl, zero_le_one⟩ q.1.re ⟨(abs_le.1 hq.1).1, hqre⟩).1
        (hq0 ▸ (he.sheet_iff q hq hq0.ge).1 h1)
      exact (he.top_mem.2 0 hlev).1.false
  by_cases hcopy : ∃ b, ∃ m ∈ S.slopes b, ∃ t, (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m ∧ t < 3 ∧
      S.point b m (t, 0) ∈ u
  · obtain ⟨b, m, hm₁, t, hst, ht, hv⟩ := hcopy
    have he := S.isSlideChart b
    set T := {q ∈ slidStrip (S.shape b) m | 1 ≤ (slidRay (S.shift b) m q).1.re ∧ q.2 = 0}
    have hTz : IsClosed (S.point b m '' T) :=
      (((isCompact_slidStrip _ _).inter_right ((isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_fst.comp
          (continuous_slidRay he.contDiff_profile.continuous m)))).inter
        (isClosed_eq continuous_snd continuous_const))).image_of_continuousOn
        ((S.continuousOn_point hm₁).mono inter_subset_left)).isClosed
    have hlt3 : ∀ q ∈ T, q.1 < 2 := fun q hq => not_le.1 fun hge => by
      obtain ⟨t', x'⟩ := q
      linarith [(S.re_slidRay_of_two_le (b := b) hm₁ hge x').1, hq.2.1]
    have hopen : ∀ t, (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m → t < 3 →
        S.point b m (t, 0) ∈ u →
        S.point b m (t, 0) ∈ interior {y | y ∈ u → y ∈ S.point b m '' T} := by
      intro t hst ht hv
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [h.eventually_eq_point hm₁ hst ht zero_lt_one
        ((isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fst.comp
          (continuous_slidRay he.contDiff_profile.continuous m)))).mem_nhds
          (hno' b m hm₁ t hst ht hv))] with z hz hzu
      obtain ⟨q', ⟨hq', hlt⟩, rfl⟩ := hz (hup hzu).1
      exact ⟨q', ⟨hq', le_of_lt hlt, (S.height_point_nonneg hm₁ hq').2.1 (hup hzu).2⟩, rfl⟩
    have hucopy : u ⊆ S.point b m '' T :=
      subset_of_eventually_mem hupc Subset.rfl hTz
        ⟨_, hv, interior_subset (hopen t hst ht hv) hv⟩ fun y hy hyT => by
          obtain ⟨⟨t', x'⟩, hq, rfl⟩ := hyT
          obtain rfl : x' = 0 := hq.2.2
          exact mem_interior_iff_mem_nhds.1 (hopen t' hq.1 (by linarith [hlt3 _ hq]) hy)
    refine ⟨b, m, hm₁, fun v hv => ?_, hFneg, disjoint_left.2 fun v hvg hvd => ?_⟩
    · obtain ⟨⟨t', x'⟩, hq, rfl⟩ := hucopy hv
      obtain rfl : x' = 0 := hq.2.2
      exact ⟨_, ⟨hq.1, hno' b m hm₁ t' hq.1 (by linarith [hlt3 _ hq]) hv, rfl⟩, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := hucopy (hFd ⟨hvg, hvd⟩)
      obtain ⟨-, -, n, hn, hre⟩ :=
        (he.disc_iff _ (he.slidRay_mem hm₁ hq.1).1 hq.1.2.1).1 hvd
      have hpos : (0 : ℝ) < q.1 := he.norm_ray_mem.1.trans_le hq.1.1.1
      nlinarith [hq.2.1, mul_pos (he.slopes n hn).1 hpos,
        show (slidRay (S.shift b) m q).1.im = q.1 from rfl]
  · -- else all of the straight side is fixed
    refine False.elim <| hleast.false_of_rimBigon hφ hm hg hedge hFneg
      (hFd.antisymm fun v hv => ⟨(hdisc.ge hv).1, ?_⟩) hlow
    by_cases hbox : v ∈ S.boxes
    · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hbox
      have he := S.isSlideChart b
      have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 (hup hv).2
      obtain ⟨m, hm₁, hst, heq⟩ := h.exists_eq_point hp hp0.ge (hup hv).1
      rw [hp0] at hst heq
      refine (h.mem_discSet_iff_of_fixed ((h.chart_map b p hp).2.1 (.inl ?_))).1 (hup hv).1
      refine le_trans ?_ (le_abs_self _)
      by_contra! hlt
      exact hcopy ⟨b, m, hm₁, _, hst, by linarith, by rwa [Slides.point, heq]⟩
    · exact (h.mem_discSet_iff hbox).2 (hup hv).1

end Canon.Sutured.Frame.Slides

end
