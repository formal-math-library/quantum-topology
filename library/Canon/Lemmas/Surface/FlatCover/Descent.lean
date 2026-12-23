/-
Chambers with one side do not exist, and chambers with two sides are crossed by a translation.
-/
import Canon.Lemmas.Surface.FlatCover.Breaks
import Canon.Lemmas.Surface.FlatCover.Injective
import Canon.Lemmas.Surface.FlatCover.NonCrossing

/-!
# Descent on the breaks of a chamber

In a chamber with a single side the runs pair the points of the side without crossing.  Taking a
pair with the fewest breaks between shows that no such chamber exists: with no break between the
middle point would run back to itself, and with one break the runs past it would enter a prong
along itself.  In a chamber with two sides without runs back the runs past a break would have two
prongs arriving at one point, so there is no break and all runs leave by one translation.

* `Surface.FlatCover.Chamber.false_of_single_side`.
* `Surface.FlatCover.Chamber.exists_exits_of_two_sides`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover.Chamber

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {C : Chamber D} {i j k k' : C.ι} {t t' w T y' c : ℝ}

omit [T2Space X] in
/-- A point from which a run leaves is no break. -/
theorem Exits.not_isBreak (H : C.Exits i t T j y') : ¬C.IsBreak i t :=
  fun hb => hb.2.2 ⟨T, j, y', H⟩

/-- No run comes back to its starting point. -/
theorem Exits.ne_self (hnl : D.NoInvariantLeaf) (H : C.Exits i t T i t') : t ≠ t' := by
  rintro rfl
  obtain ⟨-, -, r, hr, e⟩ := H
  exact hr.1.ne (hr.2.1.injOn hnl ordConnected_Icc ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩
    (by rw [hr.apply_zero, e]))

/-- Just above any height of a side there is an interval without breaks. -/
theorem exists_free (i : C.ι) {α β : ℝ} (h : α < β) :
    ∃ β' ∈ Ioc α β, ∀ s ∈ Ioo α β', ¬C.IsBreak i s := by
  have hfin : {s | C.IsBreak i s}.Finite :=
    (C.finite_breaks.preimage (Prod.mk_right_injective i).injOn).subset fun s hs => hs
  have hev : ∀ᶠ s in 𝓝[>] α, s ∉ {s | C.IsBreak i s} := by
    have : ∀ᶠ s in 𝓝[>] α, ∀ x ∈ {s | C.IsBreak i s}, s ≠ x := (eventually_all_finite hfin).2
      fun x _ => by
        rcases eq_or_ne x α with rfl | hx
        · exact eventually_nhdsWithin_of_forall fun s (hs : x < s) => hs.ne'
        · exact (eventually_ne_nhds hx.symm).filter_mono nhdsWithin_le_nhds
    exact this.mono fun s hs hmem => hs s hmem rfl
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact ⟨min u β, ⟨lt_min hu h, min_le_right _ _⟩,
    fun s hs => hsub ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩⟩

/-- On an interval without breaks all runs leave as one of them does, also one at its lower end. -/
theorem Exits.translation (H : C.Exits i t T j y') {α β : ℝ} (ht : t ∈ Ico α β) (hα : 0 ≤ α)
    (hβ : β ≤ C.len i) (hfree : ∀ s ∈ Ioo α β, ¬C.IsBreak i s) :
    ∀ s ∈ Ioo α β, C.Exits i s T j (y' + t - s) := by
  obtain ⟨T', j', c, hc⟩ := exists_translation (ht.1.trans_lt ht.2)
    (Ioo_subset_Ioo hα hβ) hfree
  obtain ⟨s₀, hs₀, hs₀'⟩ := ((H.eventually.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT ht.2 : Ioo t β ∈ 𝓝[>] t)).exists
  obtain ⟨rfl, rfl, e⟩ := hs₀.eq (hc s₀ ⟨ht.1.trans_lt hs₀'.1, hs₀'.2⟩)
  intro s hs
  convert hc s hs using 1
  linarith

/-- A run of which the neighbours on one side leave at a length not greater is at that length at
their limiting point. -/
theorem IsRun.apply_eq_of_exits {L : ℝ} {h : ℝ → X} (hh : C.IsRun i w L h)
    (hw : w ∈ Ioo 0 (C.len i)) (hT : T ≤ L) (hcw : c - w ∈ Icc 0 (C.len k)) (τ : ℤˣ)
    (hex : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      C.Exits i (w + (τ : ℤ) * d) T k (c - (w + (τ : ℤ) * d))) :
    h T = C.side k ((c - w : ℝ) * I) := by
  obtain ⟨δ, hδ, Ψ, hΨ, hF, hΨh⟩ := hh.exists_sweep hw
  set e : ℝ → ℝ := fun d => w + (τ : ℤ) * d
  have he : Tendsto e (𝓝[>] 0) (𝓝 w) :=
    (Continuous.tendsto' (by fun_prop) 0 w (by simp [e])).mono_left nhdsWithin_le_nhds
  obtain ⟨d₀, -, -, r₀, hr₀, -⟩ := hex.exists
  have hT0 : 0 < T := hr₀.1
  set R := {z : ℂ | z.re ∈ Ioo (-δ) (L + δ) ∧ |z.im - w| < δ}
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt (continuous_im.sub continuous_const).abs
      continuous_const)
  have hR : (T : ℂ) + w * I ∈ R :=
    ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hδ⟩
  have h1 : Tendsto (fun d => Ψ (T + e d * I)) (𝓝[>] 0) (𝓝 (h T)) := by
    rw [← hΨh T ⟨hT0.le, hT⟩]
    exact (hΨ.continuousOn.continuousAt (hRo.mem_nhds hR)).tendsto.comp
      ((Continuous.tendsto' (f := fun y : ℝ => (T : ℂ) + y * I) (by fun_prop) w _ rfl).comp he)
  refine tendsto_nhds_unique_of_eventuallyEq h1
    (g := fun d => C.side k (((c - e d : ℝ) : ℂ) * I)) ?_ ?_
  · exact ((C.side_natural k).continuousOn.continuousAt
      ((C.isOpen_strip k).mem_nhds (C.mul_I_mem_strip hcw))).tendsto.comp
      ((Continuous.tendsto' (f := fun y : ℝ => ((c - y : ℝ) : ℂ) * I) (by fun_prop) w _
        rfl).comp he)
  · filter_upwards [hex, he.eventually hF, he.eventually ((Continuous.tendsto'
      (f := fun y : ℝ => |y - w|) (by fun_prop) w 0 (by simp)).eventually (eventually_lt_nhds hδ))]
      with d hd hFd hdδ
    obtain ⟨-, -, r, hr, hre⟩ := hd
    rw [← hre]
    refine (hr.2.1.eqOn_of_start (isHSeg_line hΨ _ fun x hx => ?_) isPreconnected_Icc
      ⟨le_rfl, hr.1.le⟩ Icc_subset_Ici_self (hr.2.2.1.trans ?_) ⟨hT0.le, le_rfl⟩).symm
    · exact ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using hdδ⟩
    · exact ((Continuous.tendsto' (f := fun x : ℝ => (x : ℂ) + e d * I) (by fun_prop) 0 _
        (by simp)).mono_left nhdsWithin_le_nhds).eventually (hFd.mono fun v hv => hv.symm)

/-- The ways in which a break ends. -/
theorem IsBreak.corner_or_germ (hb : C.IsBreak i w) :
    (∃ L h, C.IsRun i w L h ∧ h L ∈ C.corners) ∨
      ∃ L > 0, ∃ h, D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + w * I)) ∧
        (∀ x ∈ Ioo 0 L, h x ∈ C.inner) ∧ ∃ q j x, D.point q = some x ∧
          ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u := by
  rcases exits_or_corner_or_germ hb.1 hb.2.1 with he | hc | ⟨L, hL, h, h1, h2, h3, q, j, hq, h4⟩
  · exact absurd he hb.2.2
  · exact Or.inl hc
  · obtain ⟨x, -, hx⟩ := hq
    exact Or.inr ⟨L, hL, h, h1, h2, h3, q, j, x, hx, h4⟩

/-- The runs next to a break are not mirrored at it. -/
theorem IsBreak.not_mirrored (hns : D.NoSaddle)
    (hcorn : ∀ c ∈ C.corners, c = C.side i 0 ∨ c = C.side i (C.len i * I))
    (hb : C.IsBreak i w) {r : ℝ} (hr : 0 < r)
    (hex : ∀ d ∈ Ioo 0 r, C.Exits i (w - d) T i (w + d)) : False := by
  have hboth : ∀ τ : ℤˣ, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      C.Exits i (w + (τ : ℤ) * d) T i (2 * w - (w + (τ : ℤ) * d)) := by
    intro τ
    filter_upwards [Ioo_mem_nhdsGT hr] with d hd
    rcases Int.units_eq_one_or τ with rfl | rfl
    · convert (hex d hd).symm using 1 <;> simp
      ring
    · convert hex d hd using 1 <;> simp <;> ring
  have hw := hb.1
  have hw' : 2 * w - w ∈ Icc 0 (C.len i) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rcases hb.corner_or_germ with ⟨L, h, hh, hc⟩ | ⟨L, hL, h, hh, hs, hin, q, j, x, hq, hg⟩
  · obtain ⟨e, he, hce⟩ : ∃ e : ℝ, (e = 0 ∨ e = C.len i) ∧ h L = C.side i (e * I) := by
      rcases hcorn _ hc with h0 | h0
      · exact ⟨0, Or.inl rfl, by simpa using h0⟩
      · exact ⟨_, Or.inr rfl, h0⟩
    have hLT : L < T := by
      by_contra! hle
      have h1 : h T = C.side i (((2 * w - w : ℝ) : ℂ) * I) :=
        hh.apply_eq_of_exits hw hle hw' 1 (hboth 1)
      rw [show 2 * w - w = w by ring] at h1
      rcases hle.lt_or_eq with hlt | rfl
      · obtain ⟨d, -, -, r', hr', -⟩ := (hboth 1).exists
        exact side_notMem hw (h1 ▸ hh.2.2.2 T ⟨hr'.1, hlt⟩)
      · have := (C.side_injective i i w (Ioo_subset_Icc_self hw) e
          (by rcases he with rfl | rfl <;> simp [(C.len_pos i).le]) (h1.symm.trans hce)).2
        rcases he with rfl | rfl <;> linarith [hw.1, hw.2]
    refine corner_blocks hw hh he hce ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (show w - r < w by linarith) (show w < w + r by linarith)]
      with t ht (hne : t ≠ w)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨T, i, 2 * w - t, hLT, by
        convert hex (w - t) ⟨by linarith, by linarith [ht.1]⟩ using 1 <;> ring⟩
    · exact ⟨T, i, 2 * w - t, hLT, by
        convert (hex (t - w) ⟨by linarith, by linarith [ht.2]⟩).symm using 1 <;> ring⟩
  · obtain ⟨hLT, p, hp, hpg, hend⟩ := exists_past hns (Ioo_subset_Icc_self hw) hw' hL hh hs
      (hin _) hg 1 (hboth 1)
    obtain ⟨u, ⟨hu, hu'⟩, hue⟩ := ((Eventually.and (hend.filter_mono
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) (hs.filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self))).and
          (Ioo_mem_nhdsGT (lt_min hL (sub_pos.2 hLT)) :
            Ioo 0 (min L (T - L)) ∈ 𝓝[>] (0 : ℝ))).exists
    refine prong_ne (not_period_dvd hq (n := 2 * (j - ((1 : ℤˣ) : ℤ)) - 2 * j)
      (by simp; omega) (by
        simp only [Units.val_one]
        rw [show 2 * (j - 1) - 2 * j = (-2 : ℤ) by ring]
        norm_num)) (hh.mono Ioo_subset_Ico_self) hg hp hpg
      (x := u) (v := T - L - u) ⟨hue.1, hue.2.trans_le (min_le_left _ _)⟩
      (by linarith [hue.2.trans_le (min_le_right L (T - L))]) ?_
    rw [hu, hu', show 2 * w - w = w by ring]

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **There is no chamber with a single side.** -/
theorem false_of_single_side (hns : D.NoSaddle) (hnl : D.NoInvariantLeaf) (hone : ∀ k, k = i)
    (hcorn : ∀ c ∈ C.corners, c = C.side i 0 ∨ c = C.side i (C.len i * I)) : False := by
  have hfin : {s | C.IsBreak i s}.Finite :=
    (C.finite_breaks.preimage (Prod.mk_right_injective i).injOn).subset fun s hs => hs
  have descent : ∀ n : ℕ, ∀ t t' T, t < t' → C.Exits i t T i t' →
      ({s | C.IsBreak i s} ∩ Ioo t t').ncard ≤ n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t t' T htt H hn
    have ht := H.1
    have ht' := H.2.1
    set S := {s | C.IsBreak i s} ∩ Ioo t t' with hSdef
    have hSf : S.Finite := hfin.inter_of_left _
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hfree : ∀ s ∈ Ioo t t', ¬C.IsBreak i s := fun s hs hb =>
        (hS ▸ ⟨hb, hs⟩ : s ∈ (∅ : Set ℝ))
      have hM := H.translation ⟨le_rfl, htt⟩ ht.1.le ht'.2.le hfree ((t + t') / 2)
        ⟨by linarith, by linarith⟩
      exact hM.ne_self hnl (by ring)
    obtain ⟨w, ⟨hwb, hw⟩, hwmin⟩ := hSf.isCompact.exists_isLeast hS
    have hfree : ∀ s ∈ Ioo t w, ¬C.IsBreak i s := fun s hs hb =>
      (hwmin ⟨hb, hs.1, hs.2.trans hw.2⟩ : w ≤ s).not_gt hs.2
    have htr := H.translation ⟨le_rfl, hw.1⟩ ht.1.le (hw.2.le.trans ht'.2.le) hfree
    rcases lt_trichotomy (t' + t - w) w with hlt | heq | hgt
    · exact (htr ((t + t') / 2) ⟨by linarith, by linarith⟩).ne_self hnl (by ring)
    · refine hwb.not_mirrored hns hcorn (r := w - t) (sub_pos.2 hw.1) (T := T) fun d hd => ?_
      convert htr (w - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩ using 1
      linarith
    · obtain ⟨β', hβ', hfree'⟩ := exists_free i hgt
      set s' := (w + β') / 2 with hs'
      have hs'm : s' ∈ Ioo w β' := ⟨by linarith [hβ'.1], by linarith [hβ'.1]⟩
      obtain ⟨T', k, c', hc'⟩ := exists_translation hβ'.1
        (Ioo_subset_Ioo hwb.1.1.le (by linarith [hβ'.2, hw.1, ht'.2])) hfree'
      obtain rfl : k = i := hone k
      have H' := hc' s' hs'm
      set u := c' - s'
      have hu : ∀ s ∈ Ioo t w, u ∈ Ioo s (t' + t - s) := fun s hs =>
        (htr s hs).mem_Ioo H' ⟨by linarith [hs.2, hs'm.1], by linarith [hs.2, hs'm.2, hβ'.2]⟩
      have hu1 : w ≤ u := by
        by_contra! hlt
        have := hu ((max t u + w) / 2) ⟨by linarith [le_max_left t u, hw.1],
          by linarith [max_lt hw.1 hlt]⟩
        linarith [this.1, le_max_right t u]
      have hu2 : u ≤ t' + t - w := by
        by_contra! hlt
        have := hu ((max t (t' + t - u) + w) / 2) ⟨by linarith [le_max_left t (t' + t - u), hw.1],
          by linarith [max_lt hw.1 (by linarith : t' + t - u < w)]⟩
        linarith [this.2, le_max_right t (t' + t - u)]
      have hu3 : u ≠ w := fun e => H'.symm.not_isBreak (e ▸ hwb)
      have hlt : ({s | C.IsBreak k s} ∩ Ioo (min s' u) (max s' u)).ncard < n := by
        refine lt_of_lt_of_le (Set.ncard_lt_ncard ?_ hSf) hn
        have hl : w < min s' u := lt_min hs'm.1 (lt_of_le_of_ne hu1 hu3.symm)
        have hr : max s' u < t' := max_lt (by linarith [hs'm.2, hβ'.2, hw.1]) (by linarith [hw.1])
        exact ⟨fun s hs => ⟨hs.1, by linarith [hs.2.1, hw.1], by linarith [hs.2.2]⟩,
          fun hsub => by linarith [(hsub ⟨hwb, hw⟩).2.1]⟩
      rcases lt_or_gt_of_ne (H'.ne_self hnl) with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hlt
        exact ih _ hlt s' u T' h H' le_rfl
      · rw [min_eq_right h.le, max_eq_left h.le] at hlt
        exact ih _ hlt u s' T' h H'.symm le_rfl
  obtain ⟨β', hβ', hfree⟩ := exists_free i (C.len_pos i)
  obtain ⟨T, k, c, hc⟩ := exists_translation hβ'.1 (Ioo_subset_Ioo le_rfl hβ'.2) hfree
  obtain rfl : k = i := hone k
  have H := hc (β' / 2) ⟨by linarith [hβ'.1], by linarith [hβ'.1]⟩
  rcases lt_or_gt_of_ne (H.ne_self hnl) with h | h
  · exact descent _ _ _ T h H le_rfl
  · exact descent _ _ _ T h H.symm le_rfl

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- In a chamber with two sides and no runs back or into corners there are no breaks, if the
runs keep their order. -/
theorem not_isBreak_of_two_sides (hns : D.NoSaddle) (htwo : ∀ l, l = k ∨ l = k')
    (hne : ∀ (l : C.ι) t T t', ¬C.Exits l t T l t')
    (hcorn : ∀ y T h, y ∈ Ioo 0 (C.len k) → C.IsRun k y T h → h T ∉ C.corners)
    (hanti : ∀ {t T t' u U u'}, C.Exits k t T k' t' → C.Exits k u U k' u' → t < u → u' < t') :
    ¬C.IsBreak k w := by
  intro hb
  have hw := hb.1
  have other : ∀ {t T l y'}, C.Exits k t T l y' → l = k' := fun {t T l y'} H =>
    (htwo l).resolve_left fun e => hne k t T y' (e ▸ H)
  -- the translations on both sides
  have hfin : {s | C.IsBreak k s}.Finite :=
    (C.finite_breaks.preimage (Prod.mk_right_injective k).injOn).subset fun s hs => hs
  obtain ⟨β, hβ, hfree₂⟩ := exists_free k hw.2
  obtain ⟨α, hα, hfree₁⟩ : ∃ α ∈ Ico 0 w, ∀ s ∈ Ioo α w, ¬C.IsBreak k s := by
    have hev : ∀ᶠ s in 𝓝[<] w, ∀ x ∈ {s | C.IsBreak k s}, s ≠ x := (eventually_all_finite hfin).2
      fun x _ => by
        rcases eq_or_ne x w with rfl | hx
        · exact eventually_nhdsWithin_of_forall fun s (hs : s < x) => hs.ne
        · exact (eventually_ne_nhds hx.symm).filter_mono nhdsWithin_le_nhds
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    exact ⟨max l 0, ⟨le_max_right _ _, max_lt hl hw.1⟩,
      fun s hs hb' => hsub ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩ s hb' rfl⟩
  obtain ⟨T₁, l₁, c₁, h₁⟩ := exists_translation hα.2 (Ioo_subset_Ioo hα.1 hw.2.le) hfree₁
  obtain ⟨T₂, l₂, c₂, h₂⟩ := exists_translation hβ.1 (Ioo_subset_Ioo hw.1.le hβ.2) hfree₂
  obtain rfl := other (h₁ ((α + w) / 2) ⟨by linarith [hα.2], by linarith [hα.2]⟩)
  obtain rfl := other (h₂ ((β + w) / 2) ⟨by linarith [hβ.1], by linarith [hβ.1]⟩)
  -- the two limits agree
  have hle : c₂ ≤ c₁ := by
    by_contra! hlt
    set d := min (min ((w - α) / 2) ((β - w) / 2)) ((c₂ - c₁) / 4) with hd
    have hd0 : 0 < d := lt_min (lt_min (by linarith [hα.2]) (by linarith [hβ.1])) (by linarith)
    have hdα : d < w - α := by
      linarith [min_le_left ((w - α) / 2) ((β - w) / 2),
        min_le_left (min ((w - α) / 2) ((β - w) / 2)) ((c₂ - c₁) / 4), hα.2]
    have hdβ : d < β - w := by
      linarith [min_le_right ((w - α) / 2) ((β - w) / 2),
        min_le_left (min ((w - α) / 2) ((β - w) / 2)) ((c₂ - c₁) / 4), hβ.1]
    have := hanti (h₁ (w - d) ⟨by linarith, by linarith⟩) (h₂ (w + d) ⟨by linarith, by linarith⟩)
      (by linarith)
    linarith [min_le_right (min ((w - α) / 2) ((β - w) / 2)) ((c₂ - c₁) / 4)]
  have hlim₁ : c₁ - w ∈ Icc 0 (C.len l₂) := by
    constructor <;> by_contra! h
    · have h0 := (h₁ ((max α c₁ + w) / 2) ⟨by linarith [le_max_left α c₁, hα.2],
        by linarith [max_lt hα.2 (by linarith : c₁ < w)]⟩).2.1
      linarith [h0.1, le_max_right α c₁]
    · have h0 := (h₁ ((α + w) / 2) ⟨by linarith [hα.2], by linarith [hα.2]⟩).2.1
      linarith [h0.2, hα.2]
  have hlim₂ : c₂ - w ∈ Icc 0 (C.len l₂) := by
    constructor <;> by_contra! h
    · have h0 := (h₂ ((w + β) / 2) ⟨by linarith [hβ.1], by linarith [hβ.1]⟩).2.1
      linarith [h0.1, hβ.1]
    · have h0 := (h₂ ((w + min β (c₂ - C.len l₂)) / 2)
        ⟨by linarith [lt_min hβ.1 (by linarith : w < c₂ - C.len l₂)],
          by linarith [min_le_left β (c₂ - C.len l₂), hβ.1]⟩).2.1
      linarith [h0.2, min_le_right β (c₂ - C.len l₂)]
  have hc : c₁ = c₂ := by
    by_contra hne'
    have hlt : c₂ - w < c₁ - w := by linarith [lt_of_le_of_ne hle (Ne.symm hne')]
    obtain ⟨γ, hγ, hfree⟩ := exists_free l₂ hlt
    obtain ⟨U, l, c, hU⟩ := exists_translation hγ.1
      (Ioo_subset_Ioo hlim₂.1 (hγ.2.trans hlim₁.2)) hfree
    set y := (c₂ - w + γ) / 2 with hy
    have H := hU y ⟨by linarith [hγ.1], by linarith [hγ.1]⟩
    obtain rfl : l = k := (htwo l).resolve_right fun e => hne _ _ _ _ (e ▸ H)
    set s := c - y
    rcases lt_trichotomy s w with hsw | hsw | hsw
    · have := hanti H.symm (h₁ ((max α s + w) / 2) ⟨by linarith [le_max_left α s, hα.2],
        by linarith [max_lt hα.2 hsw]⟩) (by linarith [le_max_right α s])
      linarith [hγ.2, hγ.1, max_lt hα.2 hsw]
    · exact H.symm.not_isBreak (hsw ▸ hb)
    · have := hanti (h₂ ((w + min β s) / 2) ⟨by linarith [lt_min hβ.1 hsw],
        by linarith [min_le_left β s, hβ.1]⟩) H.symm (by linarith [min_le_right β s])
      linarith [hγ.1, lt_min hβ.1 hsw]
  subst hc
  rcases hb.corner_or_germ with ⟨L, h, hh, hc⟩ | ⟨L, hL, h, hh, hs, hin, q, j, x, hq, hg⟩
  · exact hcorn w L h hw hh hc
  have hex₂ : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      C.Exits k (w + ((1 : ℤˣ) : ℤ) * d) T₂ l₂ (c₁ - (w + ((1 : ℤˣ) : ℤ) * d)) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hβ.1)] with d hd
    simpa using h₂ (w + d) ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hex₁ : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      C.Exits k (w + ((-1 : ℤˣ) : ℤ) * d) T₁ l₂ (c₁ - (w + ((-1 : ℤˣ) : ℤ) * d)) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hα.2)] with d hd
    simpa [← sub_eq_add_neg] using h₁ (w - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩
  obtain ⟨hLT₂, p₂, hp₂, hpg₂, hend₂⟩ := exists_past hns (Ioo_subset_Icc_self hw) hlim₂ hL hh hs
    (hin _) hg 1 hex₂
  obtain ⟨hLT₁, p₁, hp₁, hpg₁, hend₁⟩ := exists_past hns (Ioo_subset_Icc_self hw) hlim₁ hL hh hs
    (hin _) hg (-1) hex₁
  obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ := (((hend₁.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
    (hend₂.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))).and
      (Ioo_mem_nhdsGT (lt_min (sub_pos.2 hLT₁) (sub_pos.2 hLT₂)) :
        Ioo 0 (min (T₁ - L) (T₂ - L)) ∈ 𝓝[>] (0 : ℝ))).exists
  refine prong_ne (not_period_dvd hq (n := 2 * (j - ((1 : ℤˣ) : ℤ)) - 2 * (j - ((-1 : ℤˣ) : ℤ)))
    (by simp; omega) (by simp; ring_nf; norm_num))
    (hp₁.comp_const_sub 0 (s' := Ioo (-(T₁ - L)) 0) fun v hv => show 0 < 0 - v by linarith [hv.2])
    (L := 0) (hpg₁.mono fun v hv => by simpa using hv) hp₂ hpg₂
    (x := -(T₁ - L - u)) (v := T₂ - L - u)
    ⟨by linarith [hu.1], by linarith [hu.2.trans_le (min_le_left (T₁ - L) (T₂ - L))]⟩
    (by linarith [hu.2.trans_le (min_le_right (T₁ - L) (T₂ - L))]) ?_
  rw [zero_sub, neg_neg, hu₁, hu₂]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **A chamber with two sides is crossed by one translation.** -/
theorem exists_exits_of_two_sides (hns : D.NoSaddle) (hij : i ≠ j)
    (htwo : ∀ l, l = i ∨ l = j) (hne : ∀ (l : C.ι) t T t', ¬C.Exits l t T l t')
    (hcorn : ∀ (l : C.ι) y T h, y ∈ Ioo 0 (C.len l) → C.IsRun l y T h → h T ∉ C.corners)
    (hanti : ∀ {t T t' u U u'}, C.Exits i t T j t' → C.Exits i u U j u' → t < u → u' < t') :
    C.len j = C.len i ∧ ∃ T, ∀ t ∈ Ioo 0 (C.len i), C.Exits i t T j (C.len i - t) := by
  have hanti' : ∀ {t T t' u U u'}, C.Exits j t T i t' → C.Exits j u U i u' → t < u → u' < t' := by
    intro t T t' u U u' H H' htu
    rcases lt_trichotomy u' t' with h | h | h
    · exact h
    · obtain ⟨-, -, e⟩ := H.symm.eq (h ▸ H'.symm)
      linarith
    · linarith [hanti H.symm H'.symm h]
  have hi : ∀ w, ¬C.IsBreak i w := fun w =>
    not_isBreak_of_two_sides hns htwo hne (hcorn i) hanti
  have hj : ∀ w, ¬C.IsBreak j w := fun w =>
    not_isBreak_of_two_sides hns (fun l => (htwo l).symm) hne (hcorn j) hanti'
  obtain ⟨T, l, c, hc⟩ := exists_translation (C.len_pos i) subset_rfl fun t _ => hi t
  obtain ⟨T', l', c', hc'⟩ := exists_translation (C.len_pos j) subset_rfl fun t _ => hj t
  have hli := C.len_pos i
  have hlj := C.len_pos j
  have hm : C.len i / 2 ∈ Ioo 0 (C.len i) := ⟨by linarith, by linarith⟩
  obtain rfl : l = j := (htwo l).resolve_left fun e => hne i _ T _ (e ▸ hc _ hm)
  have hn : C.len l / 2 ∈ Ioo 0 (C.len l) := ⟨by linarith, by linarith⟩
  obtain rfl : l' = i := (htwo l').resolve_right fun e => hne l _ T' _ (e ▸ hc' _ hn)
  have hcc : c' = c := by
    obtain ⟨-, -, e⟩ := (hc _ hm).symm.eq (hc' _ (hc _ hm).2.1)
    linarith
  subst hcc
  have hA : ∀ {x y : ℝ}, 0 < y → (∀ t ∈ Ioo 0 y, c' - t ∈ Ioo 0 x) → c' ≤ x ∧ y ≤ c' :=
      fun {x y} hy H => ⟨le_of_forall_pos_le_add fun ε hε => by
        have h0 := H (min ε (y / 2)) ⟨lt_min hε (by linarith),
          (min_le_right _ _).trans_lt (by linarith)⟩
        linarith [h0.2, min_le_left ε (y / 2)],
      le_of_forall_pos_le_add fun ε hε => by
        have h0 := H (max (y - ε) (y / 2)) ⟨lt_max_of_lt_right (by linarith),
          max_lt (by linarith) (by linarith)⟩
        linarith [h0.1, le_max_left (y - ε) (y / 2)]⟩
  obtain ⟨h1, h2⟩ := hA hli fun t ht => (hc t ht).2.1
  obtain ⟨h3, h4⟩ := hA hlj fun t ht => (hc' t ht).2.1
  refine ⟨by linarith, T, fun t ht => ?_⟩
  convert hc t ht using 1
  linarith

end Surface.FlatCover.Chamber
