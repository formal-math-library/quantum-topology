import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs

/-!
# Arcs across the disc that are smooth inside

An arc across the closed disc that is smooth inside and moves away from the circle at both ends is
met twice, transversally, by every circle of radius a little below one. Cutting there gives smooth
arcs across a smaller disc, so systems of such arcs with the same ends and the same points near the
circle are carried onto each other by a motion with compact support in the open disc.

## Main results

* `Canon.PlaneCurves.IsInteriorSmoothDiscArc.eventually_exists_cut`
* `Canon.PlaneCurves.exists_motion_interiorDiscArcs`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- An arc across the closed unit disc that is smooth and immersed inside and near its ends is
transversal to the circles about the centre. -/
structure IsInteriorSmoothDiscArc (u : ℝ → ℂ) : Prop extends IsDiscArc u where
  contDiffOn : ContDiffOn ℝ ∞ u (Ioo 0 1)
  deriv_ne : ∀ t ∈ Ioo (0 : ℝ) 1, deriv u t ≠ 0
  eventually_transverse : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 →
    ∀ᶠ t in 𝓝[Ioo 0 1] t₀, deriv (fun x => normSq (u x)) t ≠ 0

/-- A smooth arc across the disc is one. -/
lemma IsSmoothDiscArc.isInteriorSmoothDiscArc {u : ℝ → ℂ} (hu : IsSmoothDiscArc u) :
    IsInteriorSmoothDiscArc u := by
  obtain ⟨U, hU, hsub, hus⟩ := hu.smooth
  refine ⟨hu.toIsDiscArc, hus.mono (Ioo_subset_Icc_self.trans hsub),
    fun t ht => hu.deriv_ne t (Ioo_subset_Icc_self ht), fun t₀ ht₀ => ?_⟩
  have hN : ContDiffOn ℝ ∞ (fun x => normSq (u x)) U := by
    simp only [normSq_eq_norm_sq]
    exact (contDiff_norm_sq ℝ).comp_contDiffOn hus
  have ht₀U : t₀ ∈ U := hsub (by rcases ht₀ with rfl | rfl <;> simp)
  exact eventually_nhdsWithin_of_eventually_nhds
    (((hN.continuousOn_deriv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds ht₀U)).eventually_ne (hu.transverse t₀ ht₀))

variable {u : ℝ → ℂ}

/-- Circles of radius a little below one meet the arc twice, transversally. -/
theorem IsInteriorSmoothDiscArc.eventually_exists_cut (hu : IsInteriorSmoothDiscArc u) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ ‖u a‖ = r ∧ ‖u b‖ = r ∧
      (∀ t ∈ Ioo a b, ‖u t‖ < r) ∧ (∀ t ∈ Icc (0 : ℝ) 1, t < a ∨ b < t → r < ‖u t‖) ∧
      deriv (fun x => normSq (u x)) a ≠ 0 ∧ deriv (fun x => normSq (u x)) b ≠ 0 := by
  set N : ℝ → ℝ := fun x => normSq (u x)
  have hN : ContinuousOn N (Icc 0 1) := continuous_normSq.comp_continuousOn hu.continuousOn
  obtain ⟨δ, hδ, hδ2, hleft, hright⟩ : ∃ δ > 0, δ < 1 / 2 ∧
      (∀ t ∈ Ioc 0 δ, deriv N t ≠ 0) ∧ ∀ t ∈ Ico (1 - δ) 1, deriv N t ≠ 0 := by
    obtain ⟨e₀, he₀, h₀⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hu.eventually_transverse 0 (.inl rfl)))
    obtain ⟨e₁, he₁, h₁⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hu.eventually_transverse 1 (.inr rfl)))
    refine ⟨min (min e₀ e₁) (2 / 3) / 2, by positivity, by
      linarith [min_le_right (min e₀ e₁) (2 / 3 : ℝ)], fun t ht => ?_, fun t ht => ?_⟩ <;>
    · have := min_le_left (min e₀ e₁) (2 / 3 : ℝ)
      have := min_le_right (min e₀ e₁) (2 / 3 : ℝ)
      have := min_le_left e₀ e₁
      have := min_le_right e₀ e₁
      have h' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      first
        | exact h₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos h'.1]; linarith [ht.2]) h'
        | exact h₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) h'
  have hlt1 : ∀ t ∈ Ioo (0 : ℝ) 1, N t < 1 := fun t ht => by
    simp only [N, normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (hu.mapsTo ht)) two_ne_zero
  have hN0 : N 0 = 1 := by simp [N, normSq_eq_norm_sq, hu.norm_zero]
  have hN1 : N 1 = 1 := by simp [N, normSq_eq_norm_sq, hu.norm_one]
  have hinj : ∀ p q, 0 ≤ p → q ≤ 1 → (∀ t ∈ Ioo p q, deriv N t ≠ 0) → InjOn N (Icc p q) := by
    intro p q hp hq hne x hx y hy h
    by_contra hxy
    wlog hlt : x < y generalizing x y
    · exact this hy hx h.symm (Ne.symm hxy) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hxy))
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
      (hN.mono (Icc_subset_Icc (hp.trans hx.1) (hy.2.trans hq))) h
    exact hne c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩ hc0
  have hanti : StrictAntiOn N (Icc 0 δ) :=
    (hN.mono (Icc_subset_Icc le_rfl (by linarith))).strictAntiOn_of_injOn_Icc hδ.le
      ((hlt1 δ ⟨hδ, by linarith⟩).le.trans hN0.ge)
      (hinj 0 δ le_rfl (by linarith) fun t ht => hleft t ⟨ht.1, ht.2.le⟩)
  have hmono : StrictMonoOn N (Icc (1 - δ) 1) :=
    (hN.mono (Icc_subset_Icc (by linarith) le_rfl)).strictMonoOn_of_injOn_Icc (by linarith)
      ((hlt1 (1 - δ) ⟨by linarith, by linarith⟩).le.trans hN1.ge)
      (hinj (1 - δ) 1 (by linarith) le_rfl fun t ht => hright t ⟨ht.1.le, ht.2⟩)
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith : δ ≤ 1 - δ))
    (hN.mono (Icc_subset_Icc hδ.le (by linarith)))
  have hm1 : N t₂ < 1 := hlt1 t₂ ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ N t₂ < r ^ 2 ∧ r < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds ((eventually_gt_nhds one_pos).and
      ((continuous_pow 2).continuousAt.eventually_const_lt (by simpa using hm1)))).and
      eventually_mem_nhdsWithin |>.mono fun r hr => ⟨hr.1.1, hr.1.2, hr.2⟩
  filter_upwards [hev] with r ⟨hr0, hrm, hr1⟩
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 two_ne_zero
  have hmid : ∀ t ∈ Icc δ (1 - δ), N t < r ^ 2 := fun t ht => (hmax ht).trans_lt hrm
  obtain ⟨a, ha, haN⟩ := intermediate_value_Icc' hδ.le
    (hN.mono (Icc_subset_Icc le_rfl (by linarith)))
    ⟨(hmid δ (left_mem_Icc.2 (by linarith))).le, hN0 ▸ hr2.le⟩
  obtain ⟨b, hb, hbN⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) - δ ≤ 1)
    (hN.mono (Icc_subset_Icc (by linarith) le_rfl))
    ⟨(hmid _ (right_mem_Icc.2 (by linarith))).le, hr2.le.trans hN1.ge⟩
  have ha0 : 0 < a := ha.1.lt_of_ne fun h => by rw [← h, hN0] at haN; linarith
  have hb1 : b < 1 := hb.2.lt_of_ne fun h => by rw [h, hN1] at hbN; linarith
  have haδ : a < δ := ha.2.lt_of_ne fun h => by
    have := hmid δ (left_mem_Icc.2 (by linarith)); rw [← h, haN] at this; linarith
  have hbδ : 1 - δ < b := hb.1.lt_of_ne fun h => by
    have := hmid _ (right_mem_Icc.2 (by linarith)); rw [h, hbN] at this; linarith
  have hsq : ∀ {t : ℝ}, N t = ‖u t‖ ^ 2 := normSq_eq_norm_sq _
  refine ⟨a, b, ha0, by linarith, hb1, ?_, ?_, fun t ht => ?_, fun t ht h => ?_,
    hleft a ⟨ha0, ha.2⟩, hright b ⟨hb.1, hb1⟩⟩
  · exact (pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero).1 (hsq.symm.trans haN)
  · exact (pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero).1 (hsq.symm.trans hbN)
  · refine lt_of_pow_lt_pow_left₀ 2 hr0.le (hsq ▸ ?_)
    rcases le_or_gt t δ with h | h
    · exact haN ▸ hanti ⟨ha.1, ha.2⟩ ⟨ha.1.trans ht.1.le, h⟩ ht.1
    rcases le_or_gt (1 - δ) t with h' | h'
    · exact hbN ▸ hmono ⟨h', ht.2.le.trans hb.2⟩ hb ht.2
    · exact hmid t ⟨h.le, h'.le⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hsq ▸ ?_)
    rcases h with h | h
    · exact haN ▸ hanti ⟨ht.1, h.le.trans ha.2⟩ ha h
    · exact hbN ▸ hmono hb ⟨hb.1.trans h.le, ht.2⟩ h

variable {n : ℕ} {u v : Fin n → ℝ → ℂ}

/-- Outside a circle that cuts both systems, the parts of the arcs at a common end are equal. -/
lemma outer_subset (hv : ∀ i, IsDiscArc (v i))
    (hdv : Pairwise (Disjoint on fun i => v i '' Icc 0 1)) {ρ r : ℝ} (hρr : ρ < r)
    (hset : (⋃ i, u i '' Icc 0 1) \ closedBall 0 ρ ⊆ ⋃ i, v i '' Icc 0 1)
    {a' b' : Fin n → ℝ} (ha' : ∀ i, 0 ≤ a' i) (hab : ∀ i, a' i < b' i) (hb' : ∀ i, b' i ≤ 1)
    (hin : ∀ i, ∀ t ∈ Ioo (a' i) (b' i), ‖v i t‖ < r) (i : Fin n) {P : Set ℝ}
    (hP : IsPreconnected P) (hP01 : P ⊆ Icc 0 1) (huc : ContinuousOn (u i) P)
    (hPr : ∀ t ∈ P, r ≤ ‖u i t‖) {t₀ : ℝ} (ht₀ : t₀ ∈ P) :
    (u i t₀ ∈ v i '' Icc 0 (a' i) → u i '' P ⊆ v i '' Icc 0 (a' i)) ∧
      (u i t₀ ∈ v i '' Icc (b' i) 1 → u i '' P ⊆ v i '' Icc (b' i) 1) := by
  classical
  set A : Fin n × Bool → Set ℂ := fun q =>
    v q.1 '' bif q.2 then Icc (b' q.1) 1 else Icc 0 (a' q.1)
  have hA : ∀ q, IsClosed (A q) ∧ ∀ x ∈ A q, ∃ s ∈ Icc (0 : ℝ) 1, v q.1 s = x := fun q => by
    have hsub : (bif q.2 then Icc (b' q.1) 1 else Icc 0 (a' q.1)) ⊆ Icc (0 : ℝ) 1 := by
      cases q.2
      · exact Icc_subset_Icc le_rfl ((hab _).le.trans (hb' _))
      · exact Icc_subset_Icc ((ha' _).trans (hab _).le) le_rfl
    refine ⟨(IsCompact.image_of_continuousOn ?_ ((hv q.1).continuousOn.mono hsub)).isClosed,
      fun x ⟨s, hs, hx⟩ => ⟨s, hsub hs, hx⟩⟩
    cases q.2 <;> exact isCompact_Icc
  have hdisj : ∀ q q', q ≠ q' → Disjoint (A q) (A q') := by
    rintro ⟨j, c⟩ ⟨j', c'⟩ hne
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases eq_or_ne j j' with rfl | hj
    · have := hab j
      have := ha' j
      have := hb' j
      cases c <;> cases c' <;> simp only [A, cond_false, cond_true] at hx hx'
      · exact hne rfl
      · obtain ⟨s, hs, rfl⟩ := hx
        obtain ⟨s', hs', e⟩ := hx'
        have := (hv j).injOn ⟨by linarith [hs'.1], hs'.2⟩ ⟨hs.1, by linarith [hs.2]⟩ e
        linarith [hs.2, hs'.1]
      · obtain ⟨s, hs, rfl⟩ := hx
        obtain ⟨s', hs', e⟩ := hx'
        have := (hv j).injOn ⟨hs'.1, by linarith [hs'.2]⟩ ⟨by linarith [hs.1], hs.2⟩ e
        linarith [hs'.2, hs.1]
      · exact hne rfl
    · obtain ⟨s, hs, rfl⟩ := (hA _).2 x hx
      obtain ⟨s', hs', e⟩ := (hA _).2 _ hx'
      exact disjoint_left.1 (hdv hj) (mem_image_of_mem _ hs) ⟨s', hs', e⟩
  have hcov : u i '' P ⊆ ⋃ q, A q := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, s, hs, hst⟩ := mem_iUnion.1 (hset ⟨mem_iUnion.2 ⟨i, t, hP01 ht, rfl⟩,
      fun h => (hρr.trans_le (hPr t ht)).not_ge (mem_closedBall_zero_iff.1 h)⟩)
    have hns : s ∉ Ioo (a' j) (b' j) := fun h => by
      have := hin j s h
      rw [hst] at this
      exact this.not_ge (hPr t ht)
    rcases not_and_or.1 hns with h | h
    · exact mem_iUnion.2 ⟨(j, false), s, ⟨hs.1, not_lt.1 h⟩, hst⟩
    · exact mem_iUnion.2 ⟨(j, true), s, ⟨not_lt.1 h, hs.2⟩, hst⟩
  have key : ∀ q, u i t₀ ∈ A q → u i '' P ⊆ A q := fun q hq x hx => by
    by_contra hxq
    obtain ⟨q', hq'⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (hP.image _ huc) (A q)
      (⋃ q' ∈ ({q}ᶜ : Set _), A q') (hA q).1
      ((toFinite _).isClosed_biUnion fun q' _ => (hA q').1)
      (fun y hy => by
        obtain ⟨q'', h⟩ := mem_iUnion.1 (hcov hy)
        rcases eq_or_ne q'' q with rfl | hne
        · exact .inl h
        · exact .inr (mem_biUnion hne h))
      ⟨_, mem_image_of_mem _ ht₀, hq⟩
      ⟨x, hx, mem_biUnion (show q' ∈ ({q}ᶜ : Set _) from fun h =>
        hxq ((h : q' = q) ▸ hq')) hq'⟩
    obtain ⟨q'', hne, hy''⟩ := mem_iUnion₂.1 hy'
    exact disjoint_left.1 (hdisj q'' q hne) hy'' hy
  exact ⟨key (i, false), key (i, true)⟩

/-- Two systems of disjoint arcs across the disc, smooth inside and transversal to the circles near
their ends, with the same ends and the same points near the circle, are carried onto each other by
a motion with compact support in the open disc. -/
theorem exists_motion_interiorDiscArcs (hu : ∀ i, IsInteriorSmoothDiscArc (u i))
    (hv : ∀ i, IsInteriorSmoothDiscArc (v i))
    (hdu : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (hdv : Pairwise (Disjoint on fun i => v i '' Icc 0 1)) (h0 : ∀ i, v i 0 = u i 0)
    (h1 : ∀ i, v i 1 = u i 1) {ρ : ℝ} (hρ : ρ < 1)
    (hset : (⋃ i, u i '' Icc 0 1) \ closedBall 0 ρ = (⋃ i, v i '' Icc 0 1) \ closedBall 0 ρ) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ ball 0 1 ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∀ i, T.toFun 1 '' (u i '' Icc 0 1) = v i '' Icc 0 1 := by
  classical
  obtain ⟨r, hcut, hcut', hρr, hr0, hr1⟩ :=
    ((eventually_all.2 fun i => (hu i).eventually_exists_cut).and
      ((eventually_all.2 fun i => (hv i).eventually_exists_cut).and
        ((eventually_nhdsWithin_of_eventually_nhds ((eventually_gt_nhds hρ).and
          (eventually_gt_nhds one_pos))).and eventually_mem_nhdsWithin))).exists.imp
      fun r h => show _ ∧ _ ∧ ρ < r ∧ 0 < r ∧ r < 1 from
        ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩
  choose a b ha hab hb hua hub huin huout hda hdb using hcut
  choose a' b' ha' hab' hb' hva hvb hvin hvout hda' hdb' using hcut'
  have hle : ∀ {w : ℝ → ℂ} {a b : ℝ}, ‖w a‖ = r → ‖w b‖ = r →
      (∀ t ∈ Ioo a b, ‖w t‖ < r) → ∀ t ∈ Icc a b, ‖w t‖ ≤ r := fun hwa hwb h t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
    exacts [hwa.le, hwb.le, (h t h').le]
  have hge : ∀ {w : ℝ → ℂ} {a b : ℝ}, ‖w a‖ = r → ‖w b‖ = r → a ∈ Icc (0 : ℝ) 1 →
      b ∈ Icc (0 : ℝ) 1 → (∀ t ∈ Icc (0 : ℝ) 1, t < a ∨ b < t → r < ‖w t‖) →
      ∀ t, t ∈ Icc 0 a ∨ t ∈ Icc b 1 → r ≤ ‖w t‖ := fun hwa hwb ha hb h t ht => by
    rcases ht with ht | ht
    · rcases ht.2.eq_or_lt with rfl | h'
      exacts [hwa.ge, (h t ⟨ht.1, ht.2.trans ha.2⟩ (.inl h')).le]
    · rcases ht.1.eq_or_lt with rfl | h'
      exacts [hwb.ge, (h t ⟨hb.1.trans ht.1, ht.2⟩ (.inr h')).le]
  have ha1 : ∀ i, a i ≤ 1 := fun i => (hab i).le.trans (hb i).le
  have hb0 : ∀ i, 0 ≤ b i := fun i => (ha i).le.trans (hab i).le
  have ha1' : ∀ i, a' i ≤ 1 := fun i => (hab' i).le.trans (hb' i).le
  have hb0' : ∀ i, 0 ≤ b' i := fun i => (ha' i).le.trans (hab' i).le
  -- the parts outside the smaller circle agree
  have houter : ∀ i, u i '' Icc 0 (a i) = v i '' Icc 0 (a' i) ∧
      u i '' Icc (b i) 1 = v i '' Icc (b' i) 1 := fun i => by
    refine ⟨subset_antisymm ?_ ?_, subset_antisymm ?_ ?_⟩
    · exact (outer_subset (fun j => (hv j).toIsDiscArc) hdv hρr (hset.subset.trans sdiff_subset)
        (fun j => (ha' j).le) hab' (fun j => (hb' j).le) hvin i isPreconnected_Icc
        (Icc_subset_Icc le_rfl (ha1 i)) ((hu i).continuousOn.mono (Icc_subset_Icc le_rfl (ha1 i)))
        (fun t ht => hge (hua i) (hub i) ⟨(ha i).le, ha1 i⟩ ⟨hb0 i, (hb i).le⟩ (huout i) t
          (.inl ht)) (left_mem_Icc.2 (ha i).le)).1 ⟨0, left_mem_Icc.2 (ha' i).le, h0 i⟩
    · exact (outer_subset (fun j => (hu j).toIsDiscArc) hdu hρr (hset.superset.trans sdiff_subset)
        (fun j => (ha j).le) hab (fun j => (hb j).le) huin i isPreconnected_Icc
        (Icc_subset_Icc le_rfl (ha1' i)) ((hv i).continuousOn.mono (Icc_subset_Icc le_rfl (ha1' i)))
        (fun t ht => hge (hva i) (hvb i) ⟨(ha' i).le, ha1' i⟩ ⟨hb0' i, (hb' i).le⟩ (hvout i) t
          (.inl ht)) (left_mem_Icc.2 (ha' i).le)).1 ⟨0, left_mem_Icc.2 (ha i).le, (h0 i).symm⟩
    · exact (outer_subset (fun j => (hv j).toIsDiscArc) hdv hρr (hset.subset.trans sdiff_subset)
        (fun j => (ha' j).le) hab' (fun j => (hb' j).le) hvin i isPreconnected_Icc
        (Icc_subset_Icc (hb0 i) le_rfl) ((hu i).continuousOn.mono (Icc_subset_Icc (hb0 i) le_rfl))
        (fun t ht => hge (hua i) (hub i) ⟨(ha i).le, ha1 i⟩ ⟨hb0 i, (hb i).le⟩ (huout i) t
          (.inr ht)) (right_mem_Icc.2 (hb i).le)).2 ⟨1, right_mem_Icc.2 (hb' i).le, h1 i⟩
    · exact (outer_subset (fun j => (hu j).toIsDiscArc) hdu hρr (hset.superset.trans sdiff_subset)
        (fun j => (ha j).le) hab (fun j => (hb j).le) huin i isPreconnected_Icc
        (Icc_subset_Icc (hb0' i) le_rfl) ((hv i).continuousOn.mono (Icc_subset_Icc (hb0' i) le_rfl))
        (fun t ht => hge (hva i) (hvb i) ⟨(ha' i).le, ha1' i⟩ ⟨hb0' i, (hb' i).le⟩ (hvout i) t
          (.inr ht)) (right_mem_Icc.2 (hb' i).le)).2 ⟨1, right_mem_Icc.2 (hb i).le, (h1 i).symm⟩
  have hend : ∀ i, u i (a i) = v i (a' i) ∧ u i (b i) = v i (b' i) := fun i => by
    constructor
    · obtain ⟨s, hs, e⟩ := (houter i).1.subset
        (mem_image_of_mem _ (right_mem_Icc.2 (ha i).le))
      rcases hs.2.eq_or_lt with rfl | h
      · exact e.symm
      · have := hvout i s ⟨hs.1, hs.2.trans (ha1' i)⟩ (.inl h)
        rw [e, hua] at this
        exact absurd this (lt_irrefl r)
    · obtain ⟨s, hs, e⟩ := (houter i).2.subset
        (mem_image_of_mem _ (left_mem_Icc.2 (hb i).le))
      rcases hs.1.eq_or_lt with rfl | h
      · exact e.symm
      · have := hvout i s ⟨(hb0' i).trans hs.1, hs.2⟩ (.inr h)
        rw [e, hub] at this
        exact absurd this (lt_irrefl r)
  -- the middle parts, scaled to the unit disc
  let mid : (ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ := fun w a b s => r⁻¹ • w (a + s * (b - a))
  have hmidimg : ∀ (w : ℝ → ℂ) (a b : ℝ), a < b →
      mid w a b '' Icc 0 1 = (fun z => r⁻¹ • z) '' (w '' Icc a b) := fun w a b h => by
    rw [show mid w a b = (fun z => r⁻¹ • z) ∘ (w ∘ fun s => a + s * (b - a)) from rfl, image_comp,
      image_comp]
    congr
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      constructor <;> nlinarith [hs.1, hs.2]
    · intro ht
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
      show a + (t - a) / (b - a) * (b - a) = t
      rw [div_mul_cancel₀ _ (by linarith)]
      ring
  have hsmooth : ∀ (w : ℝ → ℂ), IsInteriorSmoothDiscArc w → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ‖w a‖ = r → ‖w b‖ = r → (∀ t ∈ Ioo a b, ‖w t‖ < r) →
      deriv (fun x => normSq (w x)) a ≠ 0 → deriv (fun x => normSq (w x)) b ≠ 0 →
      IsSmoothDiscArc (mid w a b) := by
    intro w hw a b ha hab hb hwa hwb hin hda hdb
    set σ : ℝ → ℝ := fun s => a + s * (b - a)
    have hσ : ∀ s, HasDerivAt σ (b - a) s := fun s => by
      simpa [σ] using ((hasDerivAt_id s).mul_const (b - a)).const_add a
    have hσI : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Icc a b := fun s hs => by
      constructor <;> simp only [σ] <;> nlinarith [hs.1, hs.2]
    have hσI' : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
      ⟨ha.trans_le (hσI s hs).1, (hσI s hs).2.trans_lt hb⟩
    have hwd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (deriv w t) t := fun t ht =>
      ((hw.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hnorm : ∀ s, ‖mid w a b s‖ = ‖w (σ s)‖ / r := fun s => by
      simp [mid, σ, abs_of_pos hr0, div_eq_inv_mul]
    have hσ0 : σ 0 = a := by simp [σ]
    have hσ1 : σ 1 = b := by simp [σ]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨σ ⁻¹' Ioo 0 1, isOpen_Ioo.preimage (by fun_prop), hσI', ?_⟩,
      fun s hs => ?_, fun s hs => ?_⟩
    · exact (hw.continuousOn.comp (by fun_prop : Continuous σ).continuousOn fun s hs =>
        Ioo_subset_Icc_self (hσI' s hs)).const_smul r⁻¹
    · intro s hs t ht e
      have := hw.injOn (Ioo_subset_Icc_self (hσI' s hs)) (Ioo_subset_Icc_self (hσI' t ht))
        (smul_right_injective ℂ (inv_ne_zero hr0.ne') e)
      simp only [σ, add_right_inj] at this
      exact mul_right_cancel₀ (sub_pos.2 hab).ne' this
    · rw [hnorm, hσ0, hwa, div_self hr0.ne']
    · rw [hnorm, hσ1, hwb, div_self hr0.ne']
    · intro s hs
      rw [mem_ball_zero_iff, hnorm, div_lt_one hr0]
      refine hin _ ⟨?_, ?_⟩ <;> simp only [σ] <;> nlinarith [hs.1, hs.2]
    · exact (hw.contDiffOn.comp (by fun_prop : ContDiff ℝ ∞ σ).contDiffOn fun _ h => h).const_smul _
    · rw [show deriv (mid w a b) s = _ from
        (((hwd _ (hσI' s hs)).scomp s (hσ s)).const_smul r⁻¹).deriv]
      exact smul_ne_zero (inv_ne_zero hr0.ne')
        (smul_ne_zero (sub_pos.2 hab).ne' (hw.deriv_ne _ (hσI' s hs)))
    · have hmem : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
      have hd : DifferentiableAt ℝ (fun x => normSq (w x)) (σ s) := by
        simp only [normSq_eq_norm_sq]
        exact (hwd _ (hσI' s hmem)).differentiableAt.norm_sq ℝ
      have e : (fun x => normSq (mid w a b x)) =
          fun x => r⁻¹ * r⁻¹ * ((fun x => normSq (w x)) ∘ σ) x := funext fun x => by
        simp only [mid, σ, comp_apply, normSq_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
        ring
      rw [e, ((hd.hasDerivAt.comp s (hσ s)).const_mul _).deriv]
      rcases hs with rfl | rfl
      · simp [hσ0, hda, hr0.ne', (sub_pos.2 hab).ne']
      · simp [hσ1, hdb, hr0.ne', (sub_pos.2 hab).ne']
  have hmid_sub : ∀ {w : Fin n → ℝ → ℂ} {A B : Fin n → ℝ}, (∀ i, 0 < A i) → (∀ i, B i < 1) →
      ∀ i, w i '' Icc (A i) (B i) ⊆ w i '' Icc 0 1 := fun hA hB i =>
    image_mono (Icc_subset_Icc (hA i).le (hB i).le)
  have hscale : ∀ {w : Fin n → ℝ → ℂ} {A B : Fin n → ℝ}, (∀ i, A i < B i) → (∀ i, 0 < A i) →
      (∀ i, B i < 1) → Pairwise (Disjoint on fun i => w i '' Icc 0 1) →
      Pairwise (Disjoint on fun i => mid (w i) (A i) (B i) '' Icc 0 1) :=
    fun hAB hA hB hd i j hne => by
      simp only [onFun, hmidimg _ _ _ (hAB _)]
      exact ((hd hne).mono (hmid_sub hA hB i) (hmid_sub hA hB j)).image
        (fun x _ y _ e => smul_right_injective ℂ (inv_ne_zero hr0.ne') e) (subset_univ _)
        (subset_univ _)
  have hsetmid : ∀ {w w' : Fin n → ℝ → ℂ} {A B A' B' : Fin n → ℝ},
      (⋃ i, w i '' Icc 0 1) \ closedBall 0 ρ ⊆ (⋃ i, w' i '' Icc 0 1) →
      (∀ i, A i < B i) → (∀ i, 0 < A i) → (∀ i, B i < 1) →
      (∀ i, ∀ t ∈ Icc (A i) (B i), ‖w i t‖ ≤ r) → (∀ i, A' i < B' i) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t < A' i ∨ B' i < t → r < ‖w' i t‖) →
      (⋃ i, mid (w i) (A i) (B i) '' Icc 0 1) \ closedBall 0 (ρ / r) ⊆
        ⋃ i, mid (w' i) (A' i) (B' i) '' Icc 0 1 := by
    intro w w' A B A' B' hs hAB hA hB hwr hAB' hout
    rintro z ⟨hz, hzρ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hmidimg _ _ _ (hAB i)] at hi
    obtain ⟨-, ⟨t, ht, rfl⟩, rfl⟩ := hi
    have hρ' : w i t ∉ closedBall (0 : ℂ) ρ := fun h => hzρ <| by
      rw [mem_closedBall_zero_iff] at h ⊢
      simpa [norm_smul, abs_of_pos hr0, div_eq_inv_mul] using
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hr0.le)
    obtain ⟨j, s, hs', e⟩ := mem_iUnion.1
      (hs ⟨mem_iUnion.2 ⟨i, hmid_sub hA hB i ⟨t, ht, rfl⟩⟩, hρ'⟩)
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [hmidimg _ _ _ (hAB' j)]
    refine ⟨w i t, ⟨s, ⟨?_, ?_⟩, e⟩, rfl⟩ <;> by_contra hn <;>
      refine (hout j s hs' ?_).not_ge (e ▸ hwr i t ht)
    exacts [.inl (not_le.1 hn), .inr (not_le.1 hn)]
  obtain ⟨M, K, hK, hKb, hfix, hM⟩ := exists_motion_discArcs
    (u := fun i => mid (u i) (a i) (b i)) (v := fun i => mid (v i) (a' i) (b' i))
    (fun i => hsmooth _ (hu i) _ _ (ha i) (hab i) (hb i) (hua i) (hub i) (huin i) (hda i) (hdb i))
    (fun i => hsmooth _ (hv i) _ _ (ha' i) (hab' i) (hb' i) (hva i) (hvb i) (hvin i) (hda' i)
      (hdb' i))
    (hscale hab ha hb hdu) (hscale hab' ha' hb' hdv)
    (fun i => by simp [mid, (hend i).1]) (fun i => by simp [mid, (hend i).2])
    ((div_lt_one hr0).2 hρr) (subset_antisymm
      (subset_sdiff.2 ⟨hsetmid (hset.subset.trans sdiff_subset) hab ha hb
        (fun i => hle (hua i) (hub i) (huin i)) hab' hvout, disjoint_sdiff_left⟩)
      (subset_sdiff.2 ⟨hsetmid (hset.superset.trans sdiff_subset) hab' ha' hb'
        (fun i => hle (hva i) (hvb i) (hvin i)) hab huout, disjoint_sdiff_left⟩))
  -- the motion in the smaller disc
  have hlin : ∀ c : ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => c • z := fun c =>
    (contDiff_id.const_smul c).contMDiff
  refine ⟨⟨fun τ x => r • M.toFun τ (r⁻¹ • x), fun τ x => r • M.invFun τ (r⁻¹ • x),
      (hlin r).comp (M.contMDiff_toFun.comp
        (contMDiff_fst.prodMk ((hlin r⁻¹).comp contMDiff_snd))),
      (hlin r).comp (M.contMDiff_invFun.comp
        (contMDiff_fst.prodMk ((hlin r⁻¹).comp contMDiff_snd))),
      fun τ x => by simp [hr0.ne', M.left_inv],
      fun τ x => by simp [hr0.ne', M.right_inv],
      fun x => by simp [hr0.ne', M.zero],
      fun τ x hx =>
        absurd hx ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 BoundarylessManifold.isInteriorPoint)⟩,
    (fun z => r • z) '' K, hK.image (continuous_id.const_smul r), ?_, fun τ x hx => ?_,
    fun i => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := mem_ball_zero_iff.1 (hKb hz)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [norm_nonneg z]
  · show r • M.toFun τ (r⁻¹ • x) = x
    rw [hfix τ _ fun h => hx ⟨_, h, by simp [hr0.ne']⟩]
    simp [hr0.ne']
  · have hsplit : ∀ {w : ℝ → ℂ} {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        w '' Icc 0 1 = w '' Icc 0 a ∪ w '' Icc a b ∪ w '' Icc b 1 := fun h₀ h₁ h₂ => by
      rw [← image_union, ← image_union, Icc_union_Icc_eq_Icc h₀ h₁,
        Icc_union_Icc_eq_Icc (h₀.trans h₁) h₂]
    set Φ : ℂ → ℂ := fun x => r • M.toFun 1 (r⁻¹ • x)
    have hout : ∀ t, t ∈ Icc 0 (a i) ∨ t ∈ Icc (b i) 1 → Φ (u i t) = u i t := fun t ht => by
      have hnm : r⁻¹ • u i t ∉ K := fun h => by
        have := mem_ball_zero_iff.1 (hKb h)
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_lt_one₀ hr0] at this
        exact this.not_ge
          (hge (hua i) (hub i) ⟨(ha i).le, ha1 i⟩ ⟨hb0 i, (hb i).le⟩ (huout i) t ht)
      show r • M.toFun 1 (r⁻¹ • u i t) = u i t
      rw [hfix 1 _ hnm, smul_inv_smul₀ hr0.ne']
    have hmidΦ : Φ '' (u i '' Icc (a i) (b i)) = v i '' Icc (a' i) (b' i) := by
      have := hM i
      rw [hmidimg _ _ _ (hab i), hmidimg _ _ _ (hab' i)] at this
      rw [show Φ = (fun z => r • z) ∘ M.toFun 1 ∘ (fun z => r⁻¹ • z) from rfl, image_comp,
        image_comp, this, ← image_comp]
      simp [hr0.ne']
    show Φ '' (u i '' Icc 0 1) = v i '' Icc 0 1
    rw [hsplit (ha i).le (hab i).le (hb i).le, hsplit (ha' i).le (hab' i).le (hb' i).le,
      image_union, image_union, hmidΦ, ← (houter i).1, ← (houter i).2]
    rw [← image_comp Φ, ← image_comp Φ, image_congr (f := Φ ∘ u i) (g := u i) fun t ht => hout t
      (.inl ht),
      image_congr (f := Φ ∘ u i) (g := u i) fun t ht => hout t (.inr ht)]

end Canon.PlaneCurves

end
