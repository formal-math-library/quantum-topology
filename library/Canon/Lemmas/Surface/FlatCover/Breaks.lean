/-
The runs of a chamber near a break.
-/
import Canon.Lemmas.Surface.FlatCover.Chamber

/-!
# Runs near a break

A prong is met neither by a segment which ends on another prong of the same special point nor by
its continuations.  When the runs on one side of a run which hits a special point at length `L`
leave the chamber at length `T` by a translation, `T` exceeds `L` and the continuing prong arrives
at the limiting point of the side.  The runs on both sides of a run into a corner cannot both
continue past it.

* `Surface.FlatCover.prong_ne`.
* `Surface.FlatCover.Chamber.exists_past`: the prong through which nearby runs continue.
* `Surface.FlatCover.Chamber.corner_blocks`.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X}

omit [T2Space X] in
/-- The period of a singular point divides no nonzero number of absolute value less than six. -/
theorem not_period_dvd {q : D.Special} {x : X} (hq : D.point q = some x) {n : ℤ} (h0 : n ≠ 0)
    (h : |n| < 6) : ¬(D.period q : ℤ) ∣ n := by
  have hne : D.period q ≠ 0 := fun h => by
    rw [(D.period_eq_zero_iff _).1 h] at hq
    simp at hq
  exact fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd
    (h.trans_le (by exact_mod_cast D.six_le_period q hne)))

/-- **A segment into one prong misses the other prongs.** -/
theorem prong_ne {q : D.Special} {k k' : ℤ} (hdiv : ¬(D.period q : ℤ) ∣ k' - k) {h p : ℝ → X}
    {a L : ℝ} (hh : D.IsHSeg h (Ioo a L))
    (hgerm : ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q k u) (hp : D.IsHSeg p (Ioi 0))
    (hpgerm : ∀ᶠ v in 𝓝[>] (0 : ℝ), p v = D.quarter q k' v) {x v : ℝ} (hx : x ∈ Ioo a L)
    (hv : 0 < v) : h x ≠ p v := by
  intro e
  rcases hh.eventuallyEq_or_reverse hp (Ioo_mem_nhds hx.1 hx.2) (Ioi_mem_nhds hv) e with hd | hd
  · have heq : EqOn h (fun u => p (u + (v - x))) (Ico x L) := by
      refine (hh.mono fun u hu => ⟨hx.1.trans_le hu.1, hu.2⟩).eqOn
        (hp.comp_add_const _ fun u hu => show 0 < u + (v - x) by linarith [hu.1]) isPreconnected_Ico
        ⟨le_rfl, hx.2⟩ (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [hd] with u hu
      rw [← hu]
      congr 1
      ring
    refine (hp.mono (s' := Icc v (v + (L - x))) fun u hu => hv.trans_le hu.1).not_germ
      (by linarith [hx.2]) q k ?_
    filter_upwards [hgerm, Ioo_mem_nhdsGT (sub_pos.2 hx.2)] with u hu hu'
    rw [← hu, heq ⟨by linarith [hu'.2], by linarith [hu'.1]⟩]
    congr 1
    ring
  · have heq : EqOn h (fun u => p (v + x - u)) (Ico x (min L (x + v))) := by
      refine (hh.mono fun u hu => ⟨hx.1.trans_le hu.1, hu.2.trans_le (min_le_left _ _)⟩).eqOn
        (hp.comp_const_sub _ fun u hu => show 0 < v + x - u by
          linarith [hu.2, min_le_right L (x + v)]) isPreconnected_Ico
        ⟨le_rfl, lt_min hx.2 (by linarith)⟩ (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [hd] with u hu
      rw [← hu]
      congr 1
      ring
    rcases lt_trichotomy L (x + v) with hlt | hL | hlt
    · refine (hp.comp_const_sub (v + x) (s' := Icc x L) fun u hu => show 0 < v + x - u by
        linarith [hu.2]).not_germ hx.2 q k ?_
      filter_upwards [hgerm, Ioo_mem_nhdsGT (sub_pos.2 hx.2)] with u hu hu'
      rw [← hu]
      exact (heq ⟨by linarith [hu'.2], lt_min (by linarith [hu'.1]) (by linarith [hu'.1])⟩).symm
    · refine hdiv (D.eq_of_prong_eq (q := q) (q' := q) (k := k) (k' := k') ?_).2
      filter_upwards [hgerm, hpgerm, Ioo_mem_nhdsGT hv] with u hu hu' hu''
      rw [← hu, ← hu', heq ⟨by linarith [hu''.2], lt_min (by linarith [hu''.1])
        (by linarith [hu''.1])⟩]
      simp only
      congr 1
      linarith
    · refine (hh.mono (s' := Icc x (x + v)) fun u hu =>
        ⟨hx.1.trans_le hu.1, hu.2.trans_lt hlt⟩).not_germ (by linarith) q k' ?_
      filter_upwards [hpgerm, Ioo_mem_nhdsGT hv] with u hu hu'
      rw [← hu, heq ⟨by linarith [hu'.2], lt_min (by linarith [hu'.1]) (by linarith [hu'.1])⟩]
      simp only
      congr 1
      ring

namespace Chamber

variable {C : Chamber D} {i k : C.ι} {w T L c : ℝ} {h : ℝ → X}

/-- Near its end a run which leaves is a horizontal line of the side it leaves through, as far as
that strip reaches. -/
theorem Exits.eq_line {y y' : ℝ} (H : C.Exits i y T k y') {r : ℝ → X} (hr : C.IsRun i y T r)
    {u : ℝ} (hu : u ∈ Ico 0 C.width) (huT : u ≤ T) :
    r (T - u) = C.side k (u + y' * I) := by
  obtain ⟨-, hy', -⟩ := id H
  have hev := H.eventuallyEq_end hr
  have hseg : D.IsHSeg (fun v => r (T - v)) (Icc 0 u) :=
    hr.2.1.comp_const_sub T fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rcases hu.1.eq_or_lt with rfl | hu0
  · have := hev.self_of_nhdsWithin (mem_Iic.2 le_rfl)
    simpa using this
  refine hseg.eqOn_of_start (isHSeg_line (C.side_natural k) _ fun v hv => ?_) isPreconnected_Icc
    ⟨le_rfl, hu.1⟩ Icc_subset_Ici_self ?_ ⟨hu.1, le_rfl⟩
  · obtain ⟨h1, h2⟩ := C.mul_I_mem_strip (Ioo_subset_Icc_self hy')
    refine ⟨?_, by simpa using h2⟩
    simp [abs_of_nonneg hv.1]
    linarith [hv.2, hu.2]
  · have hlim : Tendsto (fun v => T - v) (𝓝[≥] 0) (𝓝[≤] T) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) 0 T (sub_zero T)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun v (hv : 0 ≤ v) => show T - v ≤ T by linarith)
    filter_upwards [hlim.eventually hev] with v hv
    simpa using hv

/-- **Past a special point.** The runs of the side `τ` of a run into the special point at the
length `L` which leave at the length `T` continue along a prong, which reaches the side. -/
theorem exists_past (hns : D.NoSaddle) (hw : w ∈ Icc 0 (C.len i)) (hcw : c - w ∈ Icc 0 (C.len k))
    (hL : 0 < L) (hh : D.IsHSeg h (Ico 0 L))
    (hs : h =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + w * I)) (hin : T ∈ Ioo 0 L → h T ∈ C.inner)
    {q : D.Special} {j : ℤ} (hgerm : ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u)
    (τ : ℤˣ) (hex : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      C.Exits i (w + (τ : ℤ) * d) T k (c - (w + (τ : ℤ) * d))) :
    L < T ∧ ∃ p, D.IsHSeg p (Ioi 0) ∧
      (∀ᶠ v in 𝓝[>] (0 : ℝ), p v = D.quarter q (2 * (j - (τ : ℤ))) v) ∧
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), p (T - L - u) = C.side k (u + (c - w : ℝ) * I) := by
  set t : ℝ := ((τ : ℤ) : ℝ)
  -- the half disc through the two prongs
  obtain ⟨j', hjl, hjr⟩ : ∃ j' : ℤ, (∀ u ∈ Ioo 0 D.radius,
      D.halfMap q j' (-(((τ : ℤ) : ℂ) * (u : ℝ))) = D.quarter q (2 * j) (u : ℝ)) ∧
      ∀ v ∈ Ioo 0 D.radius, D.halfMap q j' (((τ : ℤ) : ℂ) * (v : ℝ)) =
        D.quarter q (2 * (j - (τ : ℤ))) (v : ℝ) := by
    rcases Int.units_eq_one_or τ with rfl | rfl
    · refine ⟨j - 1, fun u hu => ?_, fun v hv => ?_⟩
      · simp only [Units.val_one, Int.cast_one, one_mul]
        rw [D.halfMap_neg_ofReal q (j - 1) hu.1 hu.2, show 2 * (j - 1) + 2 = 2 * j by ring]
      · simp only [Units.val_one, Int.cast_one, one_mul]
        rw [D.halfMap_ofReal q (j - 1) hv.1.le]
    · refine ⟨j, fun u hu => ?_, fun v hv => ?_⟩
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          neg_neg]
        rw [D.halfMap_ofReal q j hu.1.le]
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        rw [D.halfMap_neg_ofReal q j hv.1 hv.2]
        congr 1
        ring
  obtain ⟨p, hp, hpr⟩ := exists_prong hns q (j - (τ : ℤ))
  have hradius : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 D.radius := Ioo_mem_nhdsGT D.radius_pos
  obtain ⟨δ, hδ, Ψ, dom, hdom, hΨ, hΨF, hΨh, hΨp⟩ := exists_sweep_past (C.isOpen_strip i)
    (C.side_natural i) (C.mul_I_mem_strip hw) hL hh hs (q := q) (j' := j') (τ := τ)
    (by filter_upwards [hgerm, hradius] with u h1 h2; rw [h1, hjl u h2])
    hp (by filter_upwards [hradius] with v hv; rw [hjr v hv, hpr v hv]) (|T| + 1)
  -- the runs are lines of the sweep
  set e : ℝ → ℝ := fun d => w + t * d
  have he : Tendsto e (𝓝[>] 0) (𝓝 w) :=
    (Continuous.tendsto' (by fun_prop) 0 w (by simp [e])).mono_left nhdsWithin_le_nhds
  have hmem : ∀ x ∈ Icc (-(δ / 2)) |T|, ∀ᶠ d in 𝓝[>] (0 : ℝ), (x : ℂ) + e d * I ∈ dom := by
    intro x hx
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
    rw [hdom]
    have hdd : t * (e d - w) = d := by
      simp only [e, add_sub_cancel_left, t]
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
    refine ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, ?_, fun h => ?_⟩
    · have : t * (((x : ℂ) + e d * I).im - w) = d := by simpa using hdd
      rw [this]
      exact ⟨hd.1.le, hd.2⟩
    · have : e d = w := by simpa using congrArg im h
      rw [this, sub_self, mul_zero] at hdd
      linarith [hd.1]
  have hline : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < T ∧ ∃ r, C.IsRun i (e d) T r ∧
      C.Exits i (e d) T k (c - e d) ∧ EqOn r (fun x : ℝ => Ψ (x + e d * I)) (Icc 0 T) := by
    have hF : ∀ᶠ z in 𝓝 ((w : ℂ) * I), ∀ᶠ y in 𝓝[dom] z, Ψ y = C.side i y := by
      rw [EventuallyEq, eventually_nhdsWithin_iff] at hΨF
      exact hΨF.eventually_nhds.mono fun z hz => eventually_nhdsWithin_iff.2 hz
    filter_upwards [hex, Ioo_mem_nhdsGT hδ, ((Continuous.tendsto' (f := fun y : ℝ => (y : ℂ) * I)
      (by fun_prop) w _ rfl).comp he).eventually hF] with d hd hdδ hFd
    obtain ⟨-, -, r, hr, -⟩ := id hd
    have hdd : t * (e d - w) = d := by
      simp only [e, add_sub_cancel_left, t]
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
    have hsub : ∀ x ∈ Icc 0 T, (x : ℂ) + e d * I ∈ dom := fun x hx => by
      rw [hdom]
      refine ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2, le_abs_self T]⟩, ?_, fun h => ?_⟩
      · have : t * (((x : ℂ) + e d * I).im - w) = d := by simpa using hdd
        rw [this]
        exact ⟨hdδ.1.le, hdδ.2⟩
      · have : e d = w := by simpa using congrArg im h
        rw [this, sub_self, mul_zero] at hdd
        linarith [hdδ.1]
    refine ⟨hr.1, r, hr, hd, hr.2.1.eqOn_of_start (isHSeg_line hΨ _ hsub) isPreconnected_Icc
      ⟨le_rfl, hr.1.le⟩ Icc_subset_Ici_self (hr.2.2.1.trans ?_)⟩
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (f := fun x : ℝ => (x : ℂ) + e d * I) (by fun_prop) 0 _
        (by simp)).mono_left nhdsWithin_le_nhds)
      (mem_of_superset (Icc_mem_nhdsGE hr.1) hsub)).eventually
        (hFd.mono fun y hy => hy.symm)
  obtain ⟨-, hT, -⟩ := hline.exists
  -- the sweep at the height `w` near the end
  have hlim : ∀ x ∈ Icc 0 T, x ≠ L →
      Tendsto (fun d => Ψ (x + e d * I)) (𝓝[>] 0) (𝓝 (Ψ (x + w * I))) := by
    intro x hx hxL
    have hz : (x : ℂ) + w * I ∈ dom := by
      rw [hdom]
      refine ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2, le_abs_self T]⟩, by simp [hδ],
        fun h => hxL (by simpa using congrArg re h)⟩
    exact (hΨ.continuousWithinAt hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop) w _ rfl).comp he)
        (hmem x ⟨by linarith [hx.1], hx.2.trans (le_abs_self T)⟩))
  have hend : ∀ u ∈ Ico 0 C.width, u ≤ T → T - u ≠ L →
      Ψ ((T - u : ℝ) + w * I) = C.side k (u + (c - w : ℝ) * I) := by
    intro u hu huT hne
    refine tendsto_nhds_unique_of_eventuallyEq (hlim (T - u) ⟨by linarith, by linarith [hu.1]⟩ hne)
      (g := fun d => C.side k ((u : ℂ) + ((c - e d : ℝ) : ℂ) * I)) ?_ ?_
    · have hz : (u : ℂ) + ((c - w : ℝ) : ℂ) * I ∈
          {z : ℂ | |z.re| < C.width ∧ z.im ∈ Ioo (-C.width) (C.len k + C.width)} := by
        refine ⟨by simpa [abs_of_nonneg hu.1] using hu.2, ?_⟩
        have := C.width_pos
        simp
        constructor <;> linarith [hcw.1, hcw.2]
      exact ((C.side_natural k).continuousOn.continuousAt
        ((C.isOpen_strip k).mem_nhds hz)).tendsto.comp
        ((Continuous.tendsto' (f := fun y : ℝ => (u : ℂ) + ((c - y : ℝ) : ℂ) * I) (by fun_prop) w _
          rfl).comp he)
    · filter_upwards [hline] with d hd'
      obtain ⟨-, r, hr, hd, heq⟩ := hd'
      rw [← hd.eq_line hr hu huT]
      exact (heq ⟨by linarith, by linarith [hu.1]⟩).symm
  have hwidth : ∀ᶠ u in 𝓝[≥] (0 : ℝ), u ∈ Ico 0 C.width ∧ u ≤ T :=
    Eventually.and (Ico_mem_nhdsGE C.width_pos)
      ((eventually_le_nhds hT).filter_mono nhdsWithin_le_nhds)
  rcases lt_trichotomy T L with hlt | rfl | hlt
  · -- the side would lie inside
    exfalso
    have h1 : Ψ ((T : ℂ) + w * I) ∈ C.inner := by
      rw [hΨh T ⟨hT.le, hlt⟩]
      exact hin ⟨hT, hlt⟩
    obtain ⟨d, hd, hdin⟩ := (hline.and ((hlim T ⟨hT.le, le_rfl⟩ hlt.ne).eventually
      (C.isOpen_inner.mem_nhds h1))).exists
    obtain ⟨-, r, hr, hx, heq⟩ := hd
    have h2 : r T = Ψ ((T : ℂ) + e d * I) := heq ⟨hT.le, le_rfl⟩
    rw [← h2] at hdin
    have h3 := hx.eq_line hr ⟨le_rfl, C.width_pos⟩ hT.le
    rw [sub_zero] at h3
    rw [h3] at hdin
    simp only [ofReal_zero, zero_add] at hdin
    exact side_notMem hx.2.1 hdin
  · -- the germ would be a segment
    exfalso
    have hl : D.IsHSeg (fun v => C.side k (((T - v : ℝ) : ℂ) + (c - w : ℝ) * I))
        (Icc (T - min (C.width / 2) T) T) := by
      refine ((isHSeg_line (C.side_natural k) ((c - w : ℝ) * I)
        (s := Icc 0 (C.width / 2)) fun x hx => ?_).comp_const_sub T fun v hv =>
          ⟨by linarith [hv.2], by linarith [hv.1, min_le_left (C.width / 2) T]⟩)
      have := C.width_pos
      refine ⟨by simp [abs_of_nonneg hx.1]; linarith [hx.2], ?_⟩
      simp
      constructor <;> linarith [hcw.1, hcw.2]
    refine hl.not_germ (by linarith [lt_min (half_pos C.width_pos) hT]) q (2 * j) ?_
    filter_upwards [hgerm, hwidth.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      self_mem_nhdsWithin] with u hu hu' (hu0 : 0 < u)
    rw [← hu, sub_sub_cancel, ← hend u hu'.1 hu'.2 (by linarith)]
    exact hΨh _ ⟨by linarith [hu'.2], by linarith⟩
  · refine ⟨hlt, p, hp, by filter_upwards [hradius] with v hv using hpr v hv, ?_⟩
    filter_upwards [hwidth, Ico_mem_nhdsGE (sub_pos.2 hlt)] with u hu hu'
    rw [← hend u hu.1 hu.2 (by linarith [hu'.2]), ← hΨp (T - L - u) ⟨by linarith [hu'.2],
      by linarith [hu'.1, le_abs_self T]⟩]
    congr 1
    push_cast
    ring

/-- **A corner blocks.** The runs on both sides of a run into an end of a side do not all leave
at a greater length. -/
theorem corner_blocks (hw : w ∈ Ioo 0 (C.len i)) (hh : C.IsRun i w L h) {e : ℝ}
    (he : e = 0 ∨ e = C.len k) (hc : h L = C.side k (e * I))
    (hex : ∀ᶠ t in 𝓝[≠] w, ∃ T j y', L < T ∧ C.Exits i t T j y') : False := by
  obtain ⟨δ, hδ, Ψ, hΨ, hF, hΨh⟩ := hh.exists_sweep hw
  have hek : e ∈ Icc 0 (C.len k) := by
    rcases he with rfl | rfl <;> simp [(C.len_pos k).le]
  set R := {z : ℂ | z.re ∈ Ioo (-δ) (L + δ) ∧ |z.im - w| < δ}
  have hR : (L : ℂ) + w * I ∈ R :=
    ⟨⟨by simp; linarith [hh.1], by simp; linarith⟩, by simpa using hδ⟩
  obtain ⟨σ, hσ⟩ := exists_affine_eq hΨ (C.side_natural k)
    ((C.isOpen_strip k).mem_nhds (C.mul_I_mem_strip hek)) hR (by rw [hΨh L ⟨hh.1.le, le_rfl⟩, hc])
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt (continuous_im.sub continuous_const).abs
      continuous_const)
  rw [hRo.nhdsWithin_eq hR] at hσ
  -- the side of `w` which lands on the side `k`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ d ∈ Ioo 0 (C.len k),
      e + ((σ : ℤ) : ℝ) * (τ * d) ∈ Ioo 0 (C.len k) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases he with rfl | rfl
    · exact ⟨1, Or.inl rfl, fun d hd => by simpa using hd⟩
    · exact ⟨-1, Or.inr rfl, fun d hd => by simp; constructor <;> linarith [hd.1, hd.2]⟩
    · exact ⟨-1, Or.inr rfl, fun d hd => by simpa using hd⟩
    · exact ⟨1, Or.inl rfl, fun d hd => by simp; constructor <;> linarith [hd.1, hd.2]⟩
  have hd : Tendsto (fun d => w + τ * d) (𝓝[>] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) 0 w (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => ?_)
    simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, mul_eq_zero, hd.ne', or_false]
    rcases hτ.1 with rfl | rfl <;> norm_num
  have hline : Tendsto (fun d : ℝ => (L : ℂ) + ((w + τ * d : ℝ) : ℂ) * I) (𝓝[>] 0)
      (𝓝 ((L : ℂ) + w * I)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨d, hd0, ⟨T, j, y', hLT, ht, -, r, hr, -⟩, hσd, hFd, hδd⟩ :=
    (Eventually.and (Ioo_mem_nhdsGT (C.len_pos k))
      ((hd.eventually hex).and ((hline.eventually hσ).and ((hd.eventually
        (hF.filter_mono nhdsWithin_le_nhds)).and ((hd.eventually (nhdsWithin_le_nhds
          (Ioo_mem_nhds (by linarith : w - δ < w) (by linarith : w < w + δ))))))))).exists
  have hsub : ∀ x ∈ Icc 0 L, (x : ℂ) + ((w + τ * d : ℝ) : ℂ) * I ∈ R := fun x hx =>
    ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
        add_zero, abs_lt]
      constructor <;> linarith [hδd.1, hδd.2]⟩
  have heq := (hr.2.1.mono (Icc_subset_Icc_right hLT.le)).eqOn_of_start (isHSeg_line hΨ _ hsub)
    isPreconnected_Icc ⟨le_rfl, hh.1.le⟩ Icc_subset_Ici_self (hr.2.2.1.trans
      (((Continuous.tendsto' (f := fun x : ℝ => (x : ℂ) + ((w + τ * d : ℝ) : ℂ) * I) (by fun_prop) 0
        _ (by simp)).mono_left nhdsWithin_le_nhds).eventually (hFd.mono fun y hy => hy.symm)))
  have h1 := hr.2.2.2 L ⟨hh.1, hLT⟩
  have h2 : r L = Ψ ((L : ℂ) + ((w + τ * d : ℝ) : ℂ) * I) := heq ⟨hh.1.le, le_rfl⟩
  rw [h2, hσd] at h1
  simp only at h1
  rw [show ((σ : ℤ) : ℂ) * ((L : ℂ) + ((w + τ * d : ℝ) : ℂ) * I - ((L : ℂ) + w * I)) + e * I =
      ((e + ((σ : ℤ) : ℝ) * (τ * d) : ℝ) : ℂ) * I by push_cast; ring] at h1
  exact side_notMem (hτ.2 d hd0) h1

end Chamber

end Surface.FlatCover
