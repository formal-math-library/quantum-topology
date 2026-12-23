/-
Prongs of the natural charts of two transverse foliations.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.NaturalCharts
import Canon.Lemmas.Surface.MeasuredFoliation.ProngHeights
import Canon.Lemmas.Surface.MeasuredFoliation.ProngNumber
import Canon.Lemmas.Surface.MeasuredFoliation.PuncturedPower

/-!
# Prongs of natural charts

Two transverse singular foliations have natural charts away from a singular point. If both have
prongs at the point, then near it the natural charts are, up to constants, the square roots of a
power of one coordinate.

## Main results

* `Surface.exists_prong_coordinate`: the coordinate.
-/

open Set Filter Complex Manifold
open scoped Topology unitInterval

namespace Surface

variable {X : Type*} [TopologicalSpace X] {q : X} {h h' : OpenPartialHomeomorph X ℂ} {k p : ℕ}

/-- A continuous function on the unit interval that is zero at one end, and near each inner point
the square of an injective function, is not zero at the other end. -/
theorem ne_zero_of_sq_injOn {φ : I → ℝ} (hφ : Continuous φ) (h0 : φ 0 = 0)
    (hloc : ∀ t, 0 < t → t < 1 → ∃ (g : I → ℝ) (U : Set I), U ∈ 𝓝 t ∧ ContinuousOn g U ∧
      InjOn g U ∧ ∀ s ∈ U, φ s = g s ^ 2) : φ 1 ≠ 0 := fun h1 => by
  obtain ⟨m, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuousOn
  have hm : 0 < φ m := by
    obtain ⟨t, ht0, ht1⟩ := exists_between (zero_lt_one (α := I))
    obtain ⟨g, U, hU, -, hi, hg⟩ := hloc t ht0 ht1
    obtain ⟨s, hs, hst⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hU).and
      (self_mem_nhdsWithin (s := {t}ᶜ))).exists
    by_contra hneg
    have hz : ∀ s ∈ U, g s = 0 := fun s hs => (pow_eq_zero_iff two_ne_zero).1 (le_antisymm
      ((hg s hs).symm.trans_le ((hmax (mem_univ s)).trans (not_lt.1 hneg))) (sq_nonneg _))
    exact hst (hi hs (mem_of_mem_nhds hU) ((hz s hs).trans (hz t (mem_of_mem_nhds hU)).symm))
  have hm0 : 0 < m := unitInterval.pos_iff_ne_zero.2 fun e => by simp [e, h0] at hm
  have hm1 : m < 1 := unitInterval.lt_one_iff_ne_one.2 fun e => by simp [e, h1] at hm
  obtain ⟨g, U, hU, hgc, hi, hg⟩ := hloc m hm0 hm1
  have hgm : 0 < g m * g m := by
    rwa [← sq, ← hg m (mem_of_mem_nhds hU)]
  have hV : ∀ᶠ s in 𝓝 m, s ∈ U ∧ 0 < g m * g s := Filter.Eventually.and hU
    ((continuousAt_const.mul (hgc.continuousAt hU)).eventually_const_lt hgm)
  refine unitInterval.not_isLocalExtr_of_injOn hm0 hm1 hV hφ.continuousOn
    (fun s hs s' hs' e => hi hs.1 hs'.1 ?_) (.inr (.of_forall fun s => hmax (mem_univ s)))
  rw [hg s hs.1, hg s' hs'.1, sq_eq_sq_iff_eq_or_eq_neg] at e
  refine e.resolve_right fun e => ?_
  have h2 := hs.2
  rw [e, mul_neg] at h2
  linarith [hs'.2]

/-- Two squares `(t - b) ^ 2` that agree near a point are equal. -/
theorem eq_of_eventually_sq_sub_eq {b b' t₀ : ℝ} (h : ∀ᶠ t in 𝓝 t₀, (t - b) ^ 2 = (t - b') ^ 2) :
    b = b' := by
  obtain ⟨t, ht, hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {t₀}ᶜ))).exists
  have h0 := h.self_of_nhds
  have h1 : (t - t₀) * (b - b') = 0 := by linear_combination (h0 - ht) / 2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne))

/-- **Prongs of natural charts.** Let `A` be charts that differ by signs and constants and fill out
a punctured neighbourhood of `q`. If the horizontal lines are the leaves of a foliation with `k`
prongs at `q`, and the vertical lines those of one with `p` prongs, then near `q` the charts are up
to constants the square roots of a power of a coordinate. -/
theorem exists_prongs {A : Set (OpenPartialHomeomorph X ℂ)}
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source, ∃ (ε : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝 x,
      e' w = ((ε : ℤ) : ℂ) * e w + c)
    (hcov : ∀ᶠ x in 𝓝[≠] q, ∃ e ∈ A, x ∈ e.source) (hq : q ∈ h.source) (h0 : h q = 0) (hk : 0 < k)
    (hF : ∀ e ∈ A, ∀ x ∈ e.source, x ∈ h.source → x ≠ q → ∃ s : X → ℂ,
      (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h w ^ k) ∧
        SameLevels (fun w => (e w).im) (fun w => (s w).im) x)
    (hq' : q ∈ h'.source) (h0' : h' q = 0) (hp : 0 < p)
    (hG : ∀ e ∈ A, ∀ x ∈ e.source, x ∈ h'.source → x ≠ q → ∃ s : X → ℂ,
      (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h' w ^ p) ∧
        SameLevels (fun w => (e w).re) (fun w => (s w).im) x) :
    ∃ (m : ℕ) (g : OpenPartialHomeomorph X ℂ), 0 < m ∧ q ∈ g.source ∧ g q = 0 ∧
      ∀ e ∈ A, ∀ x ∈ e.source, x ∈ g.source → x ≠ q →
        ∃ a, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = g w ^ m := by
  have hcov' : ∀ᶠ x in 𝓝[≠] q, ∃ e : A, x ∈ e.1.source :=
    hcov.mono fun x ⟨e, he, hx⟩ => ⟨⟨e, he⟩, hx⟩
  obtain ⟨W₁, hW₁, hW₁'⟩ := exists_sq_height (U := fun e : A => e.1.source)
    (f := fun e w => (e.1 w).im) hq h0 hk (fun e => e.1.open_source)
    (fun e => continuous_im.comp_continuousOn e.1.continuousOn) hcov' (fun e e' x hx => by
      obtain ⟨ε, c, h⟩ := hA e e.2 e' e'.2 x hx
      obtain ⟨g, hg⟩ := exists_isometryEquiv_eq ε c.im
      exact ⟨g, h.mono fun w hw => by simp [hw, hg]⟩) fun e x hx => hF e e.2 x hx
  obtain ⟨W₂, hW₂, hW₂'⟩ := exists_sq_height (U := fun e : A => e.1.source)
    (f := fun e w => (e.1 w).re) hq' h0' hp (fun e => e.1.open_source)
    (fun e => continuous_re.comp_continuousOn e.1.continuousOn) hcov' (fun e e' x hx => by
      obtain ⟨ε, c, h⟩ := hA e e.2 e' e'.2 x hx
      obtain ⟨g, hg⟩ := exists_isometryEquiv_eq ε c.re
      exact ⟨g, h.mono fun w hw => by simp [hw, hg]⟩) fun e x hx => hG e e.2 x hx
  -- a chart with the constant that belongs to it
  let IsNormal : OpenPartialHomeomorph X ℂ → ℂ → X → Prop := fun e a x =>
    ∀ᶠ w in 𝓝 x, W₁ w = ((e w).im - a.im) ^ 2 ∧ W₂ w = ((e w).re - a.re) ^ 2
  have huniq : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source, ∀ a a', IsNormal e a x →
      IsNormal e' a' x → (e' x - a') ^ 2 = (e x - a) ^ 2 := fun e he e' he' x hx a a' ha ha' => by
    obtain ⟨ε, c, hε⟩ := hA e he e' he' x hx
    have hac : a = ((ε : ℤ) : ℂ) * (a' - c) := by
      apply Complex.ext
      · refine eq_of_eventually_sq_sub_eq (t₀ := (e x).re) ?_
        rw [← isOpenMap_re.map_nhds_eq continuous_re.continuousAt, ← e.map_nhds_eq hx.1,
          eventually_map, eventually_map]
        filter_upwards [ha, ha', hε] with w h1 h2 h3
        rw [← h1.2, h2.2, h3]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> ring
      · refine eq_of_eventually_sq_sub_eq (t₀ := (e x).im) ?_
        rw [← isOpenMap_im.map_nhds_eq continuous_im.continuousAt, ← e.map_nhds_eq hx.1,
          eventually_map, eventually_map]
        filter_upwards [ha, ha', hε] with w h1 h2 h3
        rw [← h1.1, h2.1, h3]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> ring
    rw [hac, hε.self_of_nhds]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> ring
  -- the square of the charts less these constants
  classical
  let V : X → ℂ := fun x => if hx : x ≠ q ∧ ∃ e ∈ A, x ∈ e.source ∧ ∃ a, IsNormal e a x then
    (hx.2.choose x - hx.2.choose_spec.2.2.choose) ^ 2 else 0
  have hVq : V q = 0 := dif_neg fun h => h.1 rfl
  have hV : ∀ e ∈ A, ∀ x ∈ e.source, x ≠ q → ∀ a, IsNormal e a x → V x = (e x - a) ^ 2 :=
    fun e he x hx hxq a ha => by
      have H : x ≠ q ∧ ∃ e ∈ A, x ∈ e.source ∧ ∃ a, IsNormal e a x := ⟨hxq, e, he, hx, a, ha⟩
      simp only [V, dif_pos H]
      exact huniq e he _ H.2.choose_spec.1 x ⟨hx, H.2.choose_spec.2.1⟩ a _ ha
        H.2.choose_spec.2.2.choose_spec
  -- a disc on which all this holds
  have hgood : ∀ᶠ x in 𝓝[≠] q, (∃ e ∈ A, x ∈ e.source) ∧
      (∀ e ∈ A, x ∈ e.source → ∃ a, IsNormal e a x) ∧
        (W₁ x = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ h x ^ k = t) := by
    filter_upwards [hcov, hW₁', hW₂'] with x h1 h2 h3
    refine ⟨h1, fun e he hx => ?_, h2.2⟩
    obtain ⟨c, hc⟩ := h2.1 ⟨e, he⟩ hx
    obtain ⟨c', hc'⟩ := h3.1 ⟨e, he⟩ hx
    exact ⟨⟨c', c⟩, hc.and hc'⟩
  have hlocal : ∀ x, x ∈ h.source → x ≠ q → ∀ e ∈ A, x ∈ e.source → ∀ a, IsNormal e a x →
      ∀ᶠ w in 𝓝 x, V w = (e w - a) ^ 2 := fun x hxs hxq e he hx a ha => by
    have h1 : ∀ᶠ w in 𝓝 x, h w ≠ 0 := (h.continuousAt hxs).eventually_ne fun e =>
      hxq (h.injOn hxs hq (e.trans h0.symm))
    filter_upwards [h1, e.open_source.mem_nhds hx, eventually_eventually_nhds.2 ha]
      with w hw hwe hwa
    exact hV e he w hwe (fun e => hw (e ▸ h0)) a hwa
  have hnorm : ∀ x, x ≠ q → ∀ e ∈ A, x ∈ e.source → ∀ a, IsNormal e a x →
      ‖V x‖ = W₁ x + W₂ x := fun x hxq e he hx a ha => by
    rw [hV e he x hx hxq a ha, norm_pow, Complex.sq_norm, normSq_apply, ha.self_of_nhds.1,
      ha.self_of_nhds.2, sub_re, sub_im]
    ring
  have hVc : ContinuousAt V q := by
    rw [continuousAt_iff_punctured_nhds, hVq, tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr' ?_ (by simpa using hW₁.add hW₂)
    filter_upwards [hgood, self_mem_nhdsWithin] with x hx hxq
    obtain ⟨e, he, hxe⟩ := hx.1
    obtain ⟨a, ha⟩ := hx.2.1 e he hxe
    exact (hnorm x hxq e he hxe a ha).symm
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((h.open_target.eventually_mem (h0 ▸ h.map_source hq)).and
      ((h0 ▸ h.tendsto_symm hq).eventually (eventually_nhdsWithin_iff.1 hgood)))
  have hq0 : h.symm 0 = q := h0 ▸ h.left_inv hq
  have hne : ∀ z ∈ Metric.closedBall 0 r, z ≠ 0 → h.symm z ≠ q := fun z hz hz0 e =>
    hz0 (by rw [← h.right_inv (hball hz).1, e, h0])
  have hchart : ∀ z ∈ Metric.closedBall 0 r, z ≠ 0 → ∃ e ∈ A, h.symm z ∈ e.source ∧
      ∃ a, IsNormal e a (h.symm z) := fun z hz hz0 => by
    obtain ⟨⟨e, he, hx⟩, hn, -⟩ := (hball hz).2 (hne z hz hz0)
    exact ⟨e, he, hx, hn e he hx⟩
  have hfc : ContinuousOn (fun z => V (h.symm z)) (Metric.closedBall 0 r) := fun z hz => by
    refine (ContinuousAt.comp (g := V) (f := h.symm) ?_
      (h.continuousAt_symm (hball hz).1)).continuousWithinAt
    rcases eq_or_ne z 0 with rfl | hz0
    · rwa [hq0]
    · obtain ⟨e, he, hx, a, ha⟩ := hchart z hz hz0
      exact ((((e.continuousAt hx).sub continuousAt_const).pow 2).congr ((hlocal _
        (h.map_target (hball hz).1) (hne z hz hz0) e he hx a ha).mono fun _ h => h.symm))
  -- the square is not zero away from the centre
  have hf0 : ∀ z ∈ Metric.closedBall 0 r, z ≠ 0 → V (h.symm z) ≠ 0 := fun z hz hz0 hVz => by
    have hW0 : W₁ (h.symm z) = 0 := by
      obtain ⟨e, he, hx, a, ha⟩ := hchart z hz hz0
      have h1 := hnorm _ (hne z hz hz0) e he hx a ha
      rw [hVz, norm_zero, ha.self_of_nhds.1, ha.self_of_nhds.2] at h1
      rw [ha.self_of_nhds.1]
      nlinarith [sq_nonneg ((e (h.symm z)).im - a.im), sq_nonneg ((e (h.symm z)).re - a.re)]
    obtain ⟨t₀, ht₀, hzt⟩ := ((hball hz).2 (hne z hz hz0)).2.2.1 hW0
    rw [h.right_inv (hball hz).1] at hzt
    have hsz : ∀ s : I, ((s : ℝ) * z : ℂ) ∈ Metric.closedBall 0 r := fun s => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) s.2.2).trans (mem_closedBall_zero_iff.1 hz)
    have hs0 : ∀ s : I, 0 < s → ((s : ℝ) * z : ℂ) ≠ 0 := fun s hs =>
      mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hs)) hz0
    let c : I → X := fun s => h.symm ((s : ℝ) * z)
    have hcc : ∀ s, ContinuousAt c s := fun s =>
      ContinuousAt.comp (g := h.symm) (f := fun s : I => ((s : ℝ) * z : ℂ))
        (h.continuousAt_symm (hball (hsz s)).1) (by fun_prop)
    have hcW : ∀ s, 0 < s → W₁ (c s) = 0 := fun s hs => by
      refine ((hball (hsz s)).2 (hne _ (hsz s) (hs0 s hs))).2.2.2
        ⟨(s : ℝ) ^ k * t₀, mul_nonneg (pow_nonneg s.2.1 k) ht₀, ?_⟩
      rw [h.right_inv (hball (hsz s)).1, mul_pow, hzt]
      push_cast
      rfl
    refine ne_zero_of_sq_injOn (φ := fun s => (V (c s)).re)
      (continuous_re.comp (hfc.comp_continuous (by fun_prop) hsz)) ?_ (fun t ht _ => ?_) ?_
    · simp [c, hq0, hVq]
    · obtain ⟨e, he, hx, a, ha⟩ := hchart _ (hsz t) (hs0 t ht)
      have hU : ∀ᶠ s in 𝓝 t, 0 < s ∧ c s ∈ e.source ∧ V (c s) = (e (c s) - a) ^ 2 ∧
          W₁ (c s) = ((e (c s)).im - a.im) ^ 2 := by
        filter_upwards [eventually_gt_nhds ht,
          (hcc t).eventually (e.open_source.eventually_mem hx), (hcc t).eventually (hlocal _
            (h.map_target (hball (hsz t)).1) (hne _ (hsz t) (hs0 t ht)) e he hx a ha),
          (hcc t).eventually ha] with s h1 h2 h3 h4 using ⟨h1, h2, h3, h4.1⟩
      have him : ∀ s, 0 < s ∧ c s ∈ e.source ∧ V (c s) = (e (c s) - a) ^ 2 ∧
          W₁ (c s) = ((e (c s)).im - a.im) ^ 2 → (e (c s)).im = a.im := fun s hs => by
        have h1 := hs.2.2.2
        rw [hcW s hs.1, eq_comm, pow_eq_zero_iff two_ne_zero] at h1
        linarith
      refine ⟨fun s => (e (c s)).re - a.re, _, hU, fun s hs => ?_, fun s hs s' hs' hss => ?_,
        fun s hs => ?_⟩
      · exact ((continuous_re.continuousAt.comp (ContinuousAt.comp (g := e) (f := c)
          (e.continuousAt hs.2.1) (hcc s))).sub continuousAt_const).continuousWithinAt
      · have h1 : e (c s) = e (c s') := Complex.ext (by simpa using hss)
          ((him s hs).trans (him s' hs').symm)
        have h2 := h.symm.injOn (hball (hsz s)).1 (hball (hsz s')).1
          (e.injOn hs.2.1 hs'.2.1 h1)
        exact Subtype.ext (ofReal_injective (mul_right_cancel₀ hz0 h2))
      · show (V (c s)).re = _
        rw [hs.2.2.1, sq, mul_re, sub_re, sub_im, him s hs]
        ring
    · show (V (h.symm ((1 : ℝ) * z))).re = 0
      rw [ofReal_one, one_mul, hVz, zero_re]
  -- hence it is a power of a coordinate
  obtain ⟨m, hm, g₀, hg₀, hg₀0, hfg⟩ := exists_eq_pow hr hfc (fun z hz =>
    ⟨fun h => by_contra fun hz0 => hf0 z hz hz0 h, fun h => by rw [h, hq0, hVq]⟩) fun z hz hz0 => by
      have hz' := Metric.ball_subset_closedBall hz
      obtain ⟨e, he, hx, a, ha⟩ := hchart z hz' hz0
      have hea : e (h.symm z) - a ≠ 0 := fun h1 => hf0 z hz' hz0 (by
        rw [hV e he _ hx (hne z hz' hz0) a ha, h1, zero_pow two_ne_zero])
      have hs := h.continuousAt_symm (hball hz').1
      have hd : ∀ᶠ w in 𝓝 (h.symm z), ‖e w - e (h.symm z)‖ < ‖e (h.symm z) - a‖ := by
        filter_upwards [(e.continuousAt hx).preimage_mem_nhds
          (Metric.ball_mem_nhds _ (norm_pos_iff.2 hea))] with w hw using mem_ball_iff_norm.1 hw
      have hU : ∀ᶠ w in 𝓝 z, (w ∈ h.target ∧ h.symm w ∈ e.source) ∧
          V (h.symm w) = (e (h.symm w) - a) ^ 2 ∧
            ‖e (h.symm w) - e (h.symm z)‖ < ‖e (h.symm z) - a‖ := by
        filter_upwards [h.open_target.mem_nhds (hball hz').1,
          hs.eventually (e.open_source.eventually_mem hx),
          hs.eventually (hlocal _ (h.map_target (hball hz').1) (hne z hz' hz0) e he hx a ha),
          hs.eventually hd] with w h1 h2 h3 h4 using ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨_, hU, fun w hw w' hw' hww => h.symm.injOn hw.1.1 hw'.1.1
        (e.injOn hw.1.2 hw'.1.2 ?_)⟩
      have h1 : (e (h.symm w) - a) ^ 2 = (e (h.symm w') - a) ^ 2 :=
        hw.2.1.symm.trans (hww.trans hw'.2.1)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
      · exact sub_left_inj.1 h2
      · have h3 : (e (h.symm w) - e (h.symm z)) + (e (h.symm w') - e (h.symm z)) =
            -(2 * (e (h.symm z) - a)) := by linear_combination h2
        have h4 := norm_add_le (e (h.symm w) - e (h.symm z)) (e (h.symm w') - e (h.symm z))
        rw [h3, norm_neg, norm_mul, Complex.norm_two] at h4
        linarith [hw.2.2, hw'.2.2]
  have hN : IsOpen (h.source ∩ h ⁻¹' Metric.ball 0 r) := h.isOpen_inter_preimage Metric.isOpen_ball
  let g := (h.trans g₀).restrOpen _ hN
  have hgq : q ∈ g.source := ⟨⟨hq, (h0.symm ▸ hg₀ : h q ∈ g₀.source)⟩, hq,
    (h0.symm ▸ Metric.mem_ball_self hr : h q ∈ Metric.ball 0 r)⟩
  have hg0 : g q = 0 := (congrArg g₀ h0).trans hg₀0
  have hVg : ∀ w ∈ g.source, V w = g w ^ m := fun w hw => by
    rw [← h.left_inv hw.1.1]
    refine (hfg _ hw.1.2).trans ?_
    rw [h.left_inv hw.1.1]
    rfl
  refine ⟨m, g, hm, hgq, hg0, fun e he x hx hxg hxq => ?_⟩
  have h1 := (hball (Metric.ball_subset_closedBall hxg.2.2)).2
  rw [h.left_inv hxg.1.1] at h1
  obtain ⟨a, ha⟩ := (h1 hxq).2.1 e he hx
  refine ⟨a, ?_⟩
  filter_upwards [hlocal x hxg.1.1 hxq e he hx a ha, g.open_source.mem_nhds hxg] with w h1 h2
  rw [← h1, hVg w h2]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {P : Set S} {F G : MeasuredFoliation P}

/-- **The prongs of a transverse pair.** Near a singular point the natural charts of two transverse
measured foliations are, up to constants, the square roots of a power of one coordinate. -/
theorem exists_prong_coordinate (o : Manifold.Orientation (𝓡 2) S)
    (h : F.IsTransverseTo G.toSingularFoliation) {q : S} (hq : q ∈ F.singular) :
    ∃ (p : ℕ) (h : OpenPartialHomeomorph S ℂ), 1 ≤ p ∧ (q ∉ P → 3 ≤ p) ∧ q ∈ h.source ∧ h q = 0 ∧
      ∀ N, IsNaturalChart o F G N → ∀ x ∈ N.source, x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (N w - a) ^ 2 = h w ^ p := by
  obtain ⟨k, hk, hkF⟩ := F.prongs q hq
  obtain ⟨c, hqc, hc0, hc⟩ := id hkF
  obtain ⟨m, hm, c', hqc', hc0', hc'⟩ := G.prongs q (h.singular_eq ▸ hq)
  obtain ⟨p, g, hp, hqg, hg0, hg⟩ := exists_prongs (A := {N | IsNaturalChart o F G N})
    (fun N hN N' hN' x hx => hN.exists_eq hN' hx.1 hx.2) (by
      filter_upwards [(c.open_source.eventually_mem hqc).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hx hxq
      obtain ⟨s, -, hs⟩ := hc x hx hxq
      exact exists_isNaturalChart o h hs.1) hqc hc0 (show 1 ≤ k by omega)
    (fun N hN x hx hxc hxq => by
      obtain ⟨s, hs, hsl⟩ := hc x hxc hxq
      exact ⟨s, hs, (hN.isHeight_im x hx).hasLevels.sameLevels hsl⟩) hqc' hc0' (show 1 ≤ m by omega)
    fun N hN x hx hxc hxq => by
      obtain ⟨s, hs, hsl⟩ := hc' x hxc hxq
      exact ⟨s, hs, (hN.isHeight_re x hx).hasLevels.sameLevels hsl⟩
  have hpF : F.HasProngs q p := ⟨g.restrOpen _ c.open_source, ⟨hqg, hqc⟩, hg0, fun x hx hxq => by
    obtain ⟨s, -, hs⟩ := hc x hx.2 hxq
    obtain ⟨N, hN, hNx⟩ := exists_isNaturalChart o h hs.1
    obtain ⟨a, ha⟩ := hg N hN x hNx hx.1 hxq
    have hl := (hN.isHeight_im x hNx).hasLevels
    refine ⟨fun w => N w - a, ?_, hl.1, fun e he hxe => (hl.2 e he hxe).mono fun p hp =>
      hp.trans (by simp)⟩
    filter_upwards [ha, N.open_source.mem_nhds hNx] with w h1 h2
      using ⟨(N.continuousAt h2).sub continuousAt_const, h1⟩⟩
  exact ⟨p, g, hp, fun hqP => (hk.resolve_right fun h => hqP h.2).trans (hkF.le hpF hp), hqg, hg0,
    fun N hN x hx hxg => hg N hN x hx hxg fun e => (hN.isHeight_im x hx).hasLevels.1 (e ▸ hq)⟩

end Surface
