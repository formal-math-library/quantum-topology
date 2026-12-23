import Canon.Other.Proofs.Lemmas.Knot.Polygon.Smoothing

/-!
# Smoothing a polygon that crosses itself

A closed polygon which turns nowhere straight back and which meets itself only in finitely many
pairs of points inside edges, crossing there, keeps exactly these double points when its corners
are rounded by a small amount, and stays straight near them.

## Main results

* `Canon.Polygon.IsTimed.exists_crossed_width`.
-/

noncomputable section

open Finset Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon.Polygon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {p : ℕ → E}
  {τ : ℕ → ℝ}

/-- On an edge, away from its ends, the smoothed curve is the plain motion along the edge. -/
theorem IsTimed.curve_smoothedMax_eq (h : IsTimed m p τ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < m)
    {t : ℝ} (ht : τ k + δ < t) (ht' : t < τ (k + 1) - δ) :
    curve m p τ (smoothedMax δ) t = p k + (t - τ k) • velocity m p τ k := by
  have hr := isHinge_smoothedMax hδ
  have e := h.curve_eq_corner hr hk (x := t - τ k)
    ⟨by linarith [h.prevTime_lt hk], by linarith⟩ 0
  rw [Int.cast_zero, zero_add, add_sub_cancel] at e
  rw [e, corner, hr.eq_self _ (by linarith), bend]
  module

/-- The polygon with plain hinges on one edge. -/
theorem IsTimed.curve_max_eq_of_mem (h : IsTimed m p τ) {k : ℕ} (hk : k < m) {t : ℝ}
    (ht : τ k ≤ t) (ht' : t < τ (k + 1)) :
    curve m p τ (max · 0) t = p k + (t - τ k) • velocity m p τ k := by
  have e := h.curve_max_eq hk (x := t - τ k) (by linarith) (by linarith) 0
  rwa [Int.cast_zero, zero_add, add_sub_cancel] at e

/-- **Smoothing keeps the crossings.** When the plain polygon meets itself only at the times in
`X`, paired by `σ`, inside edges and crossing there, then for all small widths the smoothed curve
is immersed, has just these double points and is straight near them. -/
theorem IsTimed.exists_crossed_width (h : IsTimed m p τ)
    (hacute : ∀ j < m, ∃ a : E,
      0 < ⟪a, velocity m p τ (j + (m - 1))⟫ ∧ 0 < ⟪a, velocity m p τ j⟫)
    (X : Finset ℝ) (σ : ℝ → ℝ) (edge : ℝ → ℕ)
    (hedge : ∀ t ∈ X, edge t < m ∧ τ (edge t) < t ∧ t < τ (edge t + 1))
    (hσ : ∀ t ∈ X, σ t ∈ X ∧
      LinearIndependent ℝ ![velocity m p τ (edge t), velocity m p τ (edge (σ t))] ∧
      curve m p τ (max · 0) (σ t) = curve m p τ (max · 0) t)
    (hmeet : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      curve m p τ (max · 0) s = curve m p τ (max · 0) t → s = t ∨ s ∈ X ∧ t = σ s) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      (∀ k < m, 2 * δ < τ (k + 1) - τ k) ∧
      (∀ t, deriv (curve m p τ (smoothedMax δ)) t ≠ 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
        curve m p τ (smoothedMax δ) s = curve m p τ (smoothedMax δ) t ↔
          s = t ∨ s ∈ X ∧ t = σ s) ∧
      ∀ t ∈ X, curve m p τ (smoothedMax δ) t = curve m p τ (max · 0) t ∧
        HasDerivAt (curve m p τ (smoothedMax δ)) (velocity m p τ (edge t)) t := by
  have hm := h.pos
  have hne : (range m).Nonempty := nonempty_range_iff.2 hm.ne'
  set g := (range m).inf' hne fun k => τ (k + 1) - τ k
  have hg : ∀ k < m, g ≤ τ (k + 1) - τ k := fun k hk =>
    inf'_le (fun k => τ (k + 1) - τ k) (mem_range.2 hk)
  have hg0 : 0 < g := (lt_inf'_iff _).2 fun k hk => sub_pos.2 (h.time_lt k (mem_range.1 hk))
  obtain ⟨ρ, hρ0, hρg, hρX⟩ : ∃ ρ > 0, ρ < g / 4 ∧
      ∀ t ∈ X, τ (edge t) + 2 * ρ < t ∧ t < τ (edge t + 1) - 2 * ρ := by
    set S : Finset ℝ := insert (g / 4)
      (X.image (fun t => (t - τ (edge t)) / 2) ∪ X.image fun t => (τ (edge t + 1) - t) / 2)
    have hS : S.Nonempty := insert_nonempty _ _
    have h0 : 0 < S.min' hS := (lt_min'_iff _ _).2 fun a ha => by
      simp only [S, mem_insert, mem_union, mem_image] at ha
      rcases ha with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · linarith
      all_goals linarith [(hedge t ht).2.1, (hedge t ht).2.2]
    refine ⟨S.min' hS / 2, half_pos h0,
      (half_lt_self h0).trans_le (S.min'_le _ (mem_insert_self _ _)), fun t ht => ?_⟩
    have h1 := S.min'_le ((t - τ (edge t)) / 2)
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ ht)))
    have h2 := S.min'_le ((τ (edge t + 1) - t) / 2)
      (mem_insert_of_mem (mem_union_right _
        (mem_image_of_mem (fun t => (τ (edge t + 1) - t) / 2) ht)))
    constructor <;> linarith
  set F := curve m p τ (max · 0)
  have hF : Continuous F :=
    (continuous_curve_max (U := ℝ) (P := fun _ => p) (T := fun _ => τ) (fun _ => continuous_const)
      (fun _ => continuous_const) fun _ => h).comp (continuous_const (y := (0 : ℝ)).prodMk
        continuous_id)
  have hD : Continuous fun z : ℝ × ℝ => ‖((z.1 - z.2 : ℝ) : UnitAddCircle)‖ :=
    (continuous_quotient_mk'.comp (continuous_fst.sub continuous_snd)).norm
  let far : Set (ℝ × ℝ) := {z | ρ ≤ ‖((z.1 - z.2 : ℝ) : UnitAddCircle)‖} ∩
    ⋂ x ∈ X, {z : ℝ × ℝ | ρ ≤ max |z.1 - x| |z.2 - σ x|}
  have hfar : IsClosed far :=
    (isClosed_le continuous_const hD).inter (isClosed_biInter fun x _ => isClosed_le
      continuous_const (((continuous_fst.sub continuous_const).abs).max
        (continuous_snd.sub continuous_const).abs))
  obtain ⟨c, hc0, hc⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right hfar).exists_forall_le' (a := 0)
      (s := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ far)
      (f := fun z : ℝ × ℝ => ‖F z.1 - F z.2‖)
      ((hF.comp continuous_fst).sub (hF.comp continuous_snd)).norm.continuousOn
      fun z hz => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
        obtain ⟨⟨hz1, hz2⟩, hd, hx⟩ := hz
        have e' : F (Int.fract z.1) = F (Int.fract z.2) := by simpa [F, curve] using e
        rcases hmeet _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e' with h1 | ⟨h1, h2⟩
        · have : ((z.1 - z.2 : ℝ) : UnitAddCircle) = 0 :=
            AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) |>.2 ⟨⌊z.1⌋ - ⌊z.2⌋, by
              simp only [Int.fract] at h1
              push_cast [zsmul_eq_mul]
              linarith⟩
          simp only [Set.mem_ofPred_eq, this, norm_zero] at hd
          linarith
        · have hpos : ∀ u ∈ X, 0 < u := fun u hu =>
            lt_of_le_of_lt (h.time_mem (hedge u hu).1.le).1 (hedge u hu).2.1
          have hfix : ∀ u ∈ Set.Icc (0 : ℝ) 1, Int.fract u ∈ X → Int.fract u = u := by
            intro u hu hX
            rcases eq_or_lt_of_le hu.2 with rfl | hlt
            · simp only [Int.fract_one] at hX
              exact absurd (hpos 0 hX) (lt_irrefl _)
            · exact Int.fract_eq_self.2 ⟨hu.1, hlt⟩
          have hm2 := h2 ▸ (hσ _ h1).1
          have := Set.mem_iInter₂.1 hx _ h1
          rw [hfix _ hz1 h1, hfix _ hz2 hm2] at h2
          simp only [Set.mem_ofPred_eq, hfix _ hz1 h1, ← h2, sub_self, abs_zero, max_self] at this
          linarith)
  set B := ∑ k ∈ range (m + 1), ‖bend m p τ k‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨min ρ (c / (2 * B + 1)), lt_min hρ0 (by positivity), fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδρ : δ < ρ := hδ1.trans_le (min_le_left _ _)
  have hδc : δ * (2 * B + 1) < c :=
    (lt_div_iff₀ (by positivity)).1 (hδ1.trans_le (min_le_right _ _))
  have gap : ∀ k < m, 2 * δ < τ (k + 1) - τ k := fun k hk => by linarith [hg k hk]
  set γ := curve m p τ (smoothedMax δ)
  have lin : ∀ x ∈ X, ∀ u, |u - x| < ρ →
      γ u = F x + (u - x) • velocity m p τ (edge x) := by
    intro x hx u hu
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    obtain ⟨hk, hk1, hk2⟩ := hedge x hx
    obtain ⟨h3, h4⟩ := hρX x hx
    simp only [γ, F, h.curve_smoothedMax_eq hδ0 hk (t := u) (by linarith) (by linarith),
      h.curve_max_eq_of_mem hk (t := x) hk1.le hk2]
    module
  refine ⟨gap, h.deriv_curve_smoothedMax_ne_zero hδ0 hacute gap,
    fun s hs t ht => ⟨fun e => ?_, ?_⟩, fun x hx => ?_⟩
  · by_cases hnear : ‖((s - t : ℝ) : UnitAddCircle)‖ < ρ
    · refine .inl ?_
      have := h.coe_eq_of_near hδ0 hacute hg (ρ := ρ) (by linarith) hnear e
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 this)
      simp only [zsmul_eq_mul, mul_one] at hk
      have : (-1 : ℝ) < k ∧ (k : ℝ) < 1 :=
        ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast this.1
        have h2 : k < (1 : ℤ) := by exact_mod_cast this.2
        omega
      rw [hk0, Int.cast_zero] at hk
      linarith
    · by_cases hx : ∃ x ∈ X, max |s - x| |t - σ x| < ρ
      · obtain ⟨x, hx, hlt⟩ := hx
        obtain ⟨hs', ht'⟩ := max_lt_iff.1 hlt
        obtain ⟨hσx, hind, heq⟩ := hσ x hx
        refine .inr ?_
        have e1 := lin x hx s hs'
        have e2 := lin _ hσx t ht'
        rw [e, e2, show F (σ x) = F x from heq, add_right_inj] at e1
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind (-(s - x)) (t - σ x)
          (by linear_combination (norm := module) e1)
        have : s = x := by linarith
        exact ⟨this ▸ hx, by rw [this]; linarith⟩
      · simp only [not_exists, not_and, not_lt] at hx
        have hbig : c ≤ ‖F s - F t‖ := hc (s, t)
          ⟨⟨⟨hs.1, hs.2.le⟩, ht.1, ht.2.le⟩, not_lt.1 hnear, Set.mem_iInter₂.2 hx⟩
        have h3 : ‖F s - F t‖ ≤ δ * B + δ * B := by
          refine le_trans ?_ (add_le_add (IsTimed.norm_curve_smoothedMax_sub_le hδ0 s)
            (IsTimed.norm_curve_smoothedMax_sub_le hδ0 t))
          rw [show F s - F t = (F s - γ s) + (γ t - F t) by rw [show γ s = γ t from e]; abel]
          exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (F s)])
        nlinarith
  · rintro (rfl | ⟨hx, rfl⟩)
    · rfl
    · show γ s = γ (σ s)
      have e1 := lin s hx s (by simpa using hρ0)
      have e2 := lin _ (hσ s hx).1 (σ s) (by simpa using hρ0)
      simp only [sub_self, zero_smul, add_zero] at e1 e2
      rw [e1, e2, show F (σ s) = F s from (hσ s hx).2.2]
  · have e1 := lin x hx x (by simpa using hρ0)
    refine ⟨by simpa using e1, ?_⟩
    refine ((((hasDerivAt_id x).sub_const x).smul_const (velocity m p τ (edge x))).const_add
      (F x)).congr_of_eventuallyEq ?_ |>.congr_deriv (one_smul ℝ _)
    filter_upwards [Metric.ball_mem_nhds x hρ0] with u hu
    exact lin x hx u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)

end Canon.Polygon
