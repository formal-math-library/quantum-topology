/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.LogChart
import Canon.Lemmas.MarkedSurface.DiskTangle.LogLens
import Canon.Lemmas.MarkedSurface.StateSum.Ring

/-!
# A loop around a marked point, crossed by radii

Let a closed disc be parametrised by the closed unit disc, with a marked point `p` at the centre
and no other marked point, and let the rest `K₀` of a diagram be, inside the disc, the union of
the radii in finitely many directions, crossing the boundary circle `C`.  For a state sum that is
invariant under sweeps, the loop `C` has the value `2`: `N (K₀ ∪ C) = 2 • N K₀`.

Without radii this is the relation of a loop around one marked point.  Otherwise the crossing of
`C` with one radius is resolved in a logarithmic chart (`MarkedSurface.exists_logChart`).  In
either resolution the strand that leaves `p` along this radius turns before the circle, runs
once around `p` along `C`, and leaves the disc.  The part of the strand up to the last point on
`C` and the radius that ends there bound a lens with corner `p`
(`MarkedSurface.IsLogChart.exists_lens`), into which the other radii start at `p`; sweeping the
strand across the lens replaces its loop by this radius, and the result is ambient isotopic to
`K₀` (`MarkedSurface.IsLogChart.exists_ambientIsotopic`).  So each resolution has the value
`N K₀`.

## Main results

* `MarkedSurface.IsLogChart.stateSum_smoothing`, `MarkedSurface.IsLogChart.stateSum_smoothing_neg`:
  the two resolutions have the value `N K₀`.
* `MarkedSurface.IsStateSum.puncture_of_star_of_sweep`: the loop has the value `2`.
-/

open Set Metric Topology Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- The values of `x ↦ max 0 (min 1 (1 - x))`. -/
private theorem graph_eq (a : ℝ) :
    (a ≤ 0 → max 0 (min 1 (1 - a)) = 1) ∧ (0 ≤ a → a ≤ 1 → max 0 (min 1 (1 - a)) = 1 - a) ∧
      (1 ≤ a → max 0 (min 1 (1 - a)) = 0) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]

/-- The smoothing of the cross with sign `1` is the union of the part `re w ≥ 0` of the graph of
`x ↦ max 0 (min 1 (1 - x))` with the part `re w ≤ -1` of the real axis, the side of the unit
square from `-1` to `-i`, and the part `|im w| ≥ 1` of the imaginary axis. -/
private theorem smoothing_graph_iff (a b : ℝ) :
    (b = max 0 (min 1 (1 - a)) ∧ (0 ≤ a ∨ b = 0)) ∨
        ((b = 0 ∧ a ≤ -1) ∨ (a + b = -1 ∧ a ≤ 0 ∧ b ≤ 0) ∨ (a = 0 ∧ 1 ≤ |b|)) ↔
      ((b = 0 ∧ 1 ≤ a) ∨ (a + b = 1 ∧ 0 ≤ a ∧ 0 ≤ b) ∨ (a = 0 ∧ 1 ≤ b)) ∨
        ((b = 0 ∧ a ≤ -1) ∨ (a + b = -1 ∧ a ≤ 0 ∧ b ≤ 0) ∨ (a = 0 ∧ b ≤ -1)) := by
  obtain ⟨g0, g1, g2⟩ := graph_eq a
  constructor
  · rintro (⟨hb, h0⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · rcases le_or_gt a 0 with h4 | h4
      · rw [g0 h4] at hb
        rcases h0 with h0 | h0
        · exact Or.inl (Or.inr (Or.inr ⟨le_antisymm h4 h0, hb.ge⟩))
        · linarith
      · rcases le_total a 1 with h1 | h1
        · rw [g1 h4.le h1] at hb
          exact Or.inl (Or.inr (Or.inl ⟨by linarith, h4.le, by linarith⟩))
        · rw [g2 h1] at hb
          exact Or.inl (Or.inl ⟨hb, h1⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · rcases le_abs.1 h2 with h3 | h3
      · exact Or.inl (Or.inr (Or.inr ⟨h1, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩))
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · exact Or.inl ⟨by rw [g2 h2]; exact h1, Or.inl (by linarith)⟩
    · exact Or.inl ⟨by rw [g1 h2 (by linarith)]; linarith, Or.inl h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2.trans (le_abs_self _)⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, le_abs.2 (Or.inr (by linarith))⟩))

/-- Off the two horizontal half-lines at the heights `0` and `1` over the left half-plane and
off the closed unit square, the real axis is the part `re w ≥ 0` of the graph of
`x ↦ max 0 (min 1 (1 - x))`. -/
private theorem graph_iff_of_not {a b : ℝ} (h1 : ¬(b = 1 ∧ a ≤ 0)) (h2 : ¬(b = 0 ∧ a ≤ 0))
    (h3 : ¬|a| + |b| ≤ 1) :
    b = 0 ↔ b = max 0 (min 1 (1 - a)) ∧ (0 ≤ a ∨ b = 0) := by
  obtain ⟨g0, g1, g2⟩ := graph_eq a
  constructor
  · intro hb
    have ha : 0 < a := by
      by_contra h
      exact h2 ⟨hb, not_lt.1 h⟩
    have ha1 : 1 < a := by
      by_contra h
      apply h3
      rw [hb, abs_zero, add_zero, abs_of_pos ha]
      exact not_lt.1 h
    exact ⟨by rw [g2 ha1.le]; exact hb, Or.inl ha.le⟩
  · rintro ⟨hb, -⟩
    rcases le_or_gt a 0 with h | h
    · exact absurd ⟨by rw [hb, g0 h], h⟩ h1
    · rcases le_or_gt a 1 with h' | h'
      · exfalso
        apply h3
        rw [g1 h.le h'] at hb
        rw [hb, abs_of_pos h, abs_of_nonneg (by linarith)]
        linarith
      · rw [hb, g2 h'.le]

/-- Off the half-line at the height `0` over the left half-plane and off the closed unit square,
the imaginary axis is the first side of the lens. -/
private theorem axis_iff_of_not {a b : ℝ} (h2 : ¬(b = 0 ∧ a ≤ 0)) (h3 : ¬|a| + |b| ≤ 1) :
    a = 0 ↔ (b = 0 ∧ a ≤ -1) ∨ (a + b = -1 ∧ a ≤ 0 ∧ b ≤ 0) ∨ (a = 0 ∧ 1 ≤ |b|) := by
  constructor
  · intro ha
    refine Or.inr (Or.inr ⟨ha, ?_⟩)
    by_contra h
    apply h3
    rw [ha, abs_zero, zero_add]
    exact (not_le.1 h).le
  · rintro (⟨h4, h5⟩ | ⟨h4, h5, h6⟩ | ⟨h4, -⟩)
    · exact absurd ⟨h4, by linarith⟩ h2
    · exfalso
      apply h3
      rw [abs_of_nonpos h5, abs_of_nonpos h6]
      linarith
    · exact h4

namespace IsLogChart

variable {F : ℂ → S} {K₀ : Set S} {dirs : Finset ℂ} {u₁ : ℂ} {e : OpenPartialHomeomorph S ℂ}
  {c : ℝ} {M : Set S} {N : Set S → StateModule M}

/-- **The first resolution of the loop.**  In the setting of a logarithmic chart at the end of a
radius of a disc whose only marked point is the centre, let `K₀` be closed and cross the boundary
circle.  For a state sum that is invariant under sweeps, the resolution of `K₀` with the circle
by the smoothing of sign `1` in the chart has the value `N K₀`. -/
theorem stateSum_smoothing (h : IsLogChart F K₀ dirs u₁ e c) (hN : IsStateSum M N)
    (hsweep : ∀ (B K₀ α β : Set S) (a b : S), IsSweep M B K₀ α β a b →
      (a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      N (K₀ ∪ α) = N (K₀ ∪ β))
    (hK₀ : IsClosed K₀) (hBM : F '' closedBall 0 1 ∩ M = {F 0})
    (hMe : ∀ x ∈ M, x ∉ e.source)
    (hcross : ∀ x ∈ K₀ ∩ F '' sphere 0 1, CrossesAt K₀ (F '' sphere 0 1) x)
    (hd₀ : IsCurveDiagram M K₀)
    (hd : IsCurveDiagram M
      ((K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing 1 ∩ e.target))) :
    N ((K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing 1 ∩ e.target)) = N K₀ := by
  have hu := h.norm_eq_one
  have hu0 := h.ne_zero
  have hc0 := h.pos
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpM : F 0 ∈ M := (hBM ▸ mem_singleton (F 0) : F 0 ∈ F '' closedBall 0 1 ∩ M).2
  have hMF : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ M → z = 0 := fun z hz hzM => by
    have h1 : F z ∈ F '' closedBall 0 1 ∩ M := ⟨⟨z, ball_subset_closedBall hz, rfl⟩, hzM⟩
    rw [hBM] at h1
    exact h.injOn (ball_subset_closedBall hz) (ball_subset_closedBall h0b) h1
  obtain ⟨K₁, hiso, hR2, hR3, hR4⟩ := h.exists_ambientIsotopic hMe hMF
  obtain ⟨α, L, hα, hβ, hαβ, hL, hLo, hLB, hαe, hαo⟩ := h.exists_lens
  have hd₁ : IsCurveDiagram M K₁ := hiso.isCurveDiagram hd₀
  have hdiff : F '' closedBall 0 1 \ F '' sphere 0 1 = F '' ball 0 1 := by
    rw [← h.injOn.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]
  have hballC : ∀ x ∈ F '' ball 0 1, x ∉ F '' sphere 0 1 := fun x hx => by
    rw [← hdiff] at hx
    exact hx.2
  -- the turned radius and the old radius
  have hw₀n : ‖logPolar c u₁ I‖ = 1 := by
    rw [norm_logPolar hu, I_re, zero_div, Real.exp_zero]
  have hI : I ∈ e.target := by
    rw [h.target]
    change |I.re| + |I.im| < 8
    simp
  have hb : e.symm I ∈ e.source := e.map_target hI
  have hFw₀ : F (logPolar c u₁ I) = e.symm I := ((h.symm_eq hI (by simp)).2).symm
  have hnorm : ∀ {t : ℝ} {v : ℂ}, 0 ≤ t → ‖v‖ = 1 → ((t : ℂ) * v ∈ ball (0 : ℂ) 1 ↔ t < 1) :=
    fun {t v} ht hv => by
      rw [mem_ball_zero_iff, norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht]
  have hβe : ∀ x ∈ e.source,
      (x ∈ F '' radialSegment (logPolar c u₁ I) 1 ↔ (e x).im = 1 ∧ (e x).re ≤ 0) :=
    fun x hx => by
      have h1 := h.mem_image_radialSegment_iff hx (y := 1) (r := 1) (by norm_num) one_pos
        le_rfl (v := logPolar c u₁ I) (by rw [ofReal_one, one_mul])
      rwa [Real.log_one, mul_zero] at h1
  have hρe : ∀ x ∈ e.source, (x ∈ F '' radialSegment u₁ 1 ↔ (e x).im = 0 ∧ (e x).re ≤ 0) :=
    fun x hx => by
      have h1 := h.mem_image_radialSegment_iff hx (y := 0) (r := 1) (by norm_num) one_pos
        le_rfl (v := u₁) (by simp [logPolar])
      rwa [Real.log_one, mul_zero] at h1
  have hβball : ∀ x ∈ F '' radialSegment (logPolar c u₁ I) 1, x ∉ e.source →
      x ∈ F '' ball 0 1 := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hx
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exfalso
      apply hx
      change F ((t : ℂ) * logPolar c u₁ I) ∈ e.source
      rw [h1, ofReal_one, one_mul, hFw₀]
      exact hb
    · exact ⟨_, (hnorm ht.1 hw₀n).2 h1, rfl⟩
  have hr₀ : Real.exp (-1 / c) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hc0
  have hρball : F '' radialSegment u₁ (Real.exp (-1 / c)) ⊆ F '' ball 0 1 :=
    image_mono (radialSegment_subset_ball hu hr₀)
  have hw₀dirs : ∀ u ∈ dirs, logPolar c u₁ I ≠ u := by
    intro u hu' heq
    by_cases hne : u = u₁
    · have h2 : logPolar c u₁ I = logPolar c u₁ 0 := by
        rw [heq, hne]
        simp [logPolar]
      exact I_ne_zero (logPolar_inj h.four_le hu0 (by simp) (by simp) h2)
    · have h1 := h.far u hu' hne
      have h2 : ‖logPolar c u₁ I - u₁‖ ≤ 1 / c := by
        have h3 : logPolar c u₁ I - u₁ = u₁ * (exp (I * ((1 / c : ℝ) : ℂ)) - 1) := by
          rw [logPolar, mul_sub, mul_one]
          congr 3
          push_cast
          ring
        rw [h3, norm_mul, hu, one_mul]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [← heq] at h1
      have h3 : 1 / c < 2 / c := div_lt_div_of_pos_right (by norm_num) hc0
      linarith
  -- the rest of the diagram
  have hK'closed : IsClosed (K₁ \ (F '' ball 0 1 \ K₀)) := by
    rw [sdiff_eq]
    exact hd₁.isCompact.isClosed.inter (h.isOpen.sdiff hK₀).isClosed_compl
  have hK'e : ∀ x ∈ e.source, (x ∈ K₁ \ (F '' ball 0 1 \ K₀) ↔
      (e x).im = max 0 (min 1 (1 - (e x).re)) ∧ (0 ≤ (e x).re ∨ (e x).im = 0)) :=
    fun x hx => by
      rw [mem_sdiff, hR4 x hx, mem_sdiff, h.mem_ball_iff hx, h.im_eq_zero x hx]
      refine and_congr_right fun _ => ?_
      rw [not_and_or, not_lt, not_not]
  have hK'ball : ∀ z ∈ ball (0 : ℂ) 1,
      (F z ∈ K₁ \ (F '' ball 0 1 \ K₀) ↔ F z ∈ K₁ ∧ F z ∈ K₀) := fun z hz => by
    rw [mem_sdiff, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by_contra fun h3 => h2 ⟨⟨z, hz, rfl⟩, h3⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 => h3.2 h2⟩
  have hK'off : ∀ x, x ∉ F '' ball 0 1 → x ∉ e.source →
      (x ∈ K₁ \ (F '' ball 0 1 \ K₀) ↔ x ∈ K₀) := fun x hx hxe => by
    rw [mem_sdiff, hR3 x hx hxe]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun h2 => hx h2.1⟩⟩
  -- the point of the rest in the left half-plane of the chart
  have hkey : ∀ y ∈ e.source, y ∈ K₁ \ (F '' ball 0 1 \ K₀) → (e y).re ≤ 0 →
      y = e.symm I := by
    intro y hy hyK hre
    obtain ⟨h1, h2⟩ := (hK'e y hy).1 hyK
    rw [(graph_eq _).1 hre] at h1
    have h3 : (e y).re = 0 := by
      rcases h2 with h2 | h2
      · exact le_antisymm hre h2
      · linarith
    have h4 : e y = I := Complex.ext (by rw [h3, I_re]) (by rw [h1, I_im])
    rw [← h4, e.left_inv hy]
  -- the rest with the turned radius
  have hβK₁ : F '' radialSegment (logPolar c u₁ I) 1 ⊆ K₁ := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · change F ((t : ℂ) * logPolar c u₁ I) ∈ K₁
      rw [h1, ofReal_one, one_mul, hFw₀, hR4 _ hb, e.right_inv hI, I_im, I_re,
        (graph_eq 0).1 le_rfl]
    · exact (hR2 _ ((hnorm ht.1 hw₀n).2 h1)).2 (Or.inr ⟨t, ht.1, rfl⟩)
  have hS1 : K₁ \ (F '' ball 0 1 \ K₀) ∪ F '' radialSegment (logPolar c u₁ I) 1 = K₁ := by
    refine Subset.antisymm (union_subset sdiff_subset hβK₁) fun x hx => ?_
    by_cases hxV : x ∈ F '' ball 0 1 \ K₀
    · right
      obtain ⟨⟨z, hz, rfl⟩, hzK⟩ := hxV
      rcases (hR2 z hz).1 hx with ⟨u, hu', -, t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact absurd ((h.mem_iff _ (ball_subset_closedBall hz)).2 ⟨u, hu', t, ht, rfl⟩) hzK
      · exact ⟨_, ⟨t, ⟨ht, ((hnorm ht hw₀n).1 hz).le⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨hx, hxV⟩
  -- the rest with the first side of the lens
  have hS2 : K₁ \ (F '' ball 0 1 \ K₀) ∪ α =
      (K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing 1 ∩ e.target) := by
    ext x
    by_cases hx : x ∈ e.source
    · have h1 : x ∈ (K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing 1 ∩ e.target) ↔
          e x ∈ smoothing 1 := by
        rw [e.symm_image_eq_source_inter_preimage inter_subset_right]
        constructor
        · rintro (h2 | h2)
          · exact absurd hx h2.2
          · exact h2.2.1
        · exact fun h2 => Or.inr ⟨hx, h2, e.map_source hx⟩
      rw [h1, mem_union, hK'e x hx, hαe x hx, mem_smoothing_one_iff]
      exact smoothing_graph_iff _ _
    · by_cases hxb : x ∈ F '' ball 0 1
      · obtain ⟨z, hz, rfl⟩ := hxb
        have h1 : F z ∈ (K₀ ∪ F '' sphere 0 1) \ e.source ∪
            e.symm '' (smoothing 1 ∩ e.target) ↔ F z ∈ K₀ := by
          constructor
          · rintro (⟨h2 | h2, -⟩ | ⟨w, hw, hwz⟩)
            · exact h2
            · exact absurd h2 (hballC _ ⟨z, hz, rfl⟩)
            · exact absurd (hwz ▸ e.map_target hw.2) hx
          · exact fun h2 => Or.inl ⟨Or.inl h2, hx⟩
        rw [h1, mem_union, hK'ball z hz, hαo _ hx]
        constructor
        · rintro (h2 | h2 | h2)
          · exact h2.2
          · obtain ⟨_, ⟨t, ht, rfl⟩, hzz⟩ := h2
            rw [← hzz]
            exact (h.mem_iff _ (radialSegment_subset_closedBall hu hr₀.le ⟨t, ht, rfl⟩)).2
              ⟨u₁, h.mem_dirs, t, ht.1, rfl⟩
          · exact absurd h2 (hballC _ ⟨z, hz, rfl⟩)
        · intro h2
          obtain ⟨u, hu', t, ht, rfl⟩ := (h.mem_iff _ (ball_subset_closedBall hz)).1 h2
          by_cases hne : u = u₁
          · right
            left
            rw [hne] at hz hx ⊢
            refine ⟨_, ⟨t, ⟨ht, ?_⟩, rfl⟩, rfl⟩
            by_contra htr
            rw [not_le] at htr
            apply hx
            have ht1 : t < 1 := (hnorm ht hu).1 hz
            have ht0 : 0 < t := (Real.exp_pos _).trans htr
            have hlog1 : -1 < c * Real.log t := by
              have h3 : -1 / c < Real.log t := by
                rwa [Real.lt_log_iff_exp_lt ht0]
              rw [div_lt_iff₀ hc0] at h3
              linarith
            have hlog2 : c * Real.log t < 0 :=
              mul_neg_of_pos_of_neg hc0 (Real.log_neg ht0 ht1)
            have hw : ((c * Real.log t : ℝ) : ℂ) ∈ e.target := by
              rw [h.target]
              change |((c * Real.log t : ℝ) : ℂ).re| + |((c * Real.log t : ℝ) : ℂ).im| < 8
              rw [ofReal_re, ofReal_im, abs_zero, add_zero, abs_of_neg hlog2]
              linarith
            have h3 := (h.symm_eq hw (by rw [ofReal_re]; exact hlog2.le)).2
            rw [logPolar_log hc0.ne' ht0] at h3
            rw [← h3]
            exact e.map_target hw
          · exact Or.inl ⟨(hR2 _ hz).2 (Or.inl ⟨u, hu', hne, t, ht, rfl⟩), h2⟩
      · have h1 : x ∈ (K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing 1 ∩ e.target) ↔
            x ∈ K₀ ∨ x ∈ F '' sphere 0 1 := by
          constructor
          · rintro (⟨h2, -⟩ | ⟨w, hw, rfl⟩)
            · exact h2
            · exact absurd (e.map_target hw.2) hx
          · exact fun h2 => Or.inl ⟨h2, hx⟩
        rw [h1, mem_union, hK'off x hxb hx, hαo x hx]
        constructor
        · rintro (h2 | h2 | h2)
          · exact Or.inl h2
          · exact absurd (hρball h2) hxb
          · exact Or.inr h2
        · rintro (h2 | h2)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h2)
  -- the sweep
  have hsw : IsSweep M L (K₁ \ (F '' ball 0 1 \ K₀)) α
      (F '' radialSegment (logPolar c u₁ I) 1) (F 0) (e.symm I) := by
    refine ⟨hL, hLo, ?_, hα, hβ, hαβ, hK'closed, ?_, by rw [hS2]; exact hd,
      by rw [hS1]; exact hd₁⟩
    · intro x hx
      have h1 : x ∈ F '' closedBall 0 1 ∩ M := ⟨hLB hx.1, hx.2⟩
      rw [hBM] at h1
      exact Or.inl h1
    · rintro x ⟨hxK, hxαβ⟩ hxp hxb
      -- the point lies off the chart
      have hxe : x ∉ e.source := by
        intro hx
        refine hxb (hkey x hx hxK ?_)
        rcases hxαβ with h1 | h1
        · rcases (hαe x hx).1 h1 with ⟨-, h2⟩ | ⟨-, h2, -⟩ | ⟨h2, -⟩
          · linarith
          · exact h2
          · exact h2.le
        · exact ((hβe x hx).1 h1).2
      -- and off the interior of the disc
      have hxball : x ∉ F '' ball 0 1 := by
        rintro ⟨z, hz, rfl⟩
        obtain ⟨hzK₁, hzK₀⟩ := (hK'ball z hz).1 hxK
        have hz0 : z = 0 := by
          have hcase : (∃ t : ℝ, 0 ≤ t ∧ z = t * u₁) ∨
              ∃ t : ℝ, 0 ≤ t ∧ z = t * logPolar c u₁ I := by
            rcases hxαβ with h1 | h1
            · rcases (hαo _ hxe).1 h1 with ⟨_, ⟨t, ht, rfl⟩, hzz⟩ | h2
              · exact Or.inl ⟨t, ht.1, (h.injOn
                  (radialSegment_subset_closedBall hu hr₀.le ⟨t, ht, rfl⟩)
                  (ball_subset_closedBall hz) hzz).symm⟩
              · exact absurd h2 (hballC _ ⟨z, hz, rfl⟩)
            · obtain ⟨_, ⟨t, ht, rfl⟩, hzz⟩ := h1
              exact Or.inr ⟨t, ht.1, (h.injOn
                (radialSegment_subset_closedBall hw₀n le_rfl ⟨t, ht, rfl⟩)
                (ball_subset_closedBall hz) hzz).symm⟩
          rcases hcase with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · rcases (hR2 _ hz).1 hzK₁ with ⟨u, hu', hne, t', ht', heq⟩ | ⟨t', ht', heq⟩
            · rw [(eq_zero_of_ofReal_mul_eq ht ht' hu (h.norm_dirs u hu') (Ne.symm hne) heq).1,
                ofReal_zero, zero_mul]
            · rw [(eq_zero_of_ofReal_mul_eq ht ht' hu hw₀n
                (Ne.symm (hw₀dirs u₁ h.mem_dirs)) heq).1, ofReal_zero, zero_mul]
          · obtain ⟨u, hu', t', ht', heq⟩ := (h.mem_iff _ (ball_subset_closedBall hz)).1 hzK₀
            rw [(eq_zero_of_ofReal_mul_eq ht ht' hw₀n (h.norm_dirs u hu') (hw₀dirs u hu')
              heq).1, ofReal_zero, zero_mul]
        exact hxp (by rw [hz0])
      -- so it is a crossing of `K₀` with the boundary circle
      have hxK₀ : x ∈ K₀ := (hK'off x hxball hxe).1 hxK
      have hxC : x ∈ F '' sphere 0 1 := by
        rcases hxαβ with h1 | h1
        · rcases (hαo x hxe).1 h1 with h2 | h2
          · exact absurd (hρball h2) hxball
          · exact h2
        · exact absurd (hβball x h1 hxe) hxball
      have hQT : {w : ℂ | |w.re| + |w.im| ≤ 1} ⊆ e.target := fun w hw => by
        rw [h.target]
        have hw' : |w.re| + |w.im| ≤ 1 := hw
        exact lt_of_le_of_lt hw' (by norm_num)
      have hρarc := (isArc_radialSegment one_pos hu0).image
        (h.continuousOn.mono (radialSegment_subset_closedBall hu le_rfl))
        (h.injOn.mono (radialSegment_subset_closedBall hu le_rfl))
      have hUo : IsOpen (F '' radialSegment (logPolar c u₁ I) 1 ∪ F '' radialSegment u₁ 1 ∪
          e.symm '' {w : ℂ | |w.re| + |w.im| ≤ 1})ᶜ :=
        ((hβ.isCompact.isClosed.union hρarc.isCompact.isClosed).union
          (isCompact_square.image_of_continuousOn
            (e.continuousOn_symm.mono hQT)).isClosed).isOpen_compl
      have hρ1 : ∀ y ∈ F '' radialSegment u₁ 1, y ∈ F '' ball 0 1 ∨ y ∈ e.source := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        rcases eq_or_lt_of_le ht.2 with h1 | h1
        · right
          have h0T : (0 : ℂ) ∈ e.target := hQT (by simp)
          have h2 := (h.symm_eq h0T (by simp)).2
          change F ((t : ℂ) * u₁) ∈ e.source
          rw [h1, ofReal_one, one_mul]
          have h3 : logPolar c u₁ 0 = u₁ := by simp [logPolar]
          rw [h3] at h2
          rw [← h2]
          exact e.map_target h0T
        · exact Or.inl ⟨_, (hnorm ht.1 hu).2 h1, rfl⟩
      have hQe : ∀ y ∈ e.source, (y ∈ e.symm '' {w : ℂ | |w.re| + |w.im| ≤ 1} ↔
          |(e y).re| + |(e y).im| ≤ 1) := fun y hy => by
        rw [e.symm_image_eq_source_inter_preimage hQT]
        exact ⟨fun h1 => h1.2, fun h1 => ⟨hy, h1⟩⟩
      have hQs : e.symm '' {w : ℂ | |w.re| + |w.im| ≤ 1} ⊆ e.source := by
        rintro _ ⟨w, hw, rfl⟩
        exact e.map_target (hQT hw)
      have hxU : x ∈ (F '' radialSegment (logPolar c u₁ I) 1 ∪ F '' radialSegment u₁ 1 ∪
          e.symm '' {w : ℂ | |w.re| + |w.im| ≤ 1})ᶜ := by
        rintro ((h1 | h1) | h1)
        · exact hxball (hβball x h1 hxe)
        · exact (hρ1 x h1).elim hxball hxe
        · exact hxe (hQs h1)
      refine (hcross x ⟨hxK₀, hxC⟩).of_inter_eq hUo hxU ?_ ?_
      · -- the rest agrees with `K₀` near the point
        ext y
        simp only [mem_inter_iff]
        refine and_congr_left fun hyU => ?_
        have hyβ : y ∉ F '' radialSegment (logPolar c u₁ I) 1 := fun h1 =>
          hyU (Or.inl (Or.inl h1))
        have hyρ : y ∉ F '' radialSegment u₁ 1 := fun h1 => hyU (Or.inl (Or.inr h1))
        have hyQ : y ∉ e.symm '' {w : ℂ | |w.re| + |w.im| ≤ 1} := fun h1 => hyU (Or.inr h1)
        by_cases hy : y ∈ e.source
        · rw [hK'e y hy, h.im_eq_zero y hy]
          exact graph_iff_of_not (fun h1 => hyβ ((hβe y hy).2 h1))
            (fun h1 => hyρ ((hρe y hy).2 h1)) fun h1 => hyQ ((hQe y hy).2 h1)
        · by_cases hyb : y ∈ F '' ball 0 1
          · obtain ⟨z, hz, rfl⟩ := hyb
            rw [hK'ball z hz]
            refine ⟨fun h1 => ⟨?_, h1⟩, fun h1 => h1.2⟩
            obtain ⟨u, hu', t, ht, rfl⟩ := (h.mem_iff _ (ball_subset_closedBall hz)).1 h1
            by_cases hne : u = u₁
            · exfalso
              rw [hne] at hz hyρ
              exact hyρ ⟨_, ⟨t, ⟨ht, ((hnorm ht hu).1 hz).le⟩, rfl⟩, rfl⟩
            · exact (hR2 _ hz).2 (Or.inl ⟨u, hu', hne, t, ht, rfl⟩)
          · exact (hK'off y hyb hy).symm
      · -- the boundary of the lens agrees with the boundary circle near the point
        ext y
        simp only [mem_inter_iff]
        refine and_congr_left fun hyU => ?_
        have hyβ : y ∉ F '' radialSegment (logPolar c u₁ I) 1 := fun h1 =>
          hyU (Or.inl (Or.inl h1))
        have hyρ : y ∉ F '' radialSegment u₁ 1 := fun h1 => hyU (Or.inl (Or.inr h1))
        have hyQ : y ∉ e.symm '' {w : ℂ | |w.re| + |w.im| ≤ 1} := fun h1 => hyU (Or.inr h1)
        have hyα : y ∈ α ∪ F '' radialSegment (logPolar c u₁ I) 1 ↔ y ∈ α :=
          ⟨fun h1 => h1.resolve_right hyβ, fun h1 => Or.inl h1⟩
        rw [hyα]
        by_cases hy : y ∈ e.source
        · rw [h.mem_sphere_iff hy, hαe y hy]
          exact axis_iff_of_not (fun h1 => hyρ ((hρe y hy).2 h1))
            fun h1 => hyQ ((hQe y hy).2 h1)
        · rw [hαo y hy]
          refine ⟨fun h1 => Or.inr h1, fun h1 => h1.resolve_left fun h2 => hyρ ?_⟩
          obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h2
          exact ⟨_, ⟨t, ⟨ht.1, ht.2.trans hr₀.le⟩, rfl⟩, rfl⟩
  have h1 := hsweep L _ α _ (F 0) (e.symm I) hsw (fun hn => absurd hpM hn) fun _ =>
    ⟨e.source, e.open_source.mem_nhds hb, fun y hy => by
      rw [mem_singleton_iff]
      exact hkey y hy.2 hy.1.1 ((h.re_nonpos y hy.2).1 (hLB hy.1.2))⟩
  rw [hS2, hS1] at h1
  rw [h1]
  exact (hN.isotopy K₀ K₁ hd₀ hd₁ hiso).symm

/-- A subset of the plane that is invariant under complex conjugation is its own image. -/
private theorem conj_image {A : Set ℂ} (hA : ∀ z, z ∈ A → starRingEnd ℂ z ∈ A) :
    starRingEnd ℂ '' A = A := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hA w hw
  · exact fun hz => ⟨starRingEnd ℂ z, hA z hz, conj_conj z⟩

private theorem conj_image_ball : starRingEnd ℂ '' ball (0 : ℂ) 1 = ball 0 1 :=
  conj_image fun z hz => by
    rw [mem_ball_zero_iff, norm_conj]
    exact mem_ball_zero_iff.1 hz

private theorem conj_image_closedBall : starRingEnd ℂ '' closedBall (0 : ℂ) 1 = closedBall 0 1 :=
  conj_image fun z hz => by
    rw [mem_closedBall_zero_iff, norm_conj]
    exact mem_closedBall_zero_iff.1 hz

private theorem conj_image_sphere : starRingEnd ℂ '' sphere (0 : ℂ) 1 = sphere 0 1 :=
  conj_image fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_conj]
    exact mem_sphere_zero_iff_norm.1 hz

/-- Complex conjugation commutes with the logarithmic polar coordinates. -/
private theorem conj_logPolar (c : ℝ) (u w : ℂ) :
    starRingEnd ℂ (logPolar c u w) = logPolar c (starRingEnd ℂ u) (starRingEnd ℂ w) := by
  rw [logPolar, logPolar, map_mul, ← exp_conj, map_div₀, conj_ofReal]

omit [T2Space S] in
/-- **The mirror image of a logarithmic chart.**  Composing the parametrisation and the chart
with complex conjugation gives a logarithmic chart for the conjugate directions. -/
theorem conj (h : IsLogChart F K₀ dirs u₁ e c) :
    IsLogChart (F ∘ starRingEnd ℂ) K₀ (dirs.image (starRingEnd ℂ)) (starRingEnd ℂ u₁)
      (e.transHomeomorph conjLIE.toHomeomorph) c := by
  have hmaps : MapsTo (starRingEnd ℂ) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_conj]
    exact mem_closedBall_zero_iff.1 hz
  refine ⟨h.continuousOn.comp continuous_conj.continuousOn hmaps, ?_, ?_, ?_,
    Finset.mem_image_of_mem _ h.mem_dirs, ?_, ?_, ?_, ?_, ?_, h.four_le, ?_⟩
  · intro z hz w hw hzw
    exact (starRingEnd ℂ).injective (h.injOn (hmaps hz) (hmaps hw) hzw)
  · rw [image_comp, conj_image_ball]
    exact h.isOpen
  · intro u hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
    rw [norm_conj]
    exact h.norm_dirs v hv
  · intro z hz
    rw [Function.comp_apply, h.mem_iff _ (hmaps hz)]
    constructor
    · rintro ⟨u, hu', t, ht, heq⟩
      refine ⟨starRingEnd ℂ u, Finset.mem_image_of_mem _ hu', t, ht, ?_⟩
      rw [← conj_conj z, heq, map_mul, conj_ofReal]
    · rintro ⟨u', hu', t, ht, rfl⟩
      obtain ⟨u, hu'', rfl⟩ := Finset.mem_image.1 hu'
      exact ⟨u, hu'', t, ht, by rw [map_mul, conj_ofReal, conj_conj]⟩
  · ext w
    change starRingEnd ℂ w ∈ e.target ↔ |w.re| + |w.im| < 8
    rw [h.target]
    change |(starRingEnd ℂ w).re| + |(starRingEnd ℂ w).im| < 8 ↔ _
    rw [conj_re, conj_im, abs_neg]
  · intro x hx
    change x ∈ K₀ ↔ (starRingEnd ℂ (e x)).im = 0
    rw [conj_im, neg_eq_zero]
    exact h.im_eq_zero x hx
  · intro x hx
    change x ∈ (F ∘ starRingEnd ℂ) '' closedBall 0 1 ↔ (starRingEnd ℂ (e x)).re ≤ 0
    rw [image_comp, conj_image_closedBall, conj_re]
    exact h.re_nonpos x hx
  · intro z hz hs
    change z = logPolar c (starRingEnd ℂ u₁) (starRingEnd ℂ (e (F (starRingEnd ℂ z))))
    rw [← conj_logPolar, ← h.eq_logPolar _ (hmaps hz) hs, conj_conj]
  · intro u' hu' hne
    obtain ⟨u, hu'', rfl⟩ := Finset.mem_image.1 hu'
    rw [← map_sub, norm_conj]
    exact h.far u hu'' fun h1 => hne (by rw [h1])

/-- **The second resolution of the loop**: the mirror image of
`MarkedSurface.IsLogChart.stateSum_smoothing`. -/
theorem stateSum_smoothing_neg (h : IsLogChart F K₀ dirs u₁ e c) (hN : IsStateSum M N)
    (hsweep : ∀ (B K₀ α β : Set S) (a b : S), IsSweep M B K₀ α β a b →
      (a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      N (K₀ ∪ α) = N (K₀ ∪ β))
    (hK₀ : IsClosed K₀) (hBM : F '' closedBall 0 1 ∩ M = {F 0})
    (hMe : ∀ x ∈ M, x ∉ e.source)
    (hcross : ∀ x ∈ K₀ ∩ F '' sphere 0 1, CrossesAt K₀ (F '' sphere 0 1) x)
    (hd₀ : IsCurveDiagram M K₀)
    (hd : IsCurveDiagram M
      ((K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing (-1) ∩ e.target))) :
    N ((K₀ ∪ F '' sphere 0 1) \ e.source ∪ e.symm '' (smoothing (-1) ∩ e.target)) = N K₀ := by
  have hsph : (F ∘ starRingEnd ℂ) '' sphere (0 : ℂ) 1 = F '' sphere 0 1 := by
    rw [image_comp, conj_image_sphere]
  have hcb : (F ∘ starRingEnd ℂ) '' closedBall (0 : ℂ) 1 = F '' closedBall 0 1 := by
    rw [image_comp, conj_image_closedBall]
  have hsm : (e.transHomeomorph conjLIE.toHomeomorph).symm ''
      (smoothing 1 ∩ (e.transHomeomorph conjLIE.toHomeomorph).target) =
      e.symm '' (smoothing (-1) ∩ e.target) := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨starRingEnd ℂ w, ⟨?_, hw2⟩, rfl⟩
      rw [conj_mem_smoothing_iff, neg_neg]
      exact hw1
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨starRingEnd ℂ w, ⟨?_, ?_⟩, ?_⟩
      · rw [conj_mem_smoothing_iff]
        exact hw1
      · change starRingEnd ℂ (starRingEnd ℂ w) ∈ e.target
        rw [conj_conj]
        exact hw2
      · change e.symm (starRingEnd ℂ (starRingEnd ℂ w)) = e.symm w
        rw [conj_conj]
  have h1 := h.conj.stateSum_smoothing hN hsweep hK₀
    (by rw [hcb, Function.comp_apply, map_zero]; exact hBM) hMe
    (by rw [hsph]; exact hcross) hd₀ (by rw [hsph, hsm]; exact hd)
  rw [hsph, hsm] at h1
  exact h1

end IsLogChart

variable {M : Set S} {N : Set S → StateModule M}

/-- **A loop around a marked point, crossed by radii, from the sweep.**  Let a state sum be
invariant under sweeps.  In a disc parametrised by the closed unit disc, with the marked point
`p` at the centre and no other marked point, let `K₀` be the union of the radii in the
directions `dirs`, crossing the boundary circle `C`.  Then the loop `C` is `2`: the crossing at
the end of one radius is resolved, and in either resolution the loop around `p` is swept away
across a lens with the corner `p`. -/
theorem IsStateSum.puncture_of_star_of_sweep (hN : IsStateSum M N) (hM : M.Finite)
    (hsweep : ∀ (B K₀ α β : Set S) (a b : S), IsSweep M B K₀ α β a b →
      (a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      N (K₀ ∪ α) = N (K₀ ∪ β))
    {B C K₀ : Set S} {p : S} (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f)
    (hfB : range f = B) (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = C) (hBo : IsOpen (B \ C))
    (hfp : f ⟨0, mem_closedBall_self zero_le_one⟩ = p) (hBM : B ∩ M = {p})
    (dirs : Finset ℂ) (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (hK₀B : f ⁻¹' K₀ = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ MarkedSurface.star dirs})
    (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x)
    (hd₀ : IsCurveDiagram M K₀) (hd : IsCurveDiagram M (K₀ ∪ C)) :
    N (K₀ ∪ C) = (2 : ℤ) • N K₀ := by
  rcases dirs.eq_empty_or_nonempty with rfl | ⟨u₁, hu₁⟩
  · -- no radius: the loop bounds a disc off the rest of the diagram
    have hBK : B ∩ K₀ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxB, hxK⟩
      rw [← hfB] at hxB
      obtain ⟨z, rfl⟩ := hxB
      have h1 : z ∈ f ⁻¹' K₀ := hxK
      rw [hK₀B] at h1
      obtain ⟨u, hu, -⟩ := h1
      exact absurd hu (Finset.notMem_empty u)
    have hpC : p ∉ C := by
      rw [← hfC, ← hfp]
      rintro ⟨z, hz, hzp⟩
      have h1 : ‖(z : ℂ)‖ = 1 := hz
      rw [hf.injective hzp, norm_zero] at h1
      exact zero_ne_one h1
    exact hN.puncture (K₀ ∪ C) K₀ p hd hd₀
      ⟨B, C, ⟨f, hf, hfB, hfC⟩, rfl, hBK, hBM, singleton_inter_eq_empty.2 hpC⟩
  · -- the parametrisation as a map of the plane
    classical
    set F : ℂ → S := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else p with hFdef
    have hFf : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1), F z = f ⟨z, hz⟩ := fun z hz =>
      dif_pos hz
    have hFc : ContinuousOn F (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : (closedBall (0 : ℂ) 1).domRestrict F = f := funext fun z => hFf z z.2
      rw [h1]
      exact hf.continuous
    have hFi : InjOn F (closedBall 0 1) := by
      intro z hz w hw hzw
      rw [hFf z hz, hFf w hw] at hzw
      exact congrArg Subtype.val (hf.injective hzw)
    have hFB : F '' closedBall 0 1 = B := by
      rw [← hfB]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, (hFf z hz).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, z.2, hFf z z.2⟩
    have hFC : F '' sphere 0 1 = C := by
      rw [← hfC]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz,
          (hFf z _).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hFf z z.2⟩
    have hFball : F '' ball 0 1 = B \ C := by
      rw [← hFB, ← hFC, ← hFi.image_sdiff_subset sphere_subset_closedBall,
        closedBall_sdiff_sphere]
    have hF0 : F 0 = p := (hFf 0 (mem_closedBall_self zero_le_one)).trans hfp
    -- the crossing at the end of the radius
    have hu₁n : ‖u₁‖ = 1 := hdirs u₁ hu₁
    have hu₁b : u₁ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hu₁n]
    have hy₁C : f ⟨u₁, hu₁b⟩ ∈ C := hfC ▸ ⟨⟨u₁, hu₁b⟩, hu₁n, rfl⟩
    have hy₁K : f ⟨u₁, hu₁b⟩ ∈ K₀ := by
      have h1 : (⟨u₁, hu₁b⟩ : closedBall (0 : ℂ) 1) ∈ f ⁻¹' K₀ := by
        rw [hK₀B]
        exact ⟨u₁, hu₁, 1, zero_le_one, by rw [ofReal_one, one_mul]⟩
      exact h1
    have hy₁M : f ⟨u₁, hu₁b⟩ ∈ Mᶜ := by
      intro hm
      have h1 : f ⟨u₁, hu₁b⟩ ∈ B ∩ M := ⟨hfB ▸ mem_range_self _, hm⟩
      rw [hBM, mem_singleton_iff, ← hfp] at h1
      have h2 := congrArg Subtype.val (hf.injective h1)
      have h3 : u₁ = 0 := h2
      rw [h3, norm_zero] at hu₁n
      exact zero_ne_one hu₁n
    obtain ⟨δ, hδ, -, hδdirs⟩ := exists_pos_forall_two_mul_le_norm_sub dirs u₁
    obtain ⟨e, c, hc₀, hcpos, hys, hy0, heU, het, heK, heB, heexp⟩ :=
      exists_logChart hf hfB hfC hBo hdirs hK₀B (u₁ := ⟨u₁, hu₁b⟩) hu₁
        (hcross _ ⟨hy₁K, hy₁C⟩) hM.isClosed.isOpen_compl hy₁M (max 4 (1 / δ))
        (R := 8) (by norm_num)
    have hlog : IsLogChart F K₀ dirs u₁ e c :=
      { continuousOn := hFc
        injOn := hFi
        isOpen := hFball ▸ hBo
        norm_dirs := hdirs
        mem_dirs := hu₁
        mem_iff := fun z hz => by
          rw [hFf z hz]
          exact Set.ext_iff.1 hK₀B ⟨z, hz⟩
        target := het
        im_eq_zero := heK
        re_nonpos := fun x hx => by
          rw [hFB]
          exact heB x hx
        eq_logPolar := fun z hz hs => by
          rw [hFf z hz] at hs ⊢
          exact heexp ⟨z, hz⟩ hs
        four_le := (le_max_left _ _).trans hc₀
        far := fun u hu hne => by
          have h1 : 1 / δ ≤ c := (le_max_right _ _).trans hc₀
          have h2 : 1 / c ≤ δ := by
            rw [div_le_iff₀ hcpos]
            rw [div_le_iff₀ hδ] at h1
            linarith
          have h3 := hδdirs u hu hne
          have h4 : 2 / c = 2 * (1 / c) := by ring
          rw [h4]
          linarith }
    -- the two resolutions
    have hres : IsResolution M (K₀ ∪ C) (f ⟨u₁, hu₁b⟩)
        ((K₀ ∪ C) \ e.source ∪ e.symm '' (smoothing 1 ∩ e.target))
        ((K₀ ∪ C) \ e.source ∪ e.symm '' (smoothing (-1) ∩ e.target)) := by
      have hsm : ∀ ε : ℝ, e '' (((K₀ ∪ C) \ e.source ∪ e.symm '' (smoothing ε ∩ e.target)) ∩
          e.source) = smoothing ε ∩ e.target := fun ε => by
        rw [image_inter_source_eq_iff]
        intro x hx
        constructor
        · rintro (h1 | ⟨w, hw, rfl⟩)
          · exact absurd hx h1.2
          · rw [e.right_inv hw.2]
            exact hw.1
        · exact fun h1 => Or.inr ⟨e x, ⟨h1, e.map_source hx⟩, e.left_inv hx⟩
      have hout : ∀ ε : ℝ, ((K₀ ∪ C) \ e.source ∪ e.symm '' (smoothing ε ∩ e.target)) \
          e.source = (K₀ ∪ C) \ e.source := fun ε => by
        ext x
        constructor
        · rintro ⟨h1 | ⟨w, hw, rfl⟩, hx⟩
          · exact h1
          · exact absurd (e.map_target hw.2) hx
        · exact fun h1 => ⟨Or.inl h1, h1.2⟩
      refine ⟨e, hys, hy0, fun w hw => ?_, fun x hx => absurd hx.2 (heU hx.1), ?_, hsm 1,
        hsm (-1), hout 1, hout (-1)⟩
      · rw [het]
        have hw' : |w.re| + |w.im| ≤ 1 := hw
        exact lt_of_le_of_lt hw' (by norm_num)
      · rw [image_inter_source_eq_iff]
        intro x hx
        rw [mem_union, heK x hx, ← hFC, hlog.mem_sphere_iff hx]
        exact or_comm
    have hd₁ := hres.isCurveDiagram_left hd
    have hd₂ := hres.isCurveDiagram_right hd
    rw [hN.resolution _ _ _ _ hd hd₁ hd₂ hres]
    have hBM' : F '' closedBall 0 1 ∩ M = {F 0} := by rw [hFB, hBM, hF0]
    have hMe : ∀ x ∈ M, x ∉ e.source := fun x hxM hx => heU hx hxM
    rw [← hFC] at hcross hd₁ hd₂ ⊢
    rw [hlog.stateSum_smoothing hN hsweep hK₀ hBM' hMe hcross hd₀ hd₁,
      hlog.stateSum_smoothing_neg hN hsweep hK₀ hBM' hMe hcross hd₀ hd₂, two_smul]

end MarkedSurface
