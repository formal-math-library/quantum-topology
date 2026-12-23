/-
Centres and radii of a concentrating sequence of measures.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Centres and radii of concentration

Let finite measures `μ n` without mass on spheres have the limit mass `m` at a point `z₀`: small
closed balls about `z₀` eventually carry nearly `m`.  For `0 < t < m` and a closed set `C` of
admissible centres that contains `z₀` there are centres in `C` tending to `z₀` and radii tending to
zero such that the ball of that radius carries exactly `t`, while no ball of smaller radius with
an admissible centre near `z₀` does.  These are the centres and scales of the rescaling in
Gromov's compactness theorem: the choice needs no point where the derivative is largest.

## Main definitions

* `Symplectic.GromovCompactness.HasLimitMass μ z m`: the limit mass at a point.
* `Symplectic.GromovCompactness.IsConcentrationScale μ C z₀ m t p δ`: centres and radii.

## Main results

* `Symplectic.GromovCompactness.continuousOn_real_closedBall`: the mass of a ball is continuous
  in its centre and radius.
* `Symplectic.GromovCompactness.HasLimitMass.exists_isConcentrationScale`: existence.
* `Symplectic.GromovCompactness.IsConcentrationScale.eventually_real_annulus_le`: outside the
  chosen balls there is eventually at most `m - t`.
-/

open Filter Set Metric MeasureTheory
open scoped Topology

namespace Symplectic.GromovCompactness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Small closed balls about `z` eventually carry nearly the mass `m`. -/
def HasLimitMass (μ : ℕ → Measure X) (z : X) (m : ℝ) : Prop :=
  ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ᶠ n in atTop, |(μ n).real (closedBall z ε) - m| < η

/-- The centres `p n` in `C` tend to `z₀` and the radii `δ n` to zero, the ball they give carries
`t`, and no smaller ball with centre in `C` near `z₀` carries as much.  The mass at `z₀` is `m`. -/
structure IsConcentrationScale (μ : ℕ → Measure X) (C : Set X) (z₀ : X) (m t : ℝ) (p : ℕ → X)
    (δ : ℕ → ℝ) : Prop where
  /-- The mass at the point. -/
  hasLimitMass : HasLimitMass μ z₀ m
  /-- The mass in the chosen balls is below the limit mass. -/
  lt : t < m
  /-- The centres are admissible. -/
  mem : ∀ n, p n ∈ C
  /-- The centres tend to the point. -/
  tendsto_center : Tendsto p atTop (𝓝 z₀)
  /-- The radii are positive. -/
  radius_pos : ∀ n, 0 < δ n
  /-- The radii tend to zero. -/
  tendsto_radius : Tendsto δ atTop (𝓝 0)
  /-- Eventually the chosen balls carry exactly `t`. -/
  real_ball : ∀ᶠ n in atTop, (μ n).real (closedBall (p n) (δ n)) = t
  /-- Eventually smaller balls with admissible centres near the point carry less. -/
  minimal : ∃ ε₁ > 0, ∀ᶠ n in atTop, ∀ q ∈ C ∩ closedBall z₀ ε₁, ∀ r < δ n,
    (μ n).real (closedBall q r) < t

/-- For a finite measure without mass on spheres the mass of a closed ball is continuous in the
centre and the radius. -/
theorem continuousOn_real_closedBall (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ (x : X) (r : ℝ), μ (sphere x r) = 0) :
    Continuous fun x : X × ℝ => μ.real (closedBall x.1 x.2) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 x)
      measurableSet_closedBall (fun y => measurableSet_closedBall) ?_)
  have hae : ∀ᵐ z ∂μ, z ∉ sphere x.1 x.2 := measure_eq_zero_iff_ae_notMem.1 (hμ _ _)
  filter_upwards [hae] with z hz
  have hc : Continuous fun y : X × ℝ => dist z y.1 - y.2 := by fun_prop
  rcases lt_trichotomy (dist z x.1) x.2 with h | h | h
  · filter_upwards [(hc.tendsto x).eventually_lt_const (sub_neg.2 h)] with y hy
    simp only [mem_closedBall]
    exact iff_of_true (by linarith) h.le
  · exact absurd (mem_sphere.2 h) hz
  · filter_upwards [(hc.tendsto x).eventually_const_lt (sub_pos.2 h)] with y hy
    simp only [mem_closedBall]
    exact iff_of_false (by linarith) (not_le.2 h)

/-- Among the balls with centres in a compact set and radius at most `R` that carry at least `t`
there is one of least radius; it carries exactly `t`. -/
theorem exists_least_radius (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ (x : X) (r : ℝ), μ (sphere x r) = 0) {K : Set X} (hK : IsCompact K) {t R : ℝ}
    (ht : 0 < t) (hR : 0 ≤ R) {x : X} (hx : x ∈ K) (hxR : t ≤ μ.real (closedBall x R)) :
    ∃ p ∈ K, ∃ δ ∈ Ioc 0 R, μ.real (closedBall p δ) = t ∧
      ∀ q ∈ K, ∀ r < δ, μ.real (closedBall q r) < t := by
  have hf := continuousOn_real_closedBall μ hμ
  have hneg : ∀ (q : X) (r : ℝ), r ≤ 0 → μ.real (closedBall q r) = 0 := by
    intro q r hr
    have : μ (closedBall q r) = 0 := by
      refine measure_mono_null (closedBall_subset_closedBall hr) ?_
      rw [closedBall_zero, ← sphere_zero]
      exact hμ q 0
    simp [measureReal_def, this]
  set A : Set (X × ℝ) := (K ×ˢ Icc 0 R) ∩ {y | t ≤ μ.real (closedBall y.1 y.2)} with hA
  have hAc : IsCompact A := (hK.prod isCompact_Icc).inter_right (isClosed_le continuous_const hf)
  obtain ⟨y, hy, hmin⟩ := hAc.exists_isMinOn ⟨(x, R), ⟨hx, hR, le_rfl⟩, hxR⟩ continuous_snd.continuousOn
  obtain ⟨p, δ⟩ := y
  have hless : ∀ q ∈ K, ∀ r < δ, μ.real (closedBall q r) < t := by
    intro q hq r hr
    rcases le_or_gt r 0 with h | h
    · rw [hneg q r h]; exact ht
    · by_contra hge
      have hmem : (q, r) ∈ A := ⟨⟨hq, h.le, hr.le.trans hy.1.2.2⟩, not_lt.1 hge⟩
      exact absurd (hmin hmem) (not_le.2 hr)
  have hδ : 0 < δ := by
    rcases eq_or_lt_of_le hy.1.2.1 with h | h
    · refine absurd (show t ≤ μ.real (closedBall p δ) from hy.2) (not_le.2 ?_)
      have h0 : δ ≤ 0 := h.ge
      rw [hneg p δ h0]
      exact ht
    · exact h
  refine ⟨p, hy.1.1, δ, ⟨hδ, hy.1.2.2⟩, le_antisymm ?_ hy.2, hless⟩
  refine le_of_tendsto ((hf.comp (Continuous.prodMk_right p)).tendsto δ |>.mono_left
    (nhdsWithin_le_nhds (s := Iio δ))) ?_
  exact eventually_nhdsWithin_of_forall fun r hr => (hless p hy.1.1 r hr).le

variable [ProperSpace X]

/-- **Existence of centres and radii of concentration.** -/
theorem HasLimitMass.exists_isConcentrationScale {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)]
    (hμ : ∀ n (x : X) (r : ℝ), μ n (sphere x r) = 0) {z₀ : X} {m t : ℝ}
    (hm : HasLimitMass μ z₀ m) {C : Set X} (hC : IsClosed C) (hz₀ : z₀ ∈ C) (ht : 0 < t)
    (htm : t < m) :
    ∃ p δ, IsConcentrationScale μ C z₀ m t p δ := by
  classical
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η < m - t ∧ 2 * η < t :=
    ⟨min ((m - t) / 2) (t / 3), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right ((m - t) / 2) (t / 3)]⟩
  obtain ⟨ε₀, hε₀, hball⟩ := hm η hη
  set ε₁ := ε₀ / 2 with hε₁
  have hε₁0 : 0 < ε₁ := half_pos hε₀
  have hK : IsCompact (C ∩ closedBall z₀ ε₁) := (isCompact_closedBall z₀ ε₁).inter_left hC
  have hzK : z₀ ∈ C ∩ closedBall z₀ ε₁ := ⟨hz₀, mem_closedBall_self hε₁0.le⟩
  set G : ℕ → Prop := fun n => t ≤ (μ n).real (closedBall z₀ ε₁) with hG
  have hevG : ∀ᶠ n in atTop, G n := by
    filter_upwards [hball ε₁ ⟨hε₁0, by linarith⟩] with n hn
    have := (abs_lt.1 hn).1
    simp only [hG]
    linarith
  have hex : ∀ n, ∃ p ∈ C ∩ closedBall z₀ ε₁, ∃ δ > 0, G n → δ ≤ ε₁ ∧
      (μ n).real (closedBall p δ) = t ∧
        ∀ q ∈ C ∩ closedBall z₀ ε₁, ∀ r < δ, (μ n).real (closedBall q r) < t := by
    intro n
    by_cases h : G n
    · obtain ⟨p, hp, δ, hδ, h1, h2⟩ := exists_least_radius (μ n) (hμ n) hK ht hε₁0.le hzK h
      exact ⟨p, hp, δ, hδ.1, fun _ => ⟨hδ.2, h1, h2⟩⟩
    · exact ⟨z₀, hzK, 1, one_pos, fun h' => absurd h' h⟩
  choose p hp δ hδ hpδ using hex
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (hδ n), fun a ha => ?_⟩
    have he : 0 < min (a / 2) ε₀ := lt_min (half_pos ha) hε₀
    filter_upwards [hevG, hball _ ⟨he, min_le_right _ _⟩] with n hn hn'
    by_contra hle
    have hlt : min (a / 2) ε₀ < δ n :=
      (min_le_left _ _).trans_lt (by linarith [not_lt.1 hle])
    have := (hpδ n hn).2.2 z₀ hzK _ hlt
    linarith [(abs_lt.1 hn').1]
  have hp0 : Tendsto p atTop (𝓝 z₀) := by
    refine Metric.tendsto_nhds.2 fun a ha => ?_
    have he : 0 < min (a / 2) ε₀ := lt_min (half_pos ha) hε₀
    filter_upwards [hevG, hball _ ⟨he, min_le_right _ _⟩, hball ε₀ ⟨hε₀, le_rfl⟩,
      hδ0.eventually_lt_const (half_pos ha)] with n hn hn' hn'' hsmall
    by_contra hfar
    have hdisj : Disjoint (closedBall (p n) (δ n)) (closedBall z₀ (min (a / 2) ε₀)) :=
      closedBall_disjoint_closedBall (by linarith [not_lt.1 hfar, min_le_left (a / 2) ε₀])
    have hsub : closedBall (p n) (δ n) ∪ closedBall z₀ (min (a / 2) ε₀) ⊆ closedBall z₀ ε₀ := by
      refine union_subset (closedBall_subset_closedBall' ?_)
        (closedBall_subset_closedBall (min_le_right _ _))
      linarith [(hpδ n hn).1, mem_closedBall.1 (hp n).2]
    have h1 := measureReal_mono (μ := μ n) hsub
    rw [measureReal_union hdisj measurableSet_closedBall, (hpδ n hn).2.1] at h1
    linarith [(abs_lt.1 hn').1, (abs_lt.1 hn'').2]
  exact ⟨p, δ, hm, htm, fun n => (hp n).1, hp0, hδ, hδ0,
    hevG.mono fun n hn => (hpδ n hn).2.1, ε₁, hε₁0, hevG.mono fun n hn => (hpδ n hn).2.2⟩

omit [BorelSpace X] [ProperSpace X] in
/-- Balls about the centres with radii tending to zero eventually carry at most nearly the limit
mass. -/
theorem IsConcentrationScale.eventually_real_closedBall_le {μ : ℕ → Measure X}
    [∀ n, IsFiniteMeasure (μ n)] {C : Set X} {z₀ : X} {m t : ℝ} {p : ℕ → X} {δ : ℕ → ℝ}
    (h : IsConcentrationScale μ C z₀ m t p δ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ n in atTop, (μ n).real (closedBall (p n) ε) ≤ m + η := by
  obtain ⟨ε₀, hε₀, hball⟩ := h.hasLimitMass η hη
  refine ⟨ε₀ / 2, half_pos hε₀, ?_⟩
  filter_upwards [hball ε₀ ⟨hε₀, le_rfl⟩,
    (tendsto_iff_dist_tendsto_zero.1 h.tendsto_center).eventually_le_const (half_pos hε₀)]
    with n hn hn'
  have hsub : closedBall (p n) (ε₀ / 2) ⊆ closedBall z₀ ε₀ :=
    closedBall_subset_closedBall' (by linarith)
  exact (measureReal_mono hsub).trans (by linarith [(abs_lt.1 hn).2])

omit [BorelSpace X] [ProperSpace X] in
/-- Balls about the centres of fixed small radius eventually carry at least nearly the limit
mass. -/
theorem IsConcentrationScale.eventually_le_real_closedBall {μ : ℕ → Measure X}
    [∀ n, IsFiniteMeasure (μ n)] {C : Set X} {z₀ : X} {m t : ℝ} {p : ℕ → X} {δ : ℕ → ℝ}
    (h : IsConcentrationScale μ C z₀ m t p δ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in atTop, m - η ≤ (μ n).real (closedBall (p n) ε) := by
  obtain ⟨ε₀, hε₀, hball⟩ := h.hasLimitMass η hη
  filter_upwards [hball (min ε₀ (ε / 2)) ⟨lt_min hε₀ (half_pos hε), min_le_left _ _⟩,
    (tendsto_iff_dist_tendsto_zero.1 h.tendsto_center).eventually_le_const (half_pos hε)]
    with n hn hn'
  refine le_trans (by linarith [(abs_lt.1 hn).1]) (measureReal_mono (closedBall_subset_closedBall' ?_))
  rw [dist_comm]
  linarith [min_le_right ε₀ (ε / 2)]

omit [ProperSpace X] in
/-- Outside the chosen balls, near the point, there is eventually at most nearly `m - t`. -/
theorem IsConcentrationScale.eventually_real_annulus_le {μ : ℕ → Measure X}
    [∀ n, IsFiniteMeasure (μ n)] {C : Set X} {z₀ : X} {m t : ℝ} {p : ℕ → X} {δ : ℕ → ℝ}
    (h : IsConcentrationScale μ C z₀ m t p δ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ n in atTop,
      (μ n).real (closedBall (p n) ε \ closedBall (p n) (δ n)) ≤ m - t + η := by
  obtain ⟨ε, hε, hle⟩ := h.eventually_real_closedBall_le hη
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hle, h.real_ball, h.tendsto_radius.eventually_le_const hε] with n hn hb hδ
  rw [measureReal_sdiff (closedBall_subset_closedBall hδ) measurableSet_closedBall, hb]
  linarith

omit [BorelSpace X] [ProperSpace X] in
/-- At centres admissible and tending to the point, balls smaller than the chosen ones eventually
carry less than `t`. -/
theorem IsConcentrationScale.eventually_real_closedBall_lt {μ : ℕ → Measure X} {C : Set X} {z₀ : X}
    {m t : ℝ} {p : ℕ → X} {δ : ℕ → ℝ} (h : IsConcentrationScale μ C z₀ m t p δ) {q : ℕ → X}
    (hq : ∀ n, q n ∈ C) (hq₀ : Tendsto q atTop (𝓝 z₀)) {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, r n < δ n) :
    ∀ᶠ n in atTop, (μ n).real (closedBall (q n) (r n)) < t := by
  obtain ⟨ε₁, hε₁, hmin⟩ := h.minimal
  filter_upwards [hmin, hr, (tendsto_iff_dist_tendsto_zero.1 hq₀).eventually_le_const hε₁]
    with n hn hn' hn''
  exact hn _ ⟨hq n, mem_closedBall.2 hn''⟩ _ hn'

end Symplectic.GromovCompactness
