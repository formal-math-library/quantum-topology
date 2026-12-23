/-
Critical points near hills and their limits: the equations over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Push.ConstantRate
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies
import Canon.Lemmas.MonopoleFloer.Push.TermLimits

/-!
# Critical points near hills and their limits

The linearised equation over the cylinder at a critical point near a small hill is connected through
invertible equations with that at its limit, if there the direction normal to the boundary gets a
rate of the same sign.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.tendsto_hill`: the place of the critical points.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_tendsto_hillRate`: their rates.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_isInvertible_line`: their equations.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Manifold MeasureTheory MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

/-- Sequences in a compact set converge if their images under an injective function do. -/
private theorem exists_tendsto_of_injOn {k : ℝ → ℝ} (hk : Continuous k) {K : Set ℝ}
    (hK : IsCompact K) (hi : InjOn k K) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ K) {l : ℝ}
    (h : Tendsto (fun n => k (s n)) atTop (𝓝 l)) : ∃ t ∈ K, k t = l ∧ Tendsto s atTop (𝓝 t) := by
  obtain ⟨t, ht, rfl⟩ := (hK.image hk).isClosed.mem_of_tendsto h
    (hs.mono fun n hn => mem_image_of_mem k hn)
  exact ⟨t, ht, rfl, hK.tendsto_nhds_of_unique_mapClusterPt hs fun r hr h1 =>
    hi hr ht (eq_of_nhds_neBot ((h1.continuousAt_comp hk.continuousAt).clusterPt.mono h))⟩

/-- There is no zero between two numbers of the same sign. -/
private theorem add_ne_zero_of_mul_pos {a b z : ℝ} (h : 0 < a * b) (hz : z ∈ Icc (0 : ℝ) 1) :
    (1 - z) * a + z * b ≠ 0 := by
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hz.2) hz.1 (sub_add_cancel 1 z)).ne'
  · exact (convex_Iio (0 : ℝ) ha hb (sub_nonneg.2 hz.2) hz.1 (sub_add_cancel 1 z)).ne

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- The constant equations depend continuously on their terms. -/
theorem continuous_line_const : Continuous fun β : D.ZeroTerm => D.line (.const ℝ β) := by
  have h1 : LipschitzWith 1 fun β : D.ZeroTerm => BoundedContinuousFunction.const ℝ β :=
    .mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ => le_rfl
  have h2 := D.pairs.sliceTerm.continuous.comp h1.continuous
  unfold line MetricBundle.lineOperator MetricBundle.diracOperator
  fun_prop

/-- **Critical points near hills** lie where the height is minus the rate of their limit. -/
theorem Push.tendsto_hill (P : D.Push p σ k) {C K : ℝ} (hk : IsHillProfile k C K)
    {c₀ : BlownUp D.Slice} (h₀ : IsConfiguration D.frame c₀) {c : ℕ → BlownUp D.Slice}
    (h : TendsToPair D.frame c c₀) (hc : ∀ᶠ n in atTop,
      IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation (c n) ∧ (c n).radius ≠ 0) :
    Tendsto (fun n => k ((c n).radius ^ 2 / P.radius n ^ 2)) atTop
      (𝓝 (-rate D.isLocalFrameOn D.field D.perturbation c₀)) := by
  refine ((h.tendsto_rate D.contMDiff_field D.field_ne_zero D.isTame (hc.mono fun n hn => hn.1.1)
    h₀).neg).congr' ?_
  filter_upwards [hc] with n hn
  have h1 := (P.isCriticalPoint_iff n _).1 hn.1
  rw [P.isPush.eq_add] at h1
  have h2 := (blownGradient_add_radialTerm D.contMDiff_field D.field_ne_zero D.isTame
    (κ := fun x => k (x / P.radius n ^ 2)) (hk.contDiff.comp (contDiff_id.div_const _)) h1.1).1
  have h3 : _ * (c n).radius = 0 := congrArg (fun v : Tangent D.Slice => v.2.1) h1.2
  rw [h2, mul_eq_zero, or_iff_left hn.2] at h3
  linarith

variable (hk : D.IsHillFor 0 k) (P : D.Push p σ k)
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hk hD

/-- **The rates of critical points near hills** normal to the boundary: they are positive on the
inner slope and negative on the outer one. -/
theorem Push.exists_tendsto_hillRate {x : D.Point} (h0 : x.1.radius = 0) {c : ℕ → BlownUp D.Slice}
    (h : TendsToPair D.frame c x.1) (hc : ∀ᶠ n in atTop,
      IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation (c n)) {m : ℝ}
    (hm : 0 < m ∧ (∀ᶠ n in atTop, (c n).radius ^ 2 / P.radius n ^ 2 ∈ Ioo (1 / 4) (1 / 2)) ∨
      m < 0 ∧ ∀ᶠ n in atTop, (c n).radius ^ 2 / P.radius n ^ 2 ∈ Ioi (1 / 2)) :
    ∃ m₀, Tendsto (fun n => hillRate k ((c n).radius ^ 2 / P.radius n ^ 2)) atTop (𝓝 m₀) ∧
      0 < m * (rate D.isLocalFrameOn D.field D.perturbation x.1 + m₀) := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  set s : ℕ → ℝ := fun n => (c n).radius ^ 2 / P.radius n ^ 2
  suffices ∃ t, k t = -rate D.isLocalFrameOn D.field D.perturbation x.1 ∧ Tendsto s atTop (𝓝 t) ∧
      0 < m * (2 * t * deriv k t) by
    obtain ⟨t, h1, h2, h3⟩ := this
    refine ⟨_, ((continuous_hillRate hk'.contDiff).tendsto t).comp h2, ?_⟩
    rwa [hillRate, h1, add_neg_cancel_left]
  have h1 : Tendsto (fun n => k (s n)) atTop _ := P.tendsto_hill hk' x.2.1 h (by
    rcases hm with ⟨-, hs⟩ | ⟨-, hs⟩ <;> filter_upwards [hc, hs] with n hn h1 <;>
      refine ⟨hn, fun h2 => ?_⟩ <;> norm_num [h2] at h1)
  have h2 {t : ℝ} (h : k t = -rate D.isLocalFrameOn D.field D.perturbation x.1) : t ≠ 1 / 2 := by
    rintro rfl
    exact hk.rate_ne x.1 x.2 h0 (1 / 2) (by simp) (by rw [h, neg_neg])
  rcases hm with ⟨hm, hs⟩ | ⟨hm, hs⟩
  · obtain ⟨t, h3, h4, h5⟩ := exists_tendsto_of_injOn hk'.contDiff.continuous isCompact_Icc
      (hk'.strictMonoOn.injOn.mono Icc_subset_Iic_self)
      (hs.mono fun n hn => Ioo_subset_Icc_self hn) h1
    exact ⟨t, h4, h5, mul_pos hm (mul_pos (by linarith [h3.1])
      (hk'.deriv_pos t (h3.2.lt_of_ne (h2 h4))))⟩
  · have h3 : -rate D.isLocalFrameOn D.field D.perturbation x.1 ≠ 0 := neg_ne_zero.2
      ((hD.1 x.1 x.2).rate_ne_zero D.contMDiff_field D.field_ne_zero D.isTame h0)
    obtain ⟨t, h4, h5, h6⟩ := exists_tendsto_of_injOn hk'.contDiff.continuous isCompact_Icc
      hk'.strictAntiOn.injOn (by
        filter_upwards [hs, h1.eventually_ne h3] with n hn h4
        exact ⟨le_of_lt hn, le_of_not_ge fun h => h4 (hk'.eq_zero _ h)⟩) h1
    exact ⟨t, h5, h6, mul_pos_of_neg_of_neg hm (mul_neg_of_pos_of_neg (by linarith [h4.1])
      (hk'.deriv_neg t ⟨h4.1.lt_of_ne' (h2 h5), h4.2.lt_of_ne fun h => h3 (by
        rw [← h5, h, hk'.eq_zero _ le_rfl])⟩))⟩

/-- **Segments of invertible equations** from the critical points near hills to their limits. -/
theorem Push.eventually_isInvertible_line {x : D.Point} {c' : ℕ → BlownUp D.Slice}
    (h : TendsToPair D.frame c' x.1) (hc' : ∀ᶠ n in atTop,
      IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation (c' n))
    {β : ℕ → D.ZeroTerm} (hβ : ∀ᶠ n in atTop, (P.datum n).IsPointTerm (c' n) (β n)) {m : ℝ}
    (hm : 0 < x.1.radius ∧ m = 0 ∨
      x.1.radius = 0 ∧ 0 < rate D.isLocalFrameOn D.field D.perturbation x.1 + m ∧
        (∀ᶠ n in atTop, (c' n).radius ^ 2 / P.radius n ^ 2 ∈ Ioo (1 / 4) (1 / 2)) ∨
      x.1.radius = 0 ∧ rate D.isLocalFrameOn D.field D.perturbation x.1 + m < 0 ∧
        ∀ᶠ n in atTop, (c' n).radius ^ 2 / P.radius n ^ 2 ∈ Ioi (1 / 2)) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, (D.line (.const ℝ ((1 - z) •
      (D.pointTerm x.1 + m • D.normalTerm x.1) + z • β n))).IsInvertible := by
  have key : ∃ m₀, Tendsto (fun n => hillRate k ((c' n).radius ^ 2 / P.radius n ^ 2)) atTop
      (𝓝 m₀) ∧ ∀ z ∈ Icc (0 : ℝ) 1, (D.line (.const ℝ (D.pointTerm x.1 +
        ((1 - z) * m + z * m₀) • D.normalTerm x.1))).IsInvertible := by
    rw [← and_or_left] at hm
    rcases hm with ⟨h0, rfl⟩ | ⟨h0, hm⟩
    · refine ⟨0, tendsto_const_nhds.congr' ?_, fun z _ => ?_⟩
      · obtain ⟨C, K, -, -, hk⟩ := hk.exists_isHillProfile
        filter_upwards [P.isPush.tendsto.eventually_lt h.tendsto_radius h0] with n hn
        have h1 := (one_le_div (pow_pos (P.isPush.pos n) 2)).2
          (pow_le_pow_left₀ (P.isPush.pos n).le hn.le 2)
        rw [hillRate, hk.eq_zero _ h1, hk.deriv_eq_zero h1, mul_zero, add_zero]
      · rw [mul_zero, mul_zero, add_zero, zero_smul, add_zero]
        exact isInvertible_line_point hD (.inl x)
    · obtain ⟨m₀, h1, h2⟩ := P.exists_tendsto_hillRate hk hD h0 h hc' hm
      refine ⟨m₀, h1, fun z hz => isInvertible_line_add_normalTerm hD x h0 ?_⟩
      convert add_ne_zero_of_mul_pos h2 hz using 1
      ring
  obtain ⟨m₀, h1, h2⟩ := key
  have h3 := ((P.tendsto_pointTerm hk h x.2.1 (hc'.mono fun n hn => hn.1) (isPointTerm_pointTerm x)
    hβ).add (h1.smul_const (D.normalTerm x.1))).const_add (D.pointTerm x.1)
  rw [zero_add] at h3
  have h4 : IsOpen {L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume |
    L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have h5 : Continuous fun q : D.ZeroTerm × ℝ => (1 - q.2) •
    (D.pointTerm x.1 + m • D.normalTerm x.1) + q.2 • q.1 := by fun_prop
  refine (h3.congr fun n => by abel).eventually (p := fun β => ∀ z ∈ Icc (0 : ℝ) 1,
    (D.line (.const ℝ ((1 - z) • (D.pointTerm x.1 + m • D.normalTerm x.1) + z • β))).IsInvertible)
    (isCompact_Icc.eventually_forall_of_forall_eventually fun z hz =>
      (h4.preimage (continuous_line_const.comp h5)).mem_nhds ?_)
  change (D.line _).IsInvertible
  convert h2 z hz using 3
  module

end FurtherProofs.MonopoleKnot.SliceDatum
