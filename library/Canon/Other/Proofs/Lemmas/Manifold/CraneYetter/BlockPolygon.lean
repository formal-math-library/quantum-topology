import Canon.Other.Proofs.Lemmas.Skein.BandModel.ChordPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Rounded polygons

A polygon run at one edge a unit of time is rounded within a quarter of a unit of time of each
corner. The curve obtained is smooth, straight on the middle halves of the edges and beyond the
first and the last, and linear in the vertices, so that interpolating the vertices interpolates the
curves.

## Main definitions

* `Canon.CraneYetter.cornerRamp`: the smoothing of `max 0`;
* `Canon.CraneYetter.roundedPolygon`: the curve.

## Main results

* `Canon.CraneYetter.roundedPolygon_edge`: straight in the middle of an edge;
* `Canon.CraneYetter.exists_roundedPolygon_corner`: near a corner the point is a combination of
  the corner and the middles of its two edges, and the velocity one of the two edges.
-/

open Set Real Finset
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

/-- The slope at a rounded corner: `0` before, `1` after. -/
def cornerSlope (x : ℝ) : ℝ := smoothTransition (2 * x + 1 / 2)

/-- The smoothing of `max 0`, which differs from it within `1/4` of zero. -/
def cornerRamp (x : ℝ) : ℝ := ∫ t in (-1 / 4 : ℝ)..x, cornerSlope t

variable {x y : ℝ}

theorem cornerSlope_mem (x : ℝ) : cornerSlope x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem cornerSlope_of_le (h : x ≤ -1 / 4) : cornerSlope x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem cornerSlope_of_ge (h : 1 / 4 ≤ x) : cornerSlope x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cornerSlope_add_neg (x : ℝ) : cornerSlope x + cornerSlope (-x) = 1 := by
  rw [cornerSlope, cornerSlope, show 2 * -x + 1 / 2 = 1 - (2 * x + 1 / 2) by ring,
    smoothTransition_one_sub]
  ring

theorem continuous_cornerSlope : Continuous cornerSlope :=
  smoothTransition.continuous.comp (by fun_prop)

theorem hasDerivAt_cornerRamp (x : ℝ) : HasDerivAt cornerRamp (cornerSlope x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_cornerSlope.intervalIntegrable _ _)
    (continuous_cornerSlope.stronglyMeasurableAtFilter _ _) continuous_cornerSlope.continuousAt

theorem contDiff_cornerRamp : ContDiff ℝ ∞ cornerRamp := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_cornerRamp t).differentiableAt, ?_⟩
  rw [show deriv cornerRamp = cornerSlope from funext fun t => (hasDerivAt_cornerRamp t).deriv]
  exact smoothTransition.contDiff.comp (by fun_prop)

theorem cornerRamp_of_le (h : x ≤ -1 / 4) : cornerRamp x = 0 := by
  rw [cornerRamp, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge h] at ht
    exact cornerSlope_of_le ht.2

theorem cornerRamp_sub_neg (x : ℝ) : cornerRamp x - cornerRamp (-x) = x := by
  have hd : ∀ t, HasDerivAt (fun t => cornerRamp t - cornerRamp (-t) - t) 0 t := fun t => by
    have h := ((hasDerivAt_cornerRamp t).sub ((hasDerivAt_cornerRamp (-t)).comp t
      (hasDerivAt_neg t))).sub (hasDerivAt_id t)
    refine h.congr_deriv ?_
    linear_combination cornerSlope_add_neg t
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
  simp only [neg_zero, sub_self] at h
  linarith

theorem cornerRamp_of_ge (h : 1 / 4 ≤ x) : cornerRamp x = x := by
  have := cornerRamp_sub_neg x
  rw [cornerRamp_of_le (show -x ≤ -1 / 4 by linarith)] at this
  linarith

theorem monotone_cornerRamp : Monotone cornerRamp :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_cornerRamp t).differentiableAt) fun t => by
    rw [(hasDerivAt_cornerRamp t).deriv]; exact (cornerSlope_mem t).1

theorem cornerRamp_nonneg (x : ℝ) : 0 ≤ cornerRamp x := by
  rcases le_total x (-1 / 4) with h | h
  · exact (cornerRamp_of_le h).ge
  · exact (cornerRamp_of_le le_rfl).ge.trans (monotone_cornerRamp h)

theorem le_cornerRamp (x : ℝ) : x ≤ cornerRamp x := by
  linarith [cornerRamp_sub_neg x, cornerRamp_nonneg (-x)]

theorem cornerRamp_le (h : -1 / 4 ≤ x) : cornerRamp x ≤ x + 1 / 4 := by
  have hm : Antitone fun t => cornerRamp t - t :=
    antitone_of_deriv_nonpos
      (fun t => ((hasDerivAt_cornerRamp t).sub (hasDerivAt_id t)).differentiableAt) fun t => by
        have hd : HasDerivAt (fun t => cornerRamp t - t) (cornerSlope t - 1) t :=
          (hasDerivAt_cornerRamp t).sub (hasDerivAt_id t)
        rw [hd.deriv]; linarith [(cornerSlope_mem t).2]
  have := hm h
  simp only [cornerRamp_of_le le_rfl] at this
  linarith

/-- Within half a unit of a corner the weights of the two middles add up to at most one. -/
theorem two_mul_cornerRamp_sub_le (h : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    2 * (cornerRamp x - x) + 2 * cornerRamp x ≤ 1 := by
  have key : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, 4 * cornerRamp t ≤ 1 + 2 * t := fun t ht => by
    rcases le_total t (-1 / 4) with ht' | ht'
    · rw [cornerRamp_of_le ht']; linarith [ht.1]
    · linarith [cornerRamp_le ht', ht.2]
  rcases le_total x 0 with hx | hx
  · linarith [key x ⟨h.1, hx⟩]
  · linarith [key (-x) ⟨by linarith [h.2], by linarith⟩, cornerRamp_sub_neg x]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : ℕ → V) (n : ℕ)

/-- The polygon with the vertices `P 0, …, P n`, run at one edge a unit of time and rounded at
its corners. -/
def roundedPolygon (x : ℝ) : V :=
  P 0 + x • (P 1 - P 0) +
    ∑ i ∈ range (n - 1), cornerRamp (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i))

theorem contDiff_roundedPolygon : ContDiff ℝ ∞ (roundedPolygon P n) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add (ContDiff.sum fun _ _ =>
    ((contDiff_cornerRamp.comp (contDiff_id.sub contDiff_const)).smul contDiff_const))

/-- The velocity. -/
theorem hasDerivAt_roundedPolygon (x : ℝ) :
    HasDerivAt (roundedPolygon P n) (P 1 - P 0 + ∑ i ∈ range (n - 1),
      cornerSlope (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i))) x := by
  refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun i _ => ?_)
  · simpa using ((hasDerivAt_id x).smul_const (P 1 - P 0)).const_add (P 0)
  · have h := (hasDerivAt_cornerRamp (x - (i + 1))).comp x
      ((hasDerivAt_id x).sub_const ((i : ℝ) + 1))
    rw [mul_one] at h
    exact h.smul_const (P (i + 2) - P (i + 1) - (P (i + 1) - P i))

/-- The sum with slope one telescopes. -/
private theorem sum_corners (k : ℕ) : ∑ i ∈ range k,
    (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) =
      P k + (x - k) • (P (k + 1) - P k) - (P 0 + x • (P 1 - P 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    module

/-- Up to half a unit past the corner `k + 1` only the ramps of the first `k + 1` corners count,
and those before the last have slope one. -/
theorem roundedPolygon_eq_ramps {k : ℕ} (hk : k < n - 1)
    (h : x - (k + 1) ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    roundedPolygon P n x = P (k + 1) + (x - (k + 1) - cornerRamp (x - (k + 1))) •
      (P (k + 1) - P k) + cornerRamp (x - (k + 1)) • (P (k + 2) - P (k + 1)) := by
  have h1 : ∑ i ∈ range k, cornerRamp (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) =
      P k + (x - k) • (P (k + 1) - P k) - (P 0 + x • (P 1 - P 0)) := by
    rw [← sum_corners P k]
    refine sum_congr rfl fun i hi => ?_
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
    rw [cornerRamp_of_ge (by linarith [h.1])]
  have h2 : ∑ i ∈ Finset.Ico (k + 1) (n - 1),
      cornerRamp (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) = 0 :=
    sum_eq_zero fun i hi => by
      have : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
      rw [cornerRamp_of_le (by linarith [h.2]), zero_smul]
  rw [roundedPolygon, ← sum_range_add_sum_Ico _ (show k + 1 ≤ n - 1 by omega), sum_range_succ,
    h1, h2]
  module

/-- On the middle half of an edge, and beyond the first and the last, the curve is straight. -/
theorem roundedPolygon_edge {k : ℕ} (hk : k < n) (hl : k = 0 ∨ (k : ℝ) + 1 / 4 ≤ x)
    (hr : k + 1 = n ∨ x ≤ k + 3 / 4) :
    roundedPolygon P n x = P k + (x - k) • (P (k + 1) - P k) := by
  have h1 : ∑ i ∈ range k, cornerRamp (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) =
      P k + (x - k) • (P (k + 1) - P k) - (P 0 + x • (P 1 - P 0)) := by
    rw [← sum_corners P k]
    refine sum_congr rfl fun i hi => ?_
    rcases hl with rfl | hl
    · simp at hi
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
      rw [cornerRamp_of_ge (by linarith)]
  have h2 : ∑ i ∈ Finset.Ico k (n - 1),
      cornerRamp (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) = 0 :=
    sum_eq_zero fun i hi => by
      obtain ⟨hi, hi'⟩ := Finset.mem_Ico.1 hi
      rcases hr with rfl | hr
      · omega
      · have : (k : ℝ) ≤ i := by exact_mod_cast hi
        rw [cornerRamp_of_le (by linarith), zero_smul]
  rw [roundedPolygon, ← sum_range_add_sum_Ico _ (show k ≤ n - 1 by omega), h1, h2]
  abel

/-- Near a corner the point is a combination of the corner and the middles of its two edges, and
the velocity one of the two edges. -/
theorem exists_roundedPolygon_corner {k : ℕ} (hk : k + 1 < n)
    (h : x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2)) :
    ∃ a b σ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ σ ∈ Icc (0 : ℝ) 1 ∧
      roundedPolygon P n x = (1 - a - b) • P (k + 1) + a • ((1 / 2 : ℝ) • (P k + P (k + 1))) +
        b • ((1 / 2 : ℝ) • (P (k + 1) + P (k + 2))) ∧
      deriv (roundedPolygon P n) x =
        (1 - σ) • (P (k + 1) - P k) + σ • (P (k + 2) - P (k + 1)) := by
  have hy : x - (k + 1) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨2 * (cornerRamp (x - (k + 1)) - (x - (k + 1))), 2 * cornerRamp (x - (k + 1)),
    cornerSlope (x - (k + 1)), by linarith [le_cornerRamp (x - (k + 1))],
    by linarith [cornerRamp_nonneg (x - (k + 1))], two_mul_cornerRamp_sub_le hy,
    cornerSlope_mem _, ?_, ?_⟩
  · rw [roundedPolygon_eq_ramps P n (by omega) hy]
    module
  · have h1 : ∑ i ∈ range k,
        cornerSlope (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) =
        P (k + 1) - P k - (P 1 - P 0) := by
      refine (sum_congr rfl fun i hi => ?_).trans (sum_range_sub (fun i => P (i + 1) - P i) k)
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
      rw [cornerSlope_of_ge (by linarith [hy.1]), one_smul]
    have h2 : ∑ i ∈ Finset.Ico (k + 1) (n - 1),
        cornerSlope (x - (i + 1)) • (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) = 0 :=
      sum_eq_zero fun i hi => by
        have : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
        rw [cornerSlope_of_le (by linarith [hy.2]), zero_smul]
    rw [(hasDerivAt_roundedPolygon P n x).deriv,
      ← sum_range_add_sum_Ico _ (show k + 1 ≤ n - 1 by omega), sum_range_succ, h1, h2]
    module

end Canon.CraneYetter
