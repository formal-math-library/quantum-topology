import Canon.Other.Proofs.Lemmas.Braid.Braiding.Periodize
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A coordinate and a cut-off round a point of a circle of length one

Two periodic functions: one equals the parameter near zero, the other is one on a small window
round zero and vanishes outside the window of twice its width.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The profile of the cut-off. -/
def windowProfile : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The profile that limits the coordinate to one turn. -/
def coordProfile : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

/-- A periodic function equal to the parameter near zero. -/
def windowCoord : ℝ → ℝ := Braiding.periodize (-(1 / 2)) fun r => coordProfile r * r

/-- A periodic cut-off: one near zero, zero at distance `ε` or more from all integers. -/
def windowBump (ε : ℝ) : ℝ → ℝ := Braiding.periodize (-(1 / 2)) fun r => windowProfile (r / ε)

lemma periodic_windowCoord : Function.Periodic windowCoord 1 := Braiding.periodic_periodize _ _

lemma periodic_windowBump (ε : ℝ) : Function.Periodic (windowBump ε) 1 :=
  Braiding.periodic_periodize _ _

lemma coordProfile_eq_zero {r : ℝ} (h : 3 / 8 ≤ |r|) : coordProfile r * r = 0 := by
  rw [coordProfile.zero_of_le_dist (by simpa [coordProfile] using h), zero_mul]

lemma contDiff_windowCoord : ContDiff ℝ ∞ windowCoord :=
  Braiding.contDiff_periodize (d := 1 / 8) (by norm_num)
    (fun _ hx => coordProfile_eq_zero (le_trans (by linarith) (neg_le_abs _)))
    (fun _ hx => coordProfile_eq_zero (le_trans (by linarith) (le_abs_self _)))
    (coordProfile.contDiff.mul contDiff_id)

lemma windowCoord_eq {r : ℝ} (h : |r| ≤ 1 / 4) : windowCoord r = r := by
  rw [windowCoord, Braiding.periodize_eq (m := 0)
    (by rw [abs_le] at h; constructor <;> push_cast <;> linarith),
    coordProfile.one_of_mem_closedBall (by simpa [coordProfile] using h)]
  simp

variable {ε : ℝ}

lemma windowProfile_eq_zero (hε : 0 < ε) {r : ℝ} (h : ε ≤ |r|) : windowProfile (r / ε) = 0 :=
  windowProfile.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hε]
    exact (one_le_div hε).2 h)

lemma contDiff_windowBump (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : ContDiff ℝ ∞ (windowBump ε) :=
  Braiding.contDiff_periodize (d := 1 / 4) (by norm_num)
    (fun _ hx => windowProfile_eq_zero hε (le_trans (by linarith) (neg_le_abs _)))
    (fun _ hx => windowProfile_eq_zero hε (le_trans (by linarith) (le_abs_self _)))
    (windowProfile.contDiff.comp (contDiff_id.div_const ε))

lemma windowBump_nonneg (t : ℝ) : 0 ≤ windowBump ε t := windowProfile.nonneg

lemma windowBump_le_one (t : ℝ) : windowBump ε t ≤ 1 := windowProfile.le_one

lemma windowBump_eq {r : ℝ} (h : |r| ≤ 1 / 4) : windowBump ε r = windowProfile (r / ε) := by
  rw [windowBump, Braiding.periodize_eq (m := 0)
    (by rw [abs_le] at h; constructor <;> push_cast <;> linarith)]
  simp

lemma windowBump_eq_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {r : ℝ} (h : |r| ≤ ε / 2) :
    windowBump ε r = 1 := by
  rw [windowBump_eq (h.trans (by linarith))]
  refine windowProfile.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  show |r| ≤ 1 / 2 * ε
  linarith

/-- Where the cut-off is not zero, the parameter is within `ε` of an integer. -/
lemma exists_of_windowBump_ne_zero (hε : 0 < ε) {t : ℝ} (h : windowBump ε t ≠ 0) :
    ∃ (r : ℝ) (m : ℤ), |r| < ε ∧ t = r + m := by
  obtain ⟨m, hm⟩ := Braiding.exists_mem_period (-(1 / 2)) t
  rw [windowBump, Braiding.periodize_eq hm] at h
  exact ⟨t - m, m, lt_of_not_ge fun hle => h (windowProfile_eq_zero hε hle), by ring⟩

/-- The slope of the cut-off is at most a constant over its width. -/
lemma exists_deriv_windowBump_le : ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ r : ℝ, |r| < 1 / 4 →
    |deriv (windowBump ε) r| ≤ C / ε := by
  obtain ⟨C, hC⟩ := (windowProfile.hasCompactSupport.deriv).exists_bound_of_continuous
    (windowProfile.contDiff.continuous_deriv (n := ∞) (by simp))
  refine ⟨max C 1, by positivity, fun ε hε _ r hr => ?_⟩
  have hd : HasDerivAt (fun x => windowProfile (x / ε)) (deriv windowProfile (r / ε) * (1 / ε)) r :=
    ((windowProfile.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt).comp r
      ((hasDerivAt_id' r).div_const ε)
  have he : windowBump ε =ᶠ[𝓝 r] fun x => windowProfile (x / ε) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hr)] with x hx
    exact windowBump_eq hx.le
  rw [he.deriv_eq, hd.deriv, abs_mul, abs_of_pos (one_div_pos.2 hε), mul_one_div]
  exact div_le_div_of_nonneg_right ((hC _).trans (le_max_left _ _)) hε.le

end Canon
