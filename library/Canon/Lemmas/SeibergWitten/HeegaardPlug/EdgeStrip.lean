/-
The curve from the edge of a disc to a handle, behind the pages.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# The curve from an edge to a handle, in closed form

In the pages the curve runs along the holomorphic disc. Behind the front, where the quarter turn
depends on the time only, it has a simple form: it is brought to the line `0` by a factor which
changes in the neck only.

## Main definitions

* `SeibergWitten.HeegaardPlug.neckCut`: this factor.

## Main results

* `SeibergWitten.HeegaardPlug.edgeCurve_eq_of_le`: the curve in the pages.
* `SeibergWitten.HeegaardPlug.edgeCurve_eq_of_ge`: the curve behind the front.
-/

open Complex MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ μ d D s t : ℝ} {f : ℝ × ℝ → ℂ}

/-- The factor that brings the curve to the line `0` in the neck. -/
def neckCut (μ d D t : ℝ) : ℝ := Real.smoothTransition (((D - t) / μ - 1) / (d - 2))

/-- The factor is smooth. -/
theorem contDiff_neckCut : ContDiff ℝ ∞ (neckCut μ d D) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_const.sub contDiff_id).div_const μ).sub contDiff_const).div_const (d - 2))

/-- At the end of the neck the factor is zero. -/
theorem neckCut_eq_zero (hd : 2 < d) (hμ : 0 < μ) (ht : D - μ ≤ t) : neckCut μ d D t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
  rw [sub_nonpos, div_le_one hμ]
  linarith

/-- The factor is at most one. -/
theorem abs_neckCut_le (t : ℝ) : |neckCut μ d D t| ≤ 1 := by
  rw [neckCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The factor changes in the neck only. -/
theorem abs_deriv_neckCut_le (hd : 2 < d) (hμ : 0 < μ) (t : ℝ) :
    |deriv (neckCut μ d D) t| ≤ if t ≤ D - μ * d then 0 else 2 / (d - 2) / μ := by
  have h1 : HasDerivAt (fun t => ((D - t) / μ - 1) / (d - 2)) (-1 / μ / (d - 2)) t := by
    simpa using ((((hasDerivAt_id t).const_sub D).div_const μ).sub_const 1).div_const (d - 2)
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (((D - t) / μ - 1) / (d - 2))).hasDerivAt.comp t h1
  have h3 : deriv (neckCut μ d D) t =
      deriv Real.smoothTransition (((D - t) / μ - 1) / (d - 2)) * (-1 / μ / (d - 2)) := h2.deriv
  have hd' : 0 < d - 2 := by linarith
  rw [h3]
  split_ifs with ht
  · rw [Real.deriv_smoothTransition_of_one_le, zero_mul, abs_zero]
    rw [one_le_div hd', le_sub_iff_add_le, le_div_iff₀ hμ]
    nlinarith
  · rw [abs_mul, abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
    have h4 : |(-1 / μ / (d - 2))| = 1 / (d - 2) / μ := by
      rw [neg_div, neg_div, abs_neg, abs_of_pos (by positivity)]
      field_simp
    rw [h4]
    refine (mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _)
      (by positivity)).trans_eq ?_
    field_simp

/-- The curve in the page. -/
theorem edgeCurve_eq_of_le {ν : ℂ × ℝ → ℂ} (hμ : 0 < μ) (ht : t ≤ μ / 16) :
    edgeCurve σ μ d D ν f (s, t) = f (s, μ - t) := by
  have h1 : Real.smoothTransition (2 - 16 * t / μ) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_comm, div_le_iff₀ hμ]
    linarith
  rw [edgeCurve]
  simp only [h1, ofReal_one, one_mul, add_sub_cancel]

/-- The curve behind the front. -/
theorem edgeCurve_eq_of_ge {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ} (hμ : 0 < μ) (ht : μ ≤ t) (htD : t ≤ D) :
    edgeCurve σ μ d D (stripTurn μ ν h) f (s, t) = neckCut μ d D t * (f (s, 0)).re +
      ((∫ u in t..D, neckCut μ d D u * h u : ℝ) : ℂ) *
        (σ * I * (deriv (fun s => (f (s, 0)).re) s : ℝ)) := by
  have h1 : ∫ u in t..D, (neckCut μ d D u : ℂ) * stripTurn μ ν h ((f (s, 0)).re, u) =
      ((∫ u in t..D, neckCut μ d D u * h u : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le htD] at hu
    simp only [stripTurn, if_neg (show ¬u < μ by linarith [hu.1])]
    push_cast
    ring
  have h2 : Real.smoothTransition (2 - 16 * t / μ) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ hμ]
    linarith
  have h3 {b : ℂ}
      (hb : ∫ u in t..D, (neckCut μ d D u : ℂ) * stripTurn μ ν h ((f (s, 0)).re, u) = b) :
      edgeCurve σ μ d D (stripTurn μ ν h) f (s, t) = neckCut μ d D t * (f (s, 0)).re +
        σ * (deriv (fun s => (f (s, 0)).re) s : ℝ) * b + Real.smoothTransition (2 - 16 * t / μ) *
          (f (s, μ - t) - (neckCut μ d D t * (f (s, 0)).re +
            σ * (deriv (fun s => (f (s, 0)).re) s : ℝ) * b)) := by
    subst hb
    rfl
  rw [h3 h1, h2]
  push_cast
  ring

end SeibergWitten.HeegaardPlug
