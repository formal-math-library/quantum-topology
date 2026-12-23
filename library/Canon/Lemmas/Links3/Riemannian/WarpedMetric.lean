/-
Warped metrics are Riemannian metrics.
-/
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Canon.Lemmas.Riemannian.CurvatureTensor

/-!
# Warped metrics

* `Published3.Riemannian.Warped.isMetricOn`: for smooth functions `f` and `h` the coefficients
  `1`, `f(r)²`, `h(r)²` are those of a smooth Riemannian metric where `f` and `h` do not vanish.
-/

open scoped ContDiff

namespace Published3.Riemannian.Warped

open _root_.Riemannian

set_option maxSynthPendingDepth 3 in
/-- The metric `dr² + f(r)² dμ² + h(r)² dλ²` where `f` and `h` do not vanish. -/
theorem isMetricOn {f h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    IsMetricOn (warpedMetric f h) {y | f (y 0) ≠ 0 ∧ h (y 0) ≠ 0} where
  isOpen := (isOpen_ne_fun (hf.continuous.comp (coord 0).continuous) continuous_const).inter
    (isOpen_ne_fun (hh.continuous.comp (coord 0).continuous) continuous_const)
  contDiffOn := by
    have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => f (z 0) ^ 2 :=
      (hf.comp (coord 0).contDiff).pow 2
    have h2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => h (z 0) ^ 2 :=
      (hh.comp (coord 0).contDiff).pow 2
    exact ((contDiff_const.add (h1.smul contDiff_const)).add (h2.smul contDiff_const)).contDiffOn
  symm z u v := by
    simp only [warpedMetric_apply]
    ring
  pos z hz u hu := by
    have h1 : 0 < f (z 0) ^ 2 := by have := hz.1; positivity
    have h2 : 0 < h (z 0) ^ 2 := by have := hz.2; positivity
    rw [warpedMetric_apply]
    by_contra hneg
    have h0 := mul_self_nonneg (u 0)
    have h3 := mul_nonneg h1.le (mul_self_nonneg (u 1))
    have h4 := mul_nonneg h2.le (mul_self_nonneg (u 2))
    have e0 : u 0 = 0 := mul_self_eq_zero.1 (by linarith)
    have e1 : u 1 = 0 := mul_self_eq_zero.1 ((mul_eq_zero_iff_left h1.ne').1 (by linarith))
    have e2 : u 2 = 0 := mul_self_eq_zero.1 ((mul_eq_zero_iff_left h2.ne').1 (by linarith))
    refine hu ?_
    ext i
    fin_cases i
    exacts [e0, e1, e2]

end Published3.Riemannian.Warped
