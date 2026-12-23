/-
Warped metrics on three-space are smooth, symmetric and positive definite.
-/
import Canon.Lemmas.Riemannian.TubeWarp
import Canon.Lemmas.Riemannian.Warped

/-!
# Warped metrics as metrics

The warped metric `Riemannian.warpedMetric f h`, the form `dr² + f(r)² dμ² + h(r)² dλ²` on
three-space, has the properties of a Riemannian metric where the warping functions do not
vanish:

* `Riemannian.contDiff_warpedMetric`: it is smooth when `f` and `h` are;
* `Riemannian.warpedMetric_comm`: it is symmetric;
* `Riemannian.warpedMetric_self_pos`: it is positive definite at the points where `f` and `h`
  do not vanish;
* `Riemannian.contDiff_warpedMetric_tube`, `Riemannian.warpedMetric_tube_self_pos`: the case of
  the metric `dr² + c² tubeF ρ (r)² dμ² + c² tubeH ρ (r)² dλ²` of a tube, for `c ≠ 0`, on the
  points with `r > 0`.
-/

open scoped ContDiff

noncomputable section

namespace Riemannian

/-- The warped metric with smooth warping functions is smooth. -/
theorem contDiff_warpedMetric {f h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (warpedMetric f h) := by
  have hf' : ContDiff ℝ ∞ fun z : E3 => f (z 0) ^ 2 := (hf.comp (coord 0).contDiff).pow 2
  have hh' : ContDiff ℝ ∞ fun z : E3 => h (z 0) ^ 2 := (hh.comp (coord 0).contDiff).pow 2
  exact (contDiff_const.add (contDiff_smul_const hf' (coordForm 1 1))).add
    (contDiff_smul_const hh' (coordForm 2 2))

/-- Warped metrics are symmetric. -/
theorem warpedMetric_comm (f h : ℝ → ℝ) (y u v : E3) :
    warpedMetric f h y u v = warpedMetric f h y v u := by
  rw [warpedMetric_apply, warpedMetric_apply]
  ring

/-- A warped metric is positive definite at the points where its warping functions do not
vanish. -/
theorem warpedMetric_self_pos {f h : ℝ → ℝ} {y : E3} (hf : f (y 0) ≠ 0) (hh : h (y 0) ≠ 0)
    {v : E3} (hv : v ≠ 0) : 0 < warpedMetric f h y v v := by
  rw [warpedMetric_apply]
  have h3 : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv ?_
    ext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  have hf2 : 0 < f (y 0) ^ 2 := by positivity
  have hh2 : 0 < h (y 0) ^ 2 := by positivity
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_nonneg hf2.le (mul_self_nonneg (v 1))
  have h2 := mul_nonneg hh2.le (mul_self_nonneg (v 2))
  rcases h3 with h3 | h3 | h3
  · have := mul_self_pos.mpr h3
    linarith
  · have := mul_pos hf2 (mul_self_pos.mpr h3)
    linarith
  · have := mul_pos hh2 (mul_self_pos.mpr h3)
    linarith

/-- The metric `dr² + c² tubeF ρ (r)² dμ² + c² tubeH ρ (r)² dλ²` of a tube is smooth. -/
theorem contDiff_warpedMetric_tube (c ρ : ℝ) :
    ContDiff ℝ ∞ (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r) :=
  contDiff_warpedMetric (contDiff_const.mul (contDiff_tubeF ρ))
    (contDiff_const.mul (contDiff_tubeH ρ))

/-- The metric of a tube is positive definite at the points at positive distance from the
core. -/
theorem warpedMetric_tube_self_pos {c : ℝ} (hc : c ≠ 0) (ρ : ℝ) {y : E3} (hy : 0 < y 0) {v : E3}
    (hv : v ≠ 0) :
    0 < warpedMetric (fun r => c * tubeF ρ r) (fun r => c * tubeH ρ r) y v v := by
  have hF : (fun r => c * tubeF ρ r) (y 0) ≠ 0 := mul_ne_zero hc (tubeF_pos hy).ne'
  have hH : (fun r => c * tubeH ρ r) (y 0) ≠ 0 := mul_ne_zero hc (tubeH_pos ρ (y 0)).ne'
  exact warpedMetric_self_pos (f := fun r => c * tubeF ρ r) (h := fun r => c * tubeH ρ r) hF hH hv

end Riemannian
