/-
The scalar curvature of a warped metric and of a filled cusp.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Geometrisation.CuspFilling
import Canon.Lemmas.Riemannian.Warped

/-!
# The scalar curvature of warped metrics

* `Riemannian.Coord.scal_warpedMetric`: the scalar curvature of
  `dr² + f(r)² dμ² + h(r)² dλ²` is `-2 (f''/f + h''/h + f'h'/(fh))`.
* `Riemannian.Coord.neg_six_le_scal_warpedMetric`: where this sum is at most `3`, as for the
  functions of `Riemannian.exists_cusp_filling`, the scalar curvature is at least `-6`.
* `Riemannian.Coord.scal_warpedMetric_of_forall_mul_exp`: a cusp has scalar curvature `-6`.
-/

open Matrix
open scoped ContDiff Topology

noncomputable section

namespace Riemannian.Coord

variable {f h : ℝ → ℝ} {y : E3}

/-- The number `g(R(u, v) w, t)` of a warped metric. -/
theorem apply_curvature_warpedMetric (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v w t : E3) :
    warpedMetric f h y (curvature (warpedMetric f h) y u v w) t =
      -(deriv (deriv f) (y 0) * f (y 0) * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))
        + deriv (deriv h) (y 0) * h (y 0) * ((u 0 * v 2 - u 2 * v 0) * (t 0 * w 2 - t 2 * w 0))
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0)
          * ((u 1 * v 2 - u 2 * v 1) * (t 1 * w 2 - t 2 * w 1))) :=
  warpedMetric_curvature_of_eventuallyEq (hf.differentiableAt (by simp))
    (hh.differentiableAt (by simp)) (differentiableAt_deriv_of_contDiffAt hf)
    (differentiableAt_deriv_of_contDiffAt hh) hf0 hh0
    ((eventually_differentiableAt_and_ne hf hh hf0 hh0).mono fun z hz a b => by
      rw [christoffel, christoffelLower,
        inverse_warpedMetric_koszul hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
      norm_num) u v w t

/-- The inverse of a warped metric is diagonal. -/
theorem ginv_warpedMetric (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (i j : Fin 3) :
    ginv (warpedMetric f h) i j y =
      if i = j then ![1, (f (y 0) ^ 2)⁻¹, (h (y 0) ^ 2)⁻¹] i else 0 := by
  have hinv : (gram (warpedMetric f h) y)⁻¹ =
      Matrix.diagonal ![1, (f (y 0) ^ 2)⁻¹, (h (y 0) ^ 2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, gram, warpedMetric_apply, hf0, hh0]
  rw [ginv, hinv, Matrix.diagonal_apply]

/-- **The scalar curvature of a warped metric.** -/
theorem scal_warpedMetric (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) :
    scal (warpedMetric f h) y = -2 * (deriv (deriv f) (y 0) / f (y 0) +
      deriv (deriv h) (y 0) / h (y 0) +
      deriv f (y 0) * deriv h (y 0) / (f (y 0) * h (y 0))) := by
  have hR := fun a b c d : Fin 3 =>
    apply_curvature_warpedMetric hf hh hf0 hh0 (vec a) (vec b) (vec c) (vec d)
  have hdiag : ∀ (X : E3) (d : Fin 3), X d =
      ![1, (f (y 0) ^ 2)⁻¹, (h (y 0) ^ 2)⁻¹] d * warpedMetric f h y X (vec d) := fun X d => by
    fin_cases d <;> simp [warpedMetric_apply, hf0, hh0]
  have hriem : ∀ i j k l, riem (warpedMetric f h) i j k l y =
      ![1, (f (y 0) ^ 2)⁻¹, (h (y 0) ^ 2)⁻¹] l * warpedMetric f h y
        (curvature (warpedMetric f h) y (vec i) (vec j) (vec k)) (vec l) :=
    fun i j k l => hdiag _ l
  simp only [scal, ric, hriem, hR, ginv_warpedMetric hf0 hh0, Fin.sum_univ_three]
  simp
  field_simp
  ring

/-- A warped metric with `f''/f + h''/h + f'h'/(fh) ≤ 3` has scalar curvature at least `-6`. -/
theorem neg_six_le_scal_warpedMetric (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0)
    (h3 : deriv (deriv f) (y 0) / f (y 0) + deriv (deriv h) (y 0) / h (y 0) +
      deriv f (y 0) * deriv h (y 0) / (f (y 0) * h (y 0)) ≤ 3) :
    -6 ≤ scal (warpedMetric f h) y := by
  rw [scal_warpedMetric hf hh hf0 hh0]
  linarith

/-- A cusp `dr² + A² e^{2r} dμ² + B² e^{2r} dλ²` has scalar curvature `-6`. -/
theorem scal_warpedMetric_of_forall_mul_exp {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (y : E3) :
    scal (warpedMetric (fun r => A * Real.exp r) fun r => B * Real.exp r) y = -6 := by
  have hd : ∀ C : ℝ, deriv (fun r => C * Real.exp r) = fun r => C * Real.exp r := fun C => by
    funext r
    simp
  rw [scal_warpedMetric (contDiff_const.mul Real.contDiff_exp).contDiffAt
    (contDiff_const.mul Real.contDiff_exp).contDiffAt (mul_ne_zero hA (Real.exp_ne_zero _))
    (mul_ne_zero hB (Real.exp_ne_zero _))]
  simp only [hd]
  field_simp
  ring

end Riemannian.Coord

end
