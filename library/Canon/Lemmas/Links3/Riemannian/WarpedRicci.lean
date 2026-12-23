/-
Curvature tensor and Ricci tensor of the metrics dr² + f(r)² dμ² + h(r)² dλ², in closed form.
-/
import Canon.Lemmas.Riemannian.Warped
import Canon.Riemannian.Ricci

/-!
# Ricci tensor of warped metrics

The metric `dr² + f(r)² dμ² + h(r)² dλ²` on three-space is diagonal in its coordinates, and so is
its Ricci tensor. This file gives the coordinates of `R(u, v) w` and the Ricci tensor; the examples
for the notions of Riemannian geometry in coordinates are computed with them.
-/

namespace Published3.Riemannian.Warped

open _root_.Riemannian

variable {f h : ℝ → ℝ} {y : E3}

/-- The Christoffel symbols of the metric `dr² + f(r)² dμ² + h(r)² dλ²`. -/
theorem christoffel_eq (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v : E3) :
    christoffel (warpedMetric f h) y u v = warpedChristoffel f h y u v := by
  rw [christoffel, christoffelLower, inverse_warpedMetric_koszul hf hh hf0 hh0]
  norm_num

/-- The curvature tensor of the metric `dr² + f(r)² dμ² + h(r)² dλ²`: the number `g(R(u, v) w, t)`.
-/
theorem curvature_apply (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v w t : E3) :
    warpedMetric f h y (curvature (warpedMetric f h) y u v w) t =
      -(deriv (deriv f) (y 0) * f (y 0) * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))
        + deriv (deriv h) (y 0) * h (y 0) * ((u 0 * v 2 - u 2 * v 0) * (t 0 * w 2 - t 2 * w 0))
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0)
          * ((u 1 * v 2 - u 2 * v 1) * (t 1 * w 2 - t 2 * w 1))) :=
  warpedMetric_curvature_of_eventuallyEq (hf.differentiableAt (by simp))
    (hh.differentiableAt (by simp)) (differentiableAt_deriv_of_contDiffAt hf)
    (differentiableAt_deriv_of_contDiffAt hh) hf0 hh0
    ((eventually_differentiableAt_and_ne hf hh hf0 hh0).mono fun _ hz v w =>
      christoffel_eq hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 v w) u v w t

/-- The coordinates of the vector `R(u, v) w` for the metric `dr² + f(r)² dμ² + h(r)² dλ²`. -/
theorem curvature_coord (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v w : E3) (i : Fin 3) :
    curvature (warpedMetric f h) y u v w i =
      ![-(deriv (deriv f) (y 0) * f (y 0) * (u 0 * v 1 - u 1 * v 0) * w 1 +
          deriv (deriv h) (y 0) * h (y 0) * (u 0 * v 2 - u 2 * v 0) * w 2),
        deriv (deriv f) (y 0) / f (y 0) * (u 0 * v 1 - u 1 * v 0) * w 0 -
          deriv f (y 0) * deriv h (y 0) * h (y 0) / f (y 0) * (u 1 * v 2 - u 2 * v 1) * w 2,
        deriv (deriv h) (y 0) / h (y 0) * (u 0 * v 2 - u 2 * v 0) * w 0 +
          deriv f (y 0) * deriv h (y 0) * f (y 0) / h (y 0) * (u 1 * v 2 - u 2 * v 1) * w 1] i := by
  have key := fun t => curvature_apply hf hh hf0 hh0 u v w t
  simp only [warpedMetric_apply] at key
  fin_cases i
  · have := key (EuclideanSpace.single 0 1)
    simp at this
    simp [this]
    ring
  · have := key (EuclideanSpace.single 1 1)
    simp at this
    simp
    field_simp
    field_simp at this
    linear_combination this
  · have := key (EuclideanSpace.single 2 1)
    simp at this
    simp
    field_simp
    field_simp at this
    linear_combination this

/-- The Ricci tensor of the metric `dr² + f(r)² dμ² + h(r)² dλ²`. -/
theorem ricci_eq (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (v w : E3) :
    ricci (warpedMetric f h) y v w =
      -((deriv (deriv f) (y 0) / f (y 0) + deriv (deriv h) (y 0) / h (y 0)) * (v 0 * w 0) +
        (deriv (deriv f) (y 0) * f (y 0) + deriv f (y 0) * deriv h (y 0) * f (y 0) / h (y 0)) *
          (v 1 * w 1) +
        (deriv (deriv h) (y 0) * h (y 0) + deriv f (y 0) * deriv h (y 0) * h (y 0) / f (y 0)) *
          (v 2 * w 2)) := by
  simp only [ricci, curvature_coord hf hh hf0 hh0, Fin.sum_univ_three]
  simp
  ring

end Published3.Riemannian.Warped
