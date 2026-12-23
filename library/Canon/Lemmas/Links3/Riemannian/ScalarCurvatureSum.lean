/-
The scalar curvature as the full contraction of the Ricci tensor.
-/
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Lemmas.Links3.Riemannian.WarpedExample
import Canon.Lemmas.Riemannian.ConstantCurvature
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# The scalar curvature as a contraction

* `Published3.Riemannian.scalarCurvature_eq_sum_inverseMetric`: `R = ∑ g^il R_il`.
* `Published3.Riemannian.scalarCurvature_exampleMetric`: the metric `dr² + r² dμ² + r⁴ dλ²` has the
  scalar curvature `-8` at the points with `r = 1`.
-/

namespace Published3.Riemannian

open _root_.Riemannian (ricci)

/-- The scalar curvature is the contraction of the Ricci tensor with the inverse metric. -/
theorem scalarCurvature_eq_sum_inverseMetric {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    scalarCurvature g y = ∑ i, ∑ l, inverseMetric g y i l *
      ricci g y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
  have hi : (g y).IsInvertible := _root_.Riemannian.isInvertible_of_pos _ hp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_eq_sum_inverseMetric hs hp (v := ricciEndomorphism g y (EuclideanSpace.single i 1))
    (φ := ∑ j : Fin n, ricci g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (fun w => by rw [ricciEndomorphism, hi.self_apply_inverse])]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp

/-- The scalar curvature of the metric `dr² + r² dμ² + r⁴ dλ²` is `-8` at `r = 1`. -/
theorem scalarCurvature_exampleMetric {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 1) :
    scalarCurvature exampleMetric y = -8 := by
  rw [scalarCurvature_eq_sum_inverseMetric]
  · simp [inverseMetric_exampleMetric hy, ricci_exampleMetric hy, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · intro u v
    simp only [exampleMetric_apply]
    ring
  · intro u hu
    have h : exampleMetric y u u = ‖u‖ ^ 2 := by
      rw [exampleMetric_apply, hy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq]
    rw [h]
    positivity

end Published3.Riemannian
