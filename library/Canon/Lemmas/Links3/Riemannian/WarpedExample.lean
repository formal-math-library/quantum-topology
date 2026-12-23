/-
An example for Riemannian geometry in coordinates: the metric dr² + r² dμ² + r⁴ dλ².
-/
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Lemmas.Links3.Riemannian.WarpedRicci

/-!
# The metric `dr² + r² dμ² + r⁴ dλ²`

Its Ricci tensor is not a multiple of the metric and its sectional curvatures are not constant, so
it tells apart notions that agree on Einstein metrics.

* `Published3.Riemannian.exampleMetric`: the metric.
* `Published3.Riemannian.inverseMetric_exampleMetric`, `curvature_exampleMetric` and
  `ricci_exampleMetric`: its inverse, curvature tensor and Ricci tensor at the points with `r = 1`.
-/

namespace Published3.Riemannian

open _root_.Riemannian

/-- The metric `dr² + r² dμ² + r⁴ dλ²` on three-space, in the coordinates `(r, μ, λ)`. -/
noncomputable def exampleMetric : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  warpedMetric (fun r => r) fun r => r ^ 2

/-- The metric in coordinates: `u₀ v₀ + r² u₁ v₁ + r⁴ u₂ v₂`. -/
theorem exampleMetric_apply (y u v : E3) :
    exampleMetric y u v = u 0 * v 0 + y 0 ^ 2 * (u 1 * v 1) + y 0 ^ 4 * (u 2 * v 2) := by
  rw [exampleMetric, warpedMetric_apply]
  ring

/-- The first and second derivatives of the functions `r` and `r²`. -/
theorem deriv_id_and_sq (s : ℝ) : deriv (deriv fun r : ℝ => r) s = 0 ∧ deriv (fun r : ℝ => r) s = 1 ∧
    deriv (deriv fun r : ℝ => r ^ 2) s = 2 ∧ deriv (fun r : ℝ => r ^ 2) s = 2 * s := by
  have h1 : deriv (fun r : ℝ => r) = fun _ => 1 := by
    funext r
    simp
  have h2 : deriv (fun r : ℝ => r ^ 2) = fun r => 2 * r := by
    funext r
    simp
  simp [h1, h2]

variable {y : E3}

/-- At `r = 1` the matrix of the metric and its inverse are the identity. -/
theorem inverseMetric_exampleMetric (hy : y 0 = 1) : inverseMetric exampleMetric y = 1 := by
  rw [exampleMetric, inverseMetric_warpedMetric (f := fun r => r) (h := fun r => r ^ 2)
    (by simp [hy]) (by simp [hy])]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hy]

/-- The curvature tensor at `r = 1`. -/
theorem curvature_exampleMetric (hy : y 0 = 1) (u v w : E3) (i : Fin 3) :
    curvature exampleMetric y u v w i =
      ![-(2 * (u 0 * v 2 - u 2 * v 0) * w 2), -(2 * (u 1 * v 2 - u 2 * v 1) * w 2),
        2 * (u 0 * v 2 - u 2 * v 0) * w 0 + 2 * (u 1 * v 2 - u 2 * v 1) * w 1] i := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv_id_and_sq 1
  rw [exampleMetric, Warped.curvature_coord (f := fun r => r) (h := fun r => r ^ 2) contDiffAt_id
    (contDiffAt_id.pow 2) (by simp [hy]) (by simp [hy]), hy, h1, h2, h3, h4]
  fin_cases i <;> simp

/-- The Ricci tensor at `r = 1` is `-2 dr² - 2 dμ² - 4 dλ²`. -/
theorem ricci_exampleMetric (hy : y 0 = 1) (v w : E3) :
    ricci exampleMetric y v w = -(2 * (v 0 * w 0) + 2 * (v 1 * w 1) + 4 * (v 2 * w 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv_id_and_sq 1
  rw [exampleMetric, Warped.ricci_eq (f := fun r => r) (h := fun r => r ^ 2) contDiffAt_id
    (contDiffAt_id.pow 2) (by simp [hy]) (by simp [hy]), hy, h1, h2, h3, h4]
  norm_num

end Published3.Riemannian
