/-
Calculation with the inverse of a metric written in coordinates.
-/
import Canon.Lemmas.Riemannian.Warped
import Canon.Published3.Riemannian.InverseMetric

/-!
# Calculation with the inverse metric

For a symmetric and positive definite metric `g` in coordinates:

* `Published3.Riemannian.sum_inverseMetric_mul`, `Published3.Riemannian.sum_mul_inverseMetric`: the
  matrices `g^ij` and `g_jk` are inverse to each other.
* `Published3.Riemannian.inverseMetric_comm`: `g^ij = g^ji`.
* `Published3.Riemannian.coord_eq_sum_inverseMetric`: raising an index.
* `Published3.Riemannian.inverseMetric_innerSL`, `Published3.Riemannian.inverseMetric_warpedMetric`:
  the inverses of the Euclidean metric and of `dr² + f(r)² dμ² + h(r)² dλ²`.
-/

namespace Published3.Riemannian

open _root_.Riemannian

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- A bilinear form on `ℝⁿ` in terms of the coordinates of its first argument. -/
theorem bilinear_apply_eq_sum
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    B x z = ∑ m, x m * B (EuclideanSpace.single m 1) z := by
  have h : ∑ m, x m • EuclideanSpace.single m (1 : ℝ) = x := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  conv_lhs => rw [← h]
  simp [map_sum]

/-- The determinant of the components of a positive definite metric does not vanish. -/
theorem det_metric_ne_zero (hg : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    (Matrix.of fun i j => g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hw : g y (WithLp.toLp 2 v) = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [hg, bilinear_apply_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hg, bilinear_apply_eq_sum]
    have := congrFun h j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, mul_zero]
  refine (hp (WithLp.toLp 2 v) fun h => hv ?_).ne' (by rw [hw]; rfl)
  simpa using congrArg WithLp.ofLp h

/-- `∑ⱼ g^ij g_jk` is `1` for `i = k` and `0` otherwise. -/
theorem sum_inverseMetric_mul (hg : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (i k : Fin n) :
    ∑ j, inverseMetric g y i j * g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
      if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.2 (det_metric_ne_zero hg hp))) i) k
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- `∑ⱼ g_ij g^jk` is `1` for `i = k` and `0` otherwise. -/
theorem sum_mul_inverseMetric (hg : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (i k : Fin n) :
    ∑ j, g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * inverseMetric g y j k =
      if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.2 (det_metric_ne_zero hg hp))) i) k
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- The inverse of a symmetric metric is symmetric. -/
theorem inverseMetric_comm (hg : ∀ u v, g y u v = g y v u) (i j : Fin n) :
    inverseMetric g y i j = inverseMetric g y j i := by
  have h : (Matrix.of fun i j => g y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).transpose = Matrix.of fun i j => g y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
    ext a b
    exact hg _ _
  rw [inverseMetric, ← Matrix.transpose_apply (Matrix.of _)⁻¹, Matrix.transpose_nonsing_inv, h]

/-- The inverse metric raises indices: the vector `v` with `g(v, w) = φ(w)` for all `w` has the
coordinates `vⁱ = ∑ⱼ g^ij φ_j`. -/
theorem coord_eq_sum_inverseMetric (hg : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) {φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ w, g y v w = φ w) (i : Fin n) :
    v i = ∑ j, inverseMetric g y i j * φ (EuclideanSpace.single j 1) := by
  have h : ∀ j, φ (EuclideanSpace.single j 1) =
      ∑ k, g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) * v k := fun j => by
    rw [← hv, bilinear_apply_eq_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hg, mul_comm]
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_inverseMetric_mul hg hp]
  simp

/-- The inverse of the Euclidean metric is the identity matrix. -/
theorem inverseMetric_innerSL (y : EuclideanSpace ℝ (Fin n)) :
    inverseMetric (fun _ => innerSL ℝ) y = 1 := by
  have h : (Matrix.of fun i j => innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply, EuclideanSpace.inner_single_left]
  rw [inverseMetric, h, inv_one]

/-- The inverse of the metric `dr² + f(r)² dμ² + h(r)² dλ²` is `diag(1, 1/f², 1/h²)`. -/
theorem inverseMetric_warpedMetric {f h : ℝ → ℝ} {y : E3} (hf : f (y 0) ≠ 0) (hh : h (y 0) ≠ 0) :
    inverseMetric (warpedMetric f h) y =
      Matrix.diagonal ![1, 1 / f (y 0) ^ 2, 1 / h (y 0) ^ 2] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, warpedMetric_apply, hf, hh]

end Published3.Riemannian
