import Canon.Lemmas.Riemannian.Coordinate.FlowBootstrap
import Canon.Published3.Riemannian.ChristoffelVariation

/-!
# The rate of the Christoffel symbols as a bilinear map

Under the Ricci flow the Christoffel symbols vary at a rate that is bilinear in the inverse of the
metric and in the covariant derivative of the Ricci tensor.  The proofs about the flow name this
bilinear map `Riemannian.Coord.rateMap`.  It gives the official variation of the Christoffel symbols
of a metric whose velocity is `-2` times a two-tensor; under the flow this tensor is the Ricci
tensor.

## Main result

* `Published3.Links.ChristoffelRate.rateMap_eq`
-/

namespace Published3.Links.ChristoffelRate

open Published3.Riemannian

variable {n m : ℕ}

/-- The covariant derivative of a multiple of a tensor field. -/
theorem covariantDerivative_const_mul
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (c : ℝ) (S : CovariantTensor n m) (I : Fin (m + 1) → Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    covariantDerivative g (fun J z => c * S J z) I y = c * covariantDerivative g S I y := by
  have h : fderiv ℝ (fun z => c * S (Fin.tail I) z) y = c • fderiv ℝ (S (Fin.tail I)) y :=
    congrFun (fderiv_const_smul_field c) y
  rw [covariantDerivative, covariantDerivative, h, mul_sub, Finset.mul_sum]
  simp only [Finset.mul_sum, smul_apply, smul_eq_mul, mul_left_comm c]

/-- **The bilinear map is the official variation of the Christoffel symbols.**  Its arguments are
the inverse of the metric and the covariant derivative of a two-tensor `h`, and the velocity of the
metric is `-2 h`. -/
theorem rateMap_eq
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : CovariantTensor n 2) (y : EuclideanSpace ℝ (Fin n)) :
    Riemannian.Coord.rateMap n (inverseMetric g y) (fun I => covariantDerivative g h I y) =
      christoffelVariation g (fun I z => -2 * h I z) y := by
  funext k i j
  change ∑ l, inverseMetric g y k l * -(covariantDerivative g h ![i, j, l] y +
    covariantDerivative g h ![j, i, l] y - covariantDerivative g h ![l, i, j] y) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [christoffelVariationLower, covariantDerivative_const_mul]
  congr 1
  change -(covariantDerivative g h ![i, j, l] y + covariantDerivative g h ![j, i, l] y -
    covariantDerivative g h ![l, i, j] y) = (-2 * covariantDerivative g h ![i, j, l] y +
      -2 * covariantDerivative g h ![j, i, l] y - -2 * covariantDerivative g h ![l, i, j] y) / 2
  ring

end Published3.Links.ChristoffelRate
