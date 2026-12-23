/-
Components of tensors in coordinates: pull-backs and the derivative of the curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Published3.Riemannian.ConnectionCurvature
import Canon.Published3.Riemannian.TensorPullback

/-!
# Components of tensors in coordinates

* `Published3.Links.TensorComponents.compPullsBack_iff`: the components of a pull-back.
* `Published3.Links.TensorComponents.covCurvature_eq`, `connectionCurvatureDeriv_apply`: the
  covariant derivative of the curvature tensor of a metric.
-/

open Riemannian Riemannian.Coord Filter
open scoped Topology

namespace Published3.Links.TensorComponents

variable {n k : ℕ}

/-- **Pull-backs.**  The components `S` are near `y` those of the pull-back of `S'` exactly when
they agree near `y` with the components of the official pull-back. -/
theorem compPullsBack_iff (τ : Space n → Space n) (S S' : Comp n k) (y : Space n) :
    CompPullsBack τ S S' y ↔
      ∀ᶠ z in 𝓝 y, ∀ a, S a z = Published3.Riemannian.tensorPullback τ S' a z := by
  simp only [CompPullsBack, Published3.Riemannian.tensorPullback, mul_comm]
  rfl

/-- **The derivative of the curvature tensor.**  The covariant derivative of the curvature tensor of
a metric is the official one of the connection with the Christoffel symbols of the metric. -/
theorem covCurvature_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) :
    covCurvature g = Published3.Riemannian.connectionCurvatureDeriv (christoffel g) :=
  rfl

/-- **Components of the derivative.**  The components of the covariant derivative of the curvature
tensor of a metric are those of the official derivative on the vectors of the standard basis. -/
theorem connectionCurvatureDeriv_apply {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} (hg : IsMetricOn g U) {y : Space n} (hy : y ∈ U) (a i j k l : Fin n) :
    Published3.Riemannian.connectionCurvatureDeriv (christoffel g) y (vec a) (vec i) (vec j)
      (vec k) l = covRiem g a i j k l y :=
  covCurvature_vec hg hy a i j k l

end Published3.Links.TensorComponents
