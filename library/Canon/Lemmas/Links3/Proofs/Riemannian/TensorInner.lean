/-
The inner product of covariant tensors, in components.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Published3.Riemannian.TensorInner

/-!
# The inner product of covariant tensors in components

The proofs in coordinates use `Riemannian.Coord.compInner` and `Riemannian.Coord.compSq` for the
inner product and the squared norm that a metric induces on covariant tensors.  They are the
official ones.

## Main results

* `Published3.Links.compInner_eq_tensorInner`, `Published3.Links.compSq_eq_tensorNormSq`.
-/

namespace Published3.Links

variable {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- **The inner product of covariant tensors.** -/
theorem compInner_eq_tensorInner (S T : Riemannian.CovariantTensor n m) :
    _root_.Riemannian.Coord.compInner g S T = Riemannian.tensorInner g S T := rfl

/-- **The squared norm of a covariant tensor.** -/
theorem compSq_eq_tensorNormSq (S : Riemannian.CovariantTensor n m) :
    _root_.Riemannian.Coord.compSq g S = Riemannian.tensorNormSq g S := rfl

end Published3.Links
