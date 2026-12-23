/-
The inner products of differentials and of two-tensors.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Published3.Riemannian.TensorInner

/-!
# The inner products of differentials and of two-tensors

The computations in coordinates write the inner product `⟨df, dh⟩` of the differentials of two
functions as `Riemannian.Coord.gradInner`, and the inner product of two covariant two-tensors, whose
components are given with two separate indices, as `Riemannian.Coord.tensorInner`.  Both are the
official inner product of covariant tensors, for tensors with one and with two indices.

## Main results

* `Published3.Links.gradInner_eq_tensorInner`, `Published3.Links.tensorInner_eq_tensorInner`.
-/

namespace Published3.Links

variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- **The inner product of two differentials** is the inner product of the covariant tensors with
one index whose components are the partial derivatives. -/
theorem gradInner_eq_tensorInner (f h : EuclideanSpace ℝ (Fin n) → ℝ) :
    _root_.Riemannian.Coord.gradInner g f h =
      Riemannian.tensorInner g (m := 1)
        (fun I y => fderiv ℝ f y (EuclideanSpace.single (I 0) 1))
        fun I y => fderiv ℝ h y (EuclideanSpace.single (I 0) 1) := by
  funext y
  simp only [Riemannian.tensorInner, Fin.prod_univ_one]
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  rfl

/-- **The inner product of two-tensors** whose components have two separate indices is the inner
product of the covariant tensors whose components have a pair of indices. -/
theorem tensorInner_eq_tensorInner (S T : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    _root_.Riemannian.Coord.tensorInner g S T =
      Riemannian.tensorInner g (m := 2) (fun I => S (I 0) (I 1)) fun I => T (I 0) (I 1) := by
  funext y
  simp only [Riemannian.tensorInner, Fin.prod_univ_two]
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

end Published3.Links
