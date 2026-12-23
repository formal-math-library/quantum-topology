import Canon.Lemmas.Links3.Proofs.Riemannian.TwoTensorInner
import Canon.Lemmas.Riemannian.Coordinate.TensorInnerLaplacian

/-!
# The squared norm of the gradient of a two-tensor

The computations in coordinates write the squared norm of a covariant tensor with three indices,
such as the covariant derivative of a two-tensor, as the contraction `g^ab ⟨D_a, D_b⟩` of its first
index. It is the official squared norm.

## Main results

* `Published3.Links.tensorInner_succ`: the first index of an inner product, contracted last.
* `Published3.Links.gradTensorSq_eq_tensorNormSq`.
-/

namespace Published3.Links

variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- The inner product of two covariant tensors with `m + 1` indices contracts the inner products of
the tensors with `m` indices that remain when the first index is fixed. -/
theorem tensorInner_succ {m : ℕ} (S T : Riemannian.CovariantTensor n (m + 1))
    (y : EuclideanSpace ℝ (Fin n)) :
    Riemannian.tensorInner g S T y = ∑ a, ∑ b, Riemannian.inverseMetric g y a b *
      Riemannian.tensorInner g (fun I => S (Fin.cons a I)) (fun J => T (Fin.cons b J)) y := by
  have e (f : (Fin (m + 1) → Fin n) → ℝ) : ∑ I, f I = ∑ a, ∑ I, f (Fin.cons a I) :=
    ((Fin.consEquiv fun _ => Fin n).sum_comp f).symm.trans (Fintype.sum_prod_type _)
  simp only [Riemannian.tensorInner, Finset.mul_sum, Fin.prod_univ_succ, e, Fin.cons_zero,
    Fin.cons_succ, mul_assoc]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **The squared norm of a tensor with three indices**, such as the gradient of a two-tensor. -/
theorem gradTensorSq_eq_tensorNormSq (D : Fin n → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    _root_.Riemannian.Coord.gradTensorSq g D =
      Riemannian.tensorNormSq g (m := 3) fun I => D (I 0) (I 1) (I 2) := by
  funext y
  simp only [_root_.Riemannian.Coord.gradTensorSq, tensorInner_eq_tensorInner,
    Riemannian.tensorNormSq, tensorInner_succ g (m := 2)]
  rfl

end Published3.Links
