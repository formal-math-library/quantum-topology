/-
The norm of a tensor with two indices in an orthonormal basis.
-/
import Canon.Lemmas.Links3.Riemannian.TensorInner
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The norm of a two-tensor

* `Published3.Riemannian.tensorNormSq_bilinear`: the norm of the tensor of a bilinear form in an
  orthonormal basis.
* `Published3.Riemannian.exists_orthonormal`: orthonormal bases of tangent spaces.
-/

open Bundle
open scoped ContDiff Manifold

namespace Published3.Riemannian

variable {n : ℕ}

/-- The squared norm of the tensor with two indices of a bilinear form is the sum of the squares of
the values of the form on an orthonormal basis. -/
theorem tensorNormSq_bilinear
    {m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i j, m y (b i) (b j) = if i = j then 1 else 0)
    (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (S : CovariantTensor n 2)
    (hS : ∀ I, S I y = B (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) :
    tensorNormSq m S y = ∑ i, ∑ j, B (b i) (b j) ^ 2 := by
  have hs (w : EuclideanSpace ℝ (Fin n)) : ∑ i, w i • EuclideanSpace.single i (1 : ℝ) = w := by
    ext k
    simp [Pi.single_apply]
  have hform (v : Fin 2 → EuclideanSpace ℝ (Fin n)) : S.toForm y v = B (v 0) (v 1) := by
    rw [CovariantTensor.toForm_apply, Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _
      (fun I => B (EuclideanSpace.single I.1 (1 : ℝ)) (EuclideanSpace.single I.2 (1 : ℝ)) *
        (v 0 I.1 * v 1 I.2))
      (fun I => by rw [Fin.prod_univ_two, hS]; rfl), Fintype.sum_prod_type]
    conv_rhs => rw [← hs (v 0), ← hs (v 1)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [tensorNormSq, CovariantTensor.tensorInner_eq_sum hb]
  simp only [hform, ← sq]
  exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ (fun K => B (b K.1) (b K.2) ^ 2)
    fun K => rfl).trans (Fintype.sum_prod_type _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- There is an orthonormal basis of the tangent space. -/
theorem exists_orthonormal (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) : ∃ b : Fin n → TangentSpace (𝓡 n) x,
    ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := g.inner x
  obtain ⟨b, hb⟩ := CovariantTensor.exists_orthonormal (g := fun _ => B) (y := 0)
    (fun u v => g.symm x u v) fun u hu => g.pos x u hu
  exact ⟨b, hb⟩

end Published3.Riemannian
