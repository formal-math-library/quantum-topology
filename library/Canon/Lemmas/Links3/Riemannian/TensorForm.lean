/-
The multilinear forms with given components.
-/
import Canon.Published3.Riemannian.TensorComponents
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The multilinear forms of a covariant tensor field

`Published3.Riemannian.CovariantTensor.toForm S y` is the `m`-linear form at the point `y` of the
covariant `m`-tensor field with the components `S`.
-/

namespace Published3.Riemannian.CovariantTensor

variable {n m : ℕ}

/-- The `m`-linear form at the point `y` of the covariant `m`-tensor field with the components `S`:
the sum of the forms `S_I(y) dx^{i₁} ⊗ ⋯ ⊗ dx^{iₘ}`. -/
noncomputable def toForm (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n)) :
    MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) ℝ :=
  ∑ I : Fin m → Fin n, S I y •
    (MultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compLinearMap
      fun s => (EuclideanSpace.proj (I s) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap

/-- The value of the form on vectors, in terms of their coordinates. -/
theorem toForm_apply (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n))
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    S.toForm y v = ∑ I : Fin m → Fin n, S I y * ∏ s, v s (I s) := by
  simp [toForm]

/-- The values of the form on the standard basis are the components. -/
theorem toForm_single (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n))
    (I : Fin m → Fin n) :
    S.toForm y (fun s => EuclideanSpace.single (I s) 1) = S I y := by
  rw [toForm_apply, Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
  · simp

/-- A field of `m`-linear forms is determined by its components. -/
theorem eq_toForm {S : CovariantTensor n m} {y : EuclideanSpace ℝ (Fin n)}
    {T : MultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) ℝ}
    (hT : ∀ I : Fin m → Fin n, T (fun s => EuclideanSpace.single (I s) 1) = S I y) :
    T = S.toForm y := by
  refine Module.Basis.ext_multilinear
    (fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) fun I => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [hT, toForm_single]

end Published3.Riemannian.CovariantTensor
