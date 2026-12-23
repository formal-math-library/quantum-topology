/-
A tensor product of graded vector spaces that is not zero.
-/
import Canon.GradedObject.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tensor products of homogeneous elements

## Main results

* `Published5.ιTensorObj_tmul_ne_zero`: the tensor product of two homogeneous elements that are not
  zero is not zero.
-/

open CategoryTheory GradedObject.Monoidal

open scoped MonoidalCategory TensorProduct

universe u

namespace Published5

variable {K : Type u} [Field K]

/-- The tensor product of two homogeneous elements that are not zero is not zero in the graded
tensor product. -/
theorem ιTensorObj_tmul_ne_zero (V W : GradedObject ℤ (ModuleCat.{u} K)) (k l j : ℤ)
    (h : k + l = j) {x : V k} {y : W l} (hx : x ≠ 0) (hy : y ≠ 0) :
    (ιTensorObj V W k l j h).hom (x ⊗ₜ[K] y) ≠ 0 := by
  classical
  intro h₀
  let p : tensorObj V W j ⟶ V k ⊗ W l := tensorObjDesc fun k' l' h' =>
    if hk : k' = k ∧ l' = l then eqToHom (by rw [hk.1, hk.2]) else 0
  have h₁ : ιTensorObj V W k l j h ≫ p = 𝟙 _ := by
    rw [ι_tensorObjDesc]
    simp
  have h₂ := congrArg (fun f => f.hom (x ⊗ₜ[K] y)) h₁
  have h₃ : x ⊗ₜ[K] y = 0 := h₂.symm.trans ((congrArg p.hom h₀).trans (map_zero _))
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K x).1 hx)
  obtain ⟨g, hg⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K y).1 hy)
  exact mul_ne_zero hf hg (by
    simpa using congrArg (LinearMap.mul' K K ∘ₗ TensorProduct.map f g) h₃)

end Published5
