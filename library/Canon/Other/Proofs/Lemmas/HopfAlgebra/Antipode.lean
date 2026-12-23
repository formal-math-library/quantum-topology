import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Antipode axioms from generators

For an anti-multiplicative map `S` of a bialgebra, the elements that satisfy an antipode axiom
form a subalgebra, so both axioms can be checked on generators.
-/

open TensorProduct Coalgebra

namespace Canon

variable {k A : Type*} [CommSemiring k] [Semiring A]

section Algebra

variable [Algebra k A] (S : A →ₐ[k] Aᵐᵒᵖ)

/-- The linear endomorphism underlying an anti-multiplicative map. -/
noncomputable def antiEnd : A →ₗ[k] A :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap

@[simp] lemma antiEnd_apply (a : A) : antiEnd S a = (S a).unop := rfl

private lemma rTensor_mul (z : A ⊗[k] A) (b₁ b₂ : A) :
    LinearMap.mul' k A ((antiEnd S).rTensor A (z * (b₁ ⊗ₜ b₂))) =
      (S b₁).unop * LinearMap.mul' k A ((antiEnd S).rTensor A z) * b₂ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add u v hu hv => simp [add_mul, mul_add, hu, hv]

private lemma lTensor_mul (w : A ⊗[k] A) (a₁ a₂ : A) :
    LinearMap.mul' k A ((antiEnd S).lTensor A ((a₁ ⊗ₜ a₂) * w)) =
      a₁ * LinearMap.mul' k A ((antiEnd S).lTensor A w) * (S a₂).unop := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add u v hu hv => simp [add_mul, mul_add, hu, hv]

end Algebra

variable [Bialgebra k A] (S : A →ₐ[k] Aᵐᵒᵖ)

/-- The left antipode axiom holds everywhere once it holds on a generating set. -/
lemma mul_antiEnd_rTensor_comul {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ a ∈ s, LinearMap.mul' k A ((antiEnd S).rTensor A (comul a)) =
      algebraMap k A (counit a)) :
    LinearMap.mul' k A ∘ₗ (antiEnd S).rTensor A ∘ₗ comul = Algebra.linearMap k A ∘ₗ counit := by
  refine LinearMap.ext fun a => ?_
  change LinearMap.mul' k A ((antiEnd S).rTensor A (comul a)) = algebraMap k A (counit a)
  have ha : a ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    rw [← Bialgebra.comulAlgHom_apply, AlgHom.commutes, Bialgebra.counit_algebraMap]
    simp [Algebra.TensorProduct.algebraMap_apply]
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [Bialgebra.comul_mul, Bialgebra.counit_mul, map_mul (algebraMap k A), ← hy]
    induction (comul y : A ⊗[k] A) using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      rw [rTensor_mul, hx, ← Algebra.commutes]
      simp [mul_assoc]
    | add u v hu hv => simp [mul_add, hu, hv]

/-- The right antipode axiom holds everywhere once it holds on a generating set. -/
lemma mul_antiEnd_lTensor_comul {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ a ∈ s, LinearMap.mul' k A ((antiEnd S).lTensor A (comul a)) =
      algebraMap k A (counit a)) :
    LinearMap.mul' k A ∘ₗ (antiEnd S).lTensor A ∘ₗ comul = Algebra.linearMap k A ∘ₗ counit := by
  refine LinearMap.ext fun a => ?_
  change LinearMap.mul' k A ((antiEnd S).lTensor A (comul a)) = algebraMap k A (counit a)
  have ha : a ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    rw [← Bialgebra.comulAlgHom_apply, AlgHom.commutes, Bialgebra.counit_algebraMap]
    simp [Algebra.TensorProduct.algebraMap_apply]
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [Bialgebra.comul_mul, Bialgebra.counit_mul, map_mul (algebraMap k A), ← hx]
    induction (comul x : A ⊗[k] A) using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      rw [lTensor_mul, hy, ← Algebra.commutes, mul_assoc, Algebra.commutes]
      simp [mul_assoc]
    | add u v hu hv => simp [add_mul, hu, hv]

end Canon
