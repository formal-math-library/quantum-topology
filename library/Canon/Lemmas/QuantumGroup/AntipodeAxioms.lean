import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Checking the antipode axioms on generators

Let `A` be an algebra over a commutative semiring `R` with algebra maps `Δ : A → A ⊗ A` and
`ε : A → R`, and let `S` be an algebra map from `A` to its opposite algebra. The elements `x` of
`A` at which `S` satisfies an antipode axiom, `∑ S x₁ * x₂ = ε x` or `∑ x₁ * S x₂ = ε x` for
`Δ x = ∑ x₁ ⊗ x₂`, are closed under multiplication. Hence the antipode axioms for an algebra
given by generators and relations need only be checked on the generators.
-/

namespace QuantumGroup

open scoped TensorProduct

open MulOpposite

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (Δ : A →ₐ[R] A ⊗[R] A) (ε : A →ₐ[R] R) (S : A →ₐ[R] Aᵐᵒᵖ)

/-- The linear endomorphism underlying an algebra map to the opposite algebra. -/
def unopLinearMap : A →ₗ[R] A := (opLinearEquiv R).symm.toLinearMap ∘ₗ S.toLinearMap

/-- The value of the underlying linear endomorphism. -/
@[simp]
theorem unopLinearMap_apply (x : A) : unopLinearMap S x = unop (S x) := rfl

/-- For an anti-multiplicative map `S`, the map `x ⊗ y ↦ S x * y` sends `t * (y₁ ⊗ y₂)` to
`S y₁ * (image of t) * y₂`. -/
theorem mul_rTensor_mul_tmul (t : A ⊗[R] A) (y₁ y₂ : A) :
    LinearMap.mul' R A ((unopLinearMap S).rTensor A (t * y₁ ⊗ₜ y₂)) =
      unop (S y₁) * LinearMap.mul' R A ((unopLinearMap S).rTensor A t) * y₂ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x₁ x₂ => simp [mul_assoc]
  | add t t' ht ht' => simp only [add_mul, map_add, ht, ht', mul_add]

/-- For an anti-multiplicative map `S`, the map `x ⊗ y ↦ x * S y` sends `(x₁ ⊗ x₂) * t` to
`x₁ * (image of t) * S x₂`. -/
theorem mul_lTensor_tmul_mul (t : A ⊗[R] A) (x₁ x₂ : A) :
    LinearMap.mul' R A ((unopLinearMap S).lTensor A (x₁ ⊗ₜ x₂ * t)) =
      x₁ * LinearMap.mul' R A ((unopLinearMap S).lTensor A t) * unop (S x₂) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y₁ y₂ => simp [mul_assoc]
  | add t t' ht ht' => simp only [mul_add, map_add, ht, ht', add_mul]

/-- The elements at which an anti-multiplicative map satisfies the left antipode axiom are closed
under multiplication. -/
theorem mul_rTensor_comul_mul {x y : A}
    (hx : LinearMap.mul' R A ((unopLinearMap S).rTensor A (Δ x)) = algebraMap R A (ε x))
    (hy : LinearMap.mul' R A ((unopLinearMap S).rTensor A (Δ y)) = algebraMap R A (ε y)) :
    LinearMap.mul' R A ((unopLinearMap S).rTensor A (Δ (x * y))) = algebraMap R A (ε (x * y)) := by
  have key : ∀ w : A ⊗[R] A, LinearMap.mul' R A ((unopLinearMap S).rTensor A (Δ x * w)) =
      ε x • LinearMap.mul' R A ((unopLinearMap S).rTensor A w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y₁ y₂ =>
      rw [mul_rTensor_mul_tmul, hx]
      simp [Algebra.smul_def, mul_assoc, Algebra.commutes]
    | add w w' hw hw' => simp only [mul_add, map_add, hw, hw', smul_add]
  rw [map_mul, key, hy, map_mul, map_mul, Algebra.smul_def]

/-- The elements at which an anti-multiplicative map satisfies the right antipode axiom are
closed under multiplication. -/
theorem mul_lTensor_comul_mul {x y : A}
    (hx : LinearMap.mul' R A ((unopLinearMap S).lTensor A (Δ x)) = algebraMap R A (ε x))
    (hy : LinearMap.mul' R A ((unopLinearMap S).lTensor A (Δ y)) = algebraMap R A (ε y)) :
    LinearMap.mul' R A ((unopLinearMap S).lTensor A (Δ (x * y))) = algebraMap R A (ε (x * y)) := by
  have key : ∀ w : A ⊗[R] A, LinearMap.mul' R A ((unopLinearMap S).lTensor A (w * Δ y)) =
      ε y • LinearMap.mul' R A ((unopLinearMap S).lTensor A w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      rw [mul_lTensor_tmul_mul, hy]
      simp [Algebra.smul_def, mul_assoc, Algebra.commutes]
    | add w w' hw hw' => simp only [add_mul, map_add, hw, hw', smul_add]
  rw [map_mul, key, hx, map_mul, map_mul, Algebra.smul_def, Algebra.commutes]

end QuantumGroup
