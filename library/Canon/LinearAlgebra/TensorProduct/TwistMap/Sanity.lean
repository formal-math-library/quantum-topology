/-
Tests for the twist map of the tensor square of a module.
-/
import Canon.LinearAlgebra.TensorProduct.TwistMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for the twist map

The value on elementary tensors, the agreement with Mathlib's commutativity isomorphism of the
tensor product, the involution law, the plane `ℚ²`, where the twist map moves `e₀ ⊗ e₁` and so is
not the identity, the line, where it is the identity, and the description of commutative
algebras: the multiplication of a commutative algebra is unchanged by the twist map, and that of
the `2 × 2` matrices is not.
-/

namespace TensorProduct.TwistMapSanity

open scoped TensorProduct

variable (k A : Type*) [CommSemiring k] [AddCommMonoid A] [Module k A]

/-- The twist map exchanges the factors of an elementary tensor: `τ (v ⊗ₜ w) = w ⊗ₜ v`. -/
theorem twistMap_tmul (v w : A) : twistMap k A (v ⊗ₜ[k] w) = w ⊗ₜ[k] v := by
  simp [twistMap]

/-- Over a field `K` and for a `K`-vector space `V`, the setting of the source, the twist map is
the `K`-linear map of `V ⊗[K] V` with `τ (v ⊗ₜ w) = w ⊗ₜ v`. -/
theorem twistMap_tmul_of_field (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (v w : V) :
    twistMap K V (v ⊗ₜ[K] w) = w ⊗ₜ[K] v :=
  twistMap_tmul K V v w

/-- The twist map is the only linear map exchanging the factors of all elementary tensors. -/
theorem eq_twistMap_of_tmul (f : A ⊗[k] A →ₗ[k] A ⊗[k] A)
    (hf : ∀ v w : A, f (v ⊗ₜ[k] w) = w ⊗ₜ[k] v) : f = twistMap k A := by
  refine TensorProduct.ext' fun v w => ?_
  rw [hf, twistMap_tmul]

/-- The twist map is the linear map underlying Mathlib's commutativity isomorphism
`TensorProduct.comm k A A` of the tensor product. -/
theorem twistMap_eq_comm : twistMap k A = (TensorProduct.comm k A A).toLinearMap := by
  refine TensorProduct.ext' fun v w => ?_
  rw [twistMap_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The twist map is an involution: applied twice it is the identity. -/
theorem twistMap_comp_twistMap : twistMap k A ∘ₗ twistMap k A = LinearMap.id := by
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, twistMap_tmul, twistMap_tmul, LinearMap.id_apply]

/-- The twist map is bijective. -/
theorem bijective_twistMap : Function.Bijective (twistMap k A) := by
  rw [twistMap_eq_comm]
  exact (TensorProduct.comm k A A).bijective

/-- On the plane `ℚ²` the twist map sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀`, a different tensor. -/
theorem twistMap_single_ne :
    twistMap ℚ (Fin 2 → ℚ) (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) = Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1 ∧
      (Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) ≠
        Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1 := by
  refine ⟨twistMap_tmul ℚ _ _ _, fun h => ?_⟩
  have h2 := congrArg
    (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj (0 : Fin 2))
      (LinearMap.proj (1 : Fin 2)))) h
  simp at h2

/-- The twist map of the plane `ℚ²` is not the identity. -/
theorem twistMap_ne_id : twistMap ℚ (Fin 2 → ℚ) ≠ LinearMap.id := by
  intro h
  have h1 := (twistMap_single_ne).1
  rw [h, LinearMap.id_apply] at h1
  exact twistMap_single_ne.2 h1.symm

/-- The twist map of the line `k` is the identity: `a ⊗ₜ b = b ⊗ₜ a` in `k ⊗[k] k`. -/
theorem twistMap_self : twistMap k k = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [twistMap_tmul, LinearMap.id_apply]
  have key : ∀ x y : k, x ⊗ₜ[k] y = (1 : k) ⊗ₜ[k] (x * y) := fun x y => by
    rw [← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [key b a, key a b, mul_comm]

/-- The multiplication of a commutative algebra is unchanged by the twist map. -/
theorem mul'_comp_twistMap (R B : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B] :
    LinearMap.mul' R B ∘ₗ twistMap R B = LinearMap.mul' R B := by
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, twistMap_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]

/-- An algebra whose multiplication is unchanged by the twist map is commutative. -/
theorem mul_comm_of_mul'_comp_twistMap (R B : Type*) [CommSemiring R] [Semiring B] [Algebra R B]
    (h : LinearMap.mul' R B ∘ₗ twistMap R B = LinearMap.mul' R B) (a b : B) : a * b = b * a := by
  have h1 := congrArg (fun f => f (b ⊗ₜ[R] a)) h
  simpa [twistMap_tmul] using h1

/-- The multiplication of the `2 × 2` matrices over `ℚ` is changed by the twist map. -/
theorem mul'_comp_twistMap_matrix_ne :
    LinearMap.mul' ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∘ₗ twistMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ≠
      LinearMap.mul' ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have h1 := mul_comm_of_mul'_comp_twistMap ℚ _ h (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

end TensorProduct.TwistMapSanity
