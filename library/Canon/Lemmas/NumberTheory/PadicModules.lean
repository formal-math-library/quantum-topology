import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Separated modules over the `ℓ`-adic integers

The additive maps to a module over the `ℓ`-adic integers are linear, if the powers of `ℓ` divide no
element other than zero.

## Main results

* `PadicInt.map_smul_of_separated`
* `PadicInt.nonempty_tensor_equiv`: the extension of scalars of such a module.
-/

open scoped TensorProduct

namespace PadicInt

variable {ℓ : ℕ} [Fact ℓ.Prime] {N : Type*} [AddCommGroup N] [Module ℤ_[ℓ] N]
  (h : ∀ x : N, (∀ n : ℕ, ∃ y : N, ℓ ^ n • y = x) → x = 0)

include h

/-- An additive map to a module over the `ℓ`-adic integers is linear, if the powers of `ℓ` divide no
element other than zero. -/
theorem map_smul_of_separated {D : Type*} [AddCommGroup D] [Module ℤ_[ℓ] D] (f : D →+ N) (a : ℤ_[ℓ])
    (x : D) : f (a • x) = a • f x := by
  refine sub_eq_zero.1 (h _ fun n ↦ ?_)
  obtain ⟨z, b, rfl⟩ : ∃ (z : ℕ) (b : ℤ_[ℓ]), a = z + (ℓ ^ n : ℕ) * b := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (appr_spec n a)
    exact ⟨a.appr n, b, by rw [Nat.cast_pow, mul_comm, hb, add_sub_cancel]⟩
  refine ⟨f (b • x) - b • f x, ?_⟩
  rw [add_smul, add_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul,
    add_sub_add_left_eq_sub, smul_sub]

/-- Let `O` be a quotient of the `ℓ`-adic integers. The extension of scalars of a module over `O`
depends only on its additive group, if the powers of `ℓ` divide no element other than zero. -/
theorem nonempty_tensor_equiv {O K D : Type*} [CommRing O] [Algebra ℤ_[ℓ] O]
    (hO : Function.Surjective (algebraMap ℤ_[ℓ] O)) [CommRing K] [Algebra O K] [Algebra ℤ_[ℓ] K]
    [IsScalarTower ℤ_[ℓ] O K] [Algebra ℚ_[ℓ] K] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K] [AddCommGroup D]
    [Module O D] (f : D ≃+ N) : Nonempty (K ⊗[O] D ≃ₗ[K] K ⊗[ℚ_[ℓ]] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] N)) := by
  let _ : Module ℤ_[ℓ] D := Module.compHom D (algebraMap ℤ_[ℓ] O)
  have : IsScalarTower ℤ_[ℓ] O D := .of_algebraMap_smul fun _ _ ↦ rfl
  have : TensorProduct.CompatibleSMul ℤ_[ℓ] O K D := .of_algebraMap_surjective K D hO
  exact ⟨TensorProduct.equivOfCompatibleSMul ℤ_[ℓ] O K K D ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (.refl K K)
      (f.toLinearEquiv (map_smul_of_separated h f.toAddMonoidHom)) ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] K K N).symm⟩

end PadicInt
