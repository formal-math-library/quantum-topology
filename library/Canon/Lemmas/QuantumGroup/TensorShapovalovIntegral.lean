/-
The factor-wise q-Shapovalov form on the integral form of a tensor product.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.TensorShapovalov
import Canon.Lemmas.QuantumGroup.ShapovalovIntegral

/-!
# The factor-wise q-Shapovalov form on the integral form

## Main results

* `QuantumGroup.IntegrableModule.RootForm.piTensorShapovalovFlip_mem_laurentSubalgebra`: on the
integral form
  `V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of the tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the factor-wise
  q-Shapovalov form takes values in `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- **The factor-wise q-Shapovalov form takes values in `ℤ[q, q⁻¹]` on the integral form**
`V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of the tensor product. -/
theorem piTensorShapovalovFlip_mem_laurentSubalgebra
    {x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (hx : x ∈ Carrier.piTensorIntegralForm C lam) (hy : y ∈ Carrier.piTensorIntegralForm C lam) :
    Carrier.piTensorShapovalovFlip C lam x y ∈ laurentSubalgebra ℤ ℚ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      rw [piTensorShapovalovFlip_tprod]
      exact prod_mem fun m _ => shapovalov_mem_laurentSubalgebra C (lam m) (hy m) (hx m)
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | smul a y _ hy =>
      have h : (a • y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) =
          (a : RatFunc ℚ) • y := rfl
      rw [h, LinearMap.map_smulₛₗ, smul_eq_mul]
      exact mul_mem (ratFuncBar_mem_laurentSubalgebra_int a.2) hy
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add x z _ _ hx hz =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hx hz
  | smul a x _ hx =>
    have h : (a • x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) =
        (a : RatFunc ℚ) • x := rfl
    rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hx

end IntegrableModule.RootForm

end QuantumGroup
