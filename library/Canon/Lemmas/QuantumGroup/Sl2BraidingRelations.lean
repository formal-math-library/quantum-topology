import Canon.Lemmas.QuantumGroup.Sl2Braiding
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Relations of the braiding of the two-dimensional module of quantum `sl₂`

The braiding `QuantumGroup.Sl2Braiding.braid` of the two-dimensional module `V` of quantum `sl₂`
with itself is invertible and satisfies the braid relation on `V ⊗ V ⊗ V`.
-/

namespace QuantumGroup

namespace Sl2Braiding

open scoped TensorProduct

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The braiding is invertible: its inverse is `s² c + (s⁻¹ - s³)`, as follows from the quadratic
relation `(c - s) (c + s⁻³) = 0`. -/
theorem braid_comp_inverse :
    braid s hs ∘ₗ ((s : k) ^ 2 • braid s hs + ((s : k)⁻¹ - (s : k) ^ 3) • LinearMap.id) =
      LinearMap.id := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul s hs ?_
  simp only [Fin.forall_fin_two, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, braid_zero_zero,
    braid_zero_one, braid_one_zero, braid_one_one, map_add, map_smul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> ring

/-- The inverse `s² c + (s⁻¹ - s³)` of the braiding is an inverse on the other side too. -/
theorem inverse_comp_braid :
    ((s : k) ^ 2 • braid s hs + ((s : k)⁻¹ - (s : k) ^ 3) • LinearMap.id) ∘ₗ braid s hs =
      LinearMap.id := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul s hs ?_
  simp only [Fin.forall_fin_two, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, braid_zero_zero,
    braid_zero_one, braid_one_zero, braid_one_one, map_add, map_smul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> ring

/-- Two linear maps on the tensor cube `(V ⊗ V) ⊗ V` of the two-dimensional module are equal
when they agree on the eight tensors `(e_a ⊗ e_b) ⊗ e_c`. -/
theorem ext_tmul_tmul {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (V s hs ⊗[k] V s hs) ⊗[k] V s hs →ₗ[k] M}
    (h : ∀ a b c : Fin 2, f ((e s hs a ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c) =
      g ((e s hs a ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c)) : f = g := by
  refine (((basis s hs).tensorProduct (basis s hs)).tensorProduct (basis s hs)).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, basis_apply,
    basis_apply, basis_apply]
  exact h _ _ _

/-- The braid relation, or Yang–Baxter equation, of the braiding `c` on `V ⊗ V ⊗ V`:
`c₁₂ c₂₃ c₁₂ = c₂₃ c₁₂ c₂₃`, where `c₁₂ = c ⊗ 1` and `c₂₃ = 1 ⊗ c`. -/
theorem braid_yangBaxter :
    (braid s hs).rTensor (V s hs) ∘ₗ
        ((TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).symm.toLinearMap ∘ₗ
          (braid s hs).lTensor (V s hs) ∘ₗ
            (TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).toLinearMap) ∘ₗ
          (braid s hs).rTensor (V s hs) =
      ((TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).symm.toLinearMap ∘ₗ
          (braid s hs).lTensor (V s hs) ∘ₗ
            (TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).toLinearMap) ∘ₗ
        (braid s hs).rTensor (V s hs) ∘ₗ
          ((TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).symm.toLinearMap ∘ₗ
            (braid s hs).lTensor (V s hs) ∘ₗ
              (TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).toLinearMap) := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul_tmul s hs fun a b c => ?_
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      braid_zero_zero, braid_zero_one, braid_one_zero, braid_one_one, map_add, map_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, smul_tmul_left, TensorProduct.tmul_smul,
      smul_add, Fin.zero_eta, Fin.mk_one, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] <;>
    (match_scalars <;> first | ring1 | (field_simp; ring1))

end Sl2Braiding

end QuantumGroup
