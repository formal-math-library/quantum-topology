import Canon.Lemmas.QuantumGroup.B2Braiding
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Relations of the braiding of the spin module of type `B₂`

The braiding `QuantumGroup.B2Braiding.braid` of the spin module `V` of the quantum group of type
`B₂` with itself satisfies a cubic relation, with the eigenvalues `q`, `-q⁻¹`, `-q⁻⁵`, and the
braid relation on `V ⊗ V ⊗ V`.  For the braid relation the sixty-four basis tensors are checked
in four lemmas, one for each first factor.
-/

namespace QuantumGroup

namespace B2Braiding

open scoped TensorProduct

open CartanDatum (typeB2)

open Sl2Braiding (smul_tmul_left)

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- Two linear maps on the tensor cube `(V ⊗ V) ⊗ V` of the spin module are equal when they agree
on the tensors `(e_a ⊗ e_b) ⊗ e_c`. -/
theorem ext_tmul_tmul {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (V s hs ⊗[k] V s hs) ⊗[k] V s hs →ₗ[k] M}
    (h : ∀ a b c : Fin 4, f ((e s hs a ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c) =
      g ((e s hs a ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c)) : f = g := by
  refine (((basis s hs).tensorProduct (basis s hs)).tensorProduct (basis s hs)).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, basis_apply,
    basis_apply, basis_apply]
  exact h _ _ _

/-- The cubic relation of the braiding `c` of the spin module of type `B₂`:
`(c - s²) (c + s⁻²) (c + s⁻¹⁰) = 0`.  With `q = s ^ 2` the eigenvalues are `q`, `-q⁻¹` and `-q⁻⁵`,
on the summands of dimensions `10`, `5` and `1` of the tensor square. -/
theorem braid_cubic :
    (braid s hs - (s : k) ^ 2 • LinearMap.id) ∘ₗ
        (braid s hs + ((s : k) ^ 2)⁻¹ • LinearMap.id) ∘ₗ
          (braid s hs + ((s : k) ^ 10)⁻¹ • LinearMap.id) = 0 := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul s hs fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, braid_tmul, map_add,
      map_smul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    (match_scalars <;> first | ring1 | (field_simp; ring1))

/-- The braiding on the first two factors of `(V ⊗ V) ⊗ V`. -/
noncomputable def braidLeft : Module.End k ((V s hs ⊗[k] V s hs) ⊗[k] V s hs) :=
  (braid s hs).rTensor (V s hs)

/-- The braiding on the last two factors of `(V ⊗ V) ⊗ V`. -/
noncomputable def braidRight : Module.End k ((V s hs ⊗[k] V s hs) ⊗[k] V s hs) :=
  (TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).symm.toLinearMap ∘ₗ
    (braid s hs).lTensor (V s hs) ∘ₗ
      (TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).toLinearMap

/-- The braiding on the first two factors, on pure tensors. -/
theorem braidLeft_tmul (x y z : V s hs) :
    braidLeft s hs ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = braid s hs (x ⊗ₜ[k] y) ⊗ₜ[k] z :=
  rfl

/-- The braiding on the last two factors, on pure tensors. -/
theorem braidRight_tmul (x y z : V s hs) :
    braidRight s hs ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (TensorProduct.assoc k (V s hs) (V s hs) (V s hs)).symm (x ⊗ₜ[k] braid s hs (y ⊗ₜ[k] z)) :=
  rfl

/-- The braid relation on the tensors `(e₀ ⊗ e_b) ⊗ e_c`. -/
theorem yangBaxter_apply_zero (b c : Fin 4) :
    braidLeft s hs (braidRight s hs (braidLeft s hs
        ((e s hs 0 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) =
      braidRight s hs (braidLeft s hs (braidRight s hs
        ((e s hs 0 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  fin_cases b <;> fin_cases c <;>
    simp only [braidLeft_tmul, braidRight_tmul, TensorProduct.assoc_symm_tmul,
      braid_tmul, map_add, map_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, smul_tmul_left, TensorProduct.tmul_smul,
      smul_add, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    (match_scalars <;> first | ring1 | field_simp)

/-- The braid relation on the tensors `(e₁ ⊗ e_b) ⊗ e_c`. -/
theorem yangBaxter_apply_one (b c : Fin 4) :
    braidLeft s hs (braidRight s hs (braidLeft s hs
        ((e s hs 1 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) =
      braidRight s hs (braidLeft s hs (braidRight s hs
        ((e s hs 1 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  fin_cases b <;> fin_cases c <;>
    simp only [braidLeft_tmul, braidRight_tmul, TensorProduct.assoc_symm_tmul,
      braid_tmul, map_add, map_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, smul_tmul_left, TensorProduct.tmul_smul,
      smul_add, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- The braid relation on the tensors `(e₂ ⊗ e_b) ⊗ e_c`. -/
theorem yangBaxter_apply_two (b c : Fin 4) :
    braidLeft s hs (braidRight s hs (braidLeft s hs
        ((e s hs 2 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) =
      braidRight s hs (braidLeft s hs (braidRight s hs
        ((e s hs 2 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  fin_cases b <;> fin_cases c <;>
    simp only [braidLeft_tmul, braidRight_tmul, TensorProduct.assoc_symm_tmul,
      braid_tmul, map_add, map_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, smul_tmul_left, TensorProduct.tmul_smul,
      smul_add, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- The braid relation on the tensors `(e₃ ⊗ e_b) ⊗ e_c`. -/
theorem yangBaxter_apply_three (b c : Fin 4) :
    braidLeft s hs (braidRight s hs (braidLeft s hs
        ((e s hs 3 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) =
      braidRight s hs (braidLeft s hs (braidRight s hs
        ((e s hs 3 ⊗ₜ[k] e s hs b) ⊗ₜ[k] e s hs c))) := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  fin_cases b <;> fin_cases c <;>
    simp only [braidLeft_tmul, braidRight_tmul, TensorProduct.assoc_symm_tmul,
      braid_tmul, map_add, map_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, smul_tmul_left, TensorProduct.tmul_smul,
      smul_add, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- The braid relation, or Yang–Baxter equation, of the braiding `c` of the spin module of type
`B₂` on `V ⊗ V ⊗ V`: `c₁₂ c₂₃ c₁₂ = c₂₃ c₁₂ c₂₃`, where `c₁₂ = c ⊗ 1` and `c₂₃ = 1 ⊗ c`. -/
theorem braid_yangBaxter :
    braidLeft s hs ∘ₗ braidRight s hs ∘ₗ braidLeft s hs =
      braidRight s hs ∘ₗ braidLeft s hs ∘ₗ braidRight s hs := by
  refine ext_tmul_tmul s hs fun a b c => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  fin_cases a
  exacts [yangBaxter_apply_zero s hs b c, yangBaxter_apply_one s hs b c,
    yangBaxter_apply_two s hs b c, yangBaxter_apply_three s hs b c]

end B2Braiding

end QuantumGroup
