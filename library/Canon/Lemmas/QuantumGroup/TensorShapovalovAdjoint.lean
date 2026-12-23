/-
Adjoints of the generators of the quantum group for the factor-wise q-Shapovalov form.
-/
import Canon.Lemmas.QuantumGroup.TensorShapovalov
import Canon.Lemmas.QuantumGroup.BarCoproduct
import Canon.Lemmas.QuantumGroup.IntegrableTensor

/-!
# Adjoints of `E_i` and `F_i` for the factor-wise q-Shapovalov form

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the generators `E_i`, `F_i` act through the coproduct.  For the
factor-wise q-Shapovalov form `⟨-, -⟩_Ш` their adjoints are not `q_i⁻¹ K_i⁻¹ F_i` and
`q_i⁻¹ K_i E_i` acting through the coproduct, as on one factor, but the same elements acting
through the bar-conjugate coproduct.  Here `⟨x, y⟩_Ш` is `Carrier.piTensorShapovalovFlip C lam x y`:
the
form with its two variables exchanged, linear in `x` and antilinear in `y`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.piTensorShapovalovFlip_piTensorE`: the adjoint of `E_i`.
* `QuantumGroup.IntegrableModule.RootForm.piTensorShapovalovFlip_piTensorF`: the adjoint of `F_i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The adjoint of `E_i` through the coproduct for the factor-wise form is
`q_i⁻¹ (K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) F_i`, with `F_i` through the bar-conjugate coproduct:
`⟨x, E_i y⟩_Ш = ⟨q_i⁻¹ (K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) F_i x, y⟩_Ш`. -/
theorem piTensorShapovalovFlip_piTensorE (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x (Carrier.piTensorE C lam i y) =
      Carrier.piTensorShapovalovFlip C lam (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opKInv C (lam m) i) (piTensorFBar C lam i x)) y := by
  rw [piTensorE_eq_sum_ite, piTensorFBar]
  simp only [LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine piTensorShapovalovFlip_map_comp C lam _ m _ _ _ (fun m' u w => ?_) x y
  rcases lt_trichotomy m' m with h | h | h
  · rw [if_pos h, if_pos h, if_neg h.ne, one_smul, Module.End.one_apply, shapovalov_opK]
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl, if_pos rfl,
      shapovalov_opE]
  · rw [if_neg h.not_gt, if_neg h.ne', if_neg h.not_gt, if_neg h.ne', if_neg h.ne', one_smul,
      opKInv_opK, Module.End.one_apply]

/-- The adjoint of `F_i` through the coproduct for the factor-wise form is
`q_i⁻¹ (K_i ⊗ ⋯ ⊗ K_i) E_i`, with `E_i` through the bar-conjugate coproduct:
`⟨x, F_i y⟩_Ш = ⟨q_i⁻¹ (K_i ⊗ ⋯ ⊗ K_i) E_i x, y⟩_Ш`. -/
theorem piTensorShapovalovFlip_piTensorF (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x (Carrier.piTensorF C lam i y) =
      Carrier.piTensorShapovalovFlip C lam (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opK C (lam m) i) (piTensorEBar C lam i x)) y := by
  rw [piTensorF_eq_sum_ite, piTensorEBar]
  simp only [LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine piTensorShapovalovFlip_map_comp C lam _ m _ _ _ (fun m' u w => ?_) x y
  rcases lt_trichotomy m' m with h | h | h
  · rw [if_pos h, if_pos h, if_neg h.ne, one_smul, Module.End.one_apply, opK_opKInv]
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl, if_pos rfl,
      shapovalov_opF]
  · rw [if_neg h.not_gt, if_neg h.ne', if_neg h.not_gt, if_neg h.ne', if_neg h.ne', one_smul,
      Module.End.one_apply, shapovalov_opKInv]

end IntegrableModule.RootForm

end QuantumGroup
