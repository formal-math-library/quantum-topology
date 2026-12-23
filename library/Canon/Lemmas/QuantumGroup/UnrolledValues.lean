/-
Values of the twist and of the braiding of the weight modules of the unrolled quantum group of
`sl(2)` on small modules.
-/
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink
import Canon.Lemmas.QuantumGroup.UnrolledRMatrix
import Canon.Lemmas.QuantumGroup.UnrolledTwist

/-!
# Values of the twist and of the braiding on small weight modules

Three computations with the weight modules of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`, in a form that separates the twist from its inverse and the braiding from
the reverse braiding.

## Main statements

* `QuantumGroup.UnrolledSl2.WeightModuleB.mk_one_ne_zero`: the class of `1` in `ℂ / 2ℤ` is not
  zero.
* `QuantumGroup.UnrolledSl2.WeightModuleB.twist_inv_app_standardModule_three_one_apply`: at
  `r = 3` the inverse of the twist multiplies the highest weight vector of `S_1` by `i`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.eq_neg_I_of_braiding_inv_oneDimModule_one`: at `r = 1`
  the inverse of the braiding of the one-dimensional module of weight `1` with itself is `-i`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The class of `1` in `ℂ / 2ℤ` is not zero. -/
theorem mk_one_ne_zero : (((1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨m, hm⟩
  have h : ((2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [← hm, zsmul_eq_mul, mul_comm]
  have h' := Int.cast_injective h
  omega

/-- At `r = 3` the inverse of the twist multiplies the highest weight vector of the
two-dimensional module `S_1` by `i`. -/
theorem twist_inv_app_standardModule_three_one_apply :
    ((twist 3).inv.app (standardModule 3 1)).hom.1 (Pi.single 0 1 : Fin 2 → ℂ) =
      Complex.I • (Pi.single 0 1 : Fin 2 → ℂ) := by
  have h1 := ribbonSum_highestWeightRep_single (hwCoeff_natCast_succ 3 ((1 : Fin 3) : ℕ))
    (by decide) (0 : Fin 2)
  have he : ((3 - 1 : ℕ) : ℂ) * (((1 : Fin 3) : ℕ) : ℂ) - ((((1 : Fin 3) : ℕ) : ℂ)) ^ 2 / 2 =
      (3 : ℕ) / 2 := by
    push_cast
    norm_num
  rw [he, qPow_cast_self_div_two (by norm_num)] at h1
  exact h1

/-- At `r = 1` the braiding of the one-dimensional module of weight `1` with itself multiplies
`e ⊗ e` by `i`, so its inverse multiplies it by `-i`: if the inverse multiplies `e ⊗ e` by `c`,
then `c = -i`. -/
theorem eq_neg_I_of_braiding_inv_oneDimModule_one {c : ℂ}
    (h : (β_ (oneDimModule 1 1) (oneDimModule 1 1)).inv.hom.1
        ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) =
      c • ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ))) :
    c = -Complex.I := by
  obtain ⟨hH, hE, -⟩ := oneDimModule_actions (r := 1) 1
  have h1 := braiding_apply_tmul_of_E_apply_eq_zero hH hH hE
  have he : ((1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) * (((1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ)) / 2 =
      ((1 : ℕ) : ℂ) / 2 := by
    push_cast
    norm_num
  rw [he, qPow_cast_self_div_two one_ne_zero] at h1
  have h2 : (β_ (oneDimModule 1 1) (oneDimModule 1 1)).hom.hom.1
      ((β_ (oneDimModule 1 1) (oneDimModule 1 1)).inv.hom.1
        ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ))) =
      (Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ) :=
    congrArg (fun f : oneDimModule 1 1 ⊗ oneDimModule 1 1 ⟶ oneDimModule 1 1 ⊗ oneDimModule 1 1 =>
      f.hom.1 ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)))
      (β_ (oneDimModule 1 1) (oneDimModule 1 1)).inv_hom_id
  rw [h, map_smul, h1, smul_smul] at h2
  have h3 := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (0 : Fin 1)) (LinearMap.proj (0 : Fin 1))) h2
  simp only [map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.proj_apply,
    Pi.single_eq_same, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h3
  have h4 : c = c * Complex.I * -Complex.I := by
    rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
  rw [h4, h3, one_mul]

end WeightModuleB

end UnrolledSl2

end QuantumGroup
