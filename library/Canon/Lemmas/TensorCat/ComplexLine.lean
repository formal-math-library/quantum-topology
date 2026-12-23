import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Complex.Basic

/-!
# The complex line in the category of finite dimensional vector spaces

Facts about the object `FGModuleCat.of ℂ ℂ` of Mathlib's category of finite dimensional
complex vector spaces and its tensor square, used to compute with one-dimensional
representations.

## Main results

* `TensorCat.braiding_line_line`: the exchange of the factors of the tensor square of the
  line is the identity.
* `TensorCat.id_line_tensor_line_ne_neg`: on that tensor square, `1 ≠ -1`.
* `TensorCat.smul_id_tensorHom_comp_leftUnitor`: the tensor square of a scalar of square `1`
  is the identity.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- In the tensor square of `ℂ`, a pure tensor is a multiple of `1 ⊗ 1`. -/
theorem tmul_eq_smul_one_tmul_one (a b : ℂ) :
    a ⊗ₜ[ℂ] b = (a * b) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
  calc a ⊗ₜ[ℂ] b = (a • (1 : ℂ)) ⊗ₜ[ℂ] (b • (1 : ℂ)) := by simp
    _ = a • ((1 : ℂ) ⊗ₜ[ℂ] (b • (1 : ℂ))) := (TensorProduct.smul_tmul' a 1 (b • 1)).symm
    _ = a • b • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by rw [TensorProduct.tmul_smul]
    _ = (a * b) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := smul_smul a b _

/-- The exchange of the two factors of the tensor square of the complex line is the
identity. -/
theorem braiding_line_line :
    (β_ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)).hom =
      𝟙 (FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ) := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change y ⊗ₜ[ℂ] x = x ⊗ₜ[ℂ] y
  rw [tmul_eq_smul_one_tmul_one y x, tmul_eq_smul_one_tmul_one x y, mul_comm]

/-- The identity of the tensor square of the complex line is not zero. -/
theorem id_line_tensor_line_ne_zero :
    𝟙 (FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ) ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0 :=
    congrArg (fun f : FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ ⟶
      FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ => f.hom.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) h
  have h2 := congrArg (TensorProduct.lid ℂ ℂ) h1
  rw [TensorProduct.lid_tmul, map_zero, one_smul] at h2
  exact one_ne_zero h2

/-- On the tensor square of the complex line, the identity is not its own negative. -/
theorem id_line_tensor_line_ne_neg :
    𝟙 (FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ) ≠
      -𝟙 (FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ) := by
  intro h
  apply id_line_tensor_line_ne_zero
  have h2 : (2 : ℂ) • 𝟙 (FGModuleCat.of ℂ ℂ ⊗ FGModuleCat.of ℂ ℂ) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The identity of the complex line is not zero. -/
theorem id_line_ne_zero : 𝟙 (FGModuleCat.of ℂ ℂ) ≠ 0 := by
  intro h
  have h1 : (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = (0 : ℂ →ₗ[ℂ] ℂ) 1 :=
    congrArg (fun f : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ =>
      (show ℂ →ₗ[ℂ] ℂ from f.hom.hom) (1 : ℂ)) h
  exact one_ne_zero h1

/-- On the tensor square of the complex line, the tensor square of a scalar of square `1` is
the identity. -/
theorem smul_id_tensorHom_comp_leftUnitor (c : ℂ) (hc : c * c = 1) :
    ((c • 𝟙 (FGModuleCat.of ℂ ℂ)) ⊗ₘ (c • 𝟙 (FGModuleCat.of ℂ ℂ))) ≫
        (λ_ (𝟙_ (FGModuleCat ℂ))).hom =
      (λ_ (𝟙_ (FGModuleCat ℂ))).hom ≫ 𝟙 (𝟙_ (FGModuleCat ℂ)) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, smul_smul, hc, one_smul, Category.id_comp,
    Category.id_comp, Category.comp_id]

end TensorCat
