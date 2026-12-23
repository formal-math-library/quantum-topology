import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped TensorProduct

namespace HalfTracePair

noncomputable section

/-- `ℚ × ℚ` as an object of `Mod_ℚ`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
abbrev pair : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- The first idempotent `(1, 0)` of `ℚ × ℚ`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
abbrev e₁ : ℚ × ℚ := (1, 0)

/-- The second idempotent `(0, 1)` of `ℚ × ℚ`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
abbrev e₂ : ℚ × ℚ := (0, 1)

/-- The vector `(2, 0) = 2 e₁`, the left leg of `Δ e₁`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
abbrev d₁ : ℚ × ℚ := (2, 0)

/-- The vector `(0, 2) = 2 e₂`, the left leg of `Δ e₂`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
abbrev d₂ : ℚ × ℚ := (0, 2)

/-- The unit `r ↦ (r, r)` of `ℚ × ℚ`, as a linear map.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def etaLin : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun r := (r, r)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The value of `etaLin`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
@[simp] theorem etaLin_apply (r : ℚ) : etaLin r = (r, r) := rfl

/-- The Frobenius form `(a, b) ↦ (a + b) / 2` of `ℚ × ℚ`, as a linear map.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def epsLin : ℚ × ℚ →ₗ[ℚ] ℚ where
  toFun x := (x.1 + x.2) / 2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

/-- The value of `epsLin`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
@[simp] theorem epsLin_apply (x : ℚ × ℚ) : epsLin x = (x.1 + x.2) / 2 := rfl

/-- The comultiplication dual to the multiplication under the form,
`(a, b) ↦ a • d₁ ⊗ e₁ + b • d₂ ⊗ e₂`, as a linear map.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def deltaLin : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) where
  toFun x := x.1 • (d₁ ⊗ₜ e₁) + x.2 • (d₂ ⊗ₜ e₂)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

/-- The value of `deltaLin`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
@[simp] theorem deltaLin_apply (x : ℚ × ℚ) :
    deltaLin x = x.1 • (d₁ ⊗ₜ e₁) + x.2 • (d₂ ⊗ₜ e₂) := rfl

/-- Morphisms out of `pair` agree once they agree on the idempotents `e₁`, `e₂`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem hom_ext₁ {N : ModuleCat.{0} ℚ} {f g : pair ⟶ N} (h₁ : f e₁ = g e₁) (h₂ : f e₂ = g e₂) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  all_goals first | exact h₁ | exact h₂

/-- Morphisms out of `pair ⊗ pair` agree once they agree on the four basis tensors.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem hom_ext₂ {N : ModuleCat.{0} ℚ} {f g : pair ⊗ pair ⟶ N}
    (h₁₁ : f (e₁ ⊗ₜ e₁) = g (e₁ ⊗ₜ e₁)) (h₁₂ : f (e₁ ⊗ₜ e₂) = g (e₁ ⊗ₜ e₂))
    (h₂₁ : f (e₂ ⊗ₜ e₁) = g (e₂ ⊗ₜ e₁)) (h₂₂ : f (e₂ ⊗ₜ e₂) = g (e₂ ⊗ₜ e₂)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.prod_ext
    (LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)))
    (LinearMap.ext_ring (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply]
  all_goals first | exact h₁₁ | exact h₁₂ | exact h₂₁ | exact h₂₂

/-- Morphisms out of `𝟙 ⊗ pair` agree once they agree on `1 ⊗ e₁` and `1 ⊗ e₂`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem hom_ext₁ₗ {N : ModuleCat.{0} ℚ} {f g : 𝟙_ (ModuleCat.{0} ℚ) ⊗ pair ⟶ N}
    (h₁ : f (1 ⊗ₜ e₁) = g (1 ⊗ₜ e₁)) (h₂ : f (1 ⊗ₜ e₂) = g (1 ⊗ₜ e₂)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring
    (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply]
  all_goals first | exact h₁ | exact h₂

/-- Morphisms out of `pair ⊗ 𝟙` agree once they agree on `e₁ ⊗ 1` and `e₂ ⊗ 1`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem hom_ext₁ᵣ {N : ModuleCat.{0} ℚ} {f g : pair ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ N}
    (h₁ : f (e₁ ⊗ₜ 1) = g (e₁ ⊗ₜ 1)) (h₂ : f (e₂ ⊗ₜ 1) = g (e₂ ⊗ₜ 1)) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.prod_ext
    (LinearMap.ext_ring (LinearMap.ext_ring ?_)) (LinearMap.ext_ring (LinearMap.ext_ring ?_))))
  all_goals simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.compr₂ₛₗ_apply]
  all_goals first | exact h₁ | exact h₂

/-- `(2, 0) ⊗ (1/2) = e₁ ⊗ 1`: a scalar moved across the tensor sign.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem d₁_tmul_half : d₁ ⊗ₜ[ℚ] (1 / 2 : ℚ) = e₁ ⊗ₜ[ℚ] (1 : ℚ) := by
  rw [show (1 / 2 : ℚ) = (1 / 2 : ℚ) • (1 : ℚ) by norm_num, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  congr 1
  ext <;> norm_num

/-- `(0, 2) ⊗ (1/2) = e₂ ⊗ 1`: a scalar moved across the tensor sign.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem d₂_tmul_half : d₂ ⊗ₜ[ℚ] (1 / 2 : ℚ) = e₂ ⊗ₜ[ℚ] (1 : ℚ) := by
  rw [show (1 / 2 : ℚ) = (1 / 2 : ℚ) • (1 : ℚ) by norm_num, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  congr 1
  ext <;> norm_num

/-- `(2 v) ⊗ ((2 v) ⊗ v) = (2 · 2) v ⊗ (v ⊗ v)`: scalars gathered out of a triple tensor.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
theorem two_tmul_two_tmul (v : ℚ × ℚ) :
    ((2 : ℚ) • v) ⊗ₜ[ℚ] (((2 : ℚ) • v) ⊗ₜ[ℚ] v) = ((2 * 2 : ℚ) • v) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) := by
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- Model: `ℚ × ℚ` with the Frobenius form `(a, b) ↦ (a + b) / 2` as a Frobenius object of
`Mod_ℚ`: the ring's multiplication, the unit `r ↦ (r, r)`, the form as counit and its dual
comultiplication `Δ e₁ = 2 e₁ ⊗ e₁`, `Δ e₂ = 2 e₂ ⊗ e₂`. The form is `u · tr` with `tr` the trace
form and `u = (1/2, 1/2)` a unit, a Frobenius form by Abrams' Proposition 2.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
instance frobeniusObj : FrobeniusObj pair where
  one := ModuleCat.ofHom etaLin
  mul := ModuleCat.MonoidalCategory.tensorLift (fun x y : ℚ × ℚ => x * y)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)
  one_mul := hom_ext₁ₗ
    (by show etaLin 1 * e₁ = (1 : ℚ) • e₁; simp [e₁])
    (by show etaLin 1 * e₂ = (1 : ℚ) • e₂; simp [e₂])
  mul_one := hom_ext₁ᵣ
    (by show e₁ * etaLin 1 = (1 : ℚ) • e₁; simp [e₁])
    (by show e₂ * etaLin 1 = (1 : ℚ) • e₂; simp [e₂])
  mul_assoc := ModuleCat.hom_ext
    (TensorProduct.ext_threefold fun (x y z : ℚ × ℚ) => _root_.mul_assoc x y z)
  counit := ModuleCat.ofHom epsLin
  comul := ModuleCat.ofHom deltaLin
  counit_comul := hom_ext₁
    (by
      show epsLin (e₁.1 • d₁) ⊗ₜ[ℚ] e₁ + epsLin (e₁.2 • d₂) ⊗ₜ[ℚ] e₂ = (1 : ℚ) ⊗ₜ[ℚ] e₁
      simp [e₁, e₂, d₁, d₂])
    (by
      show epsLin (e₂.1 • d₁) ⊗ₜ[ℚ] e₁ + epsLin (e₂.2 • d₂) ⊗ₜ[ℚ] e₂ = (1 : ℚ) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, d₁, d₂])
  comul_counit := hom_ext₁
    (by
      show (e₁.1 • d₁) ⊗ₜ[ℚ] epsLin e₁ + (e₁.2 • d₂) ⊗ₜ[ℚ] epsLin e₂ = e₁ ⊗ₜ[ℚ] (1 : ℚ)
      simp only [one_smul, zero_smul, TensorProduct.zero_tmul, add_zero, epsLin_apply]
      exact d₁_tmul_half)
    (by
      show (e₂.1 • d₁) ⊗ₜ[ℚ] epsLin e₁ + (e₂.2 • d₂) ⊗ₜ[ℚ] epsLin e₂ = e₂ ⊗ₜ[ℚ] (1 : ℚ)
      simp only [one_smul, zero_smul, TensorProduct.zero_tmul, zero_add, epsLin_apply]
      exact d₂_tmul_half)
  comul_assoc := hom_ext₁
    (by
      show (e₁.1 • d₁) ⊗ₜ[ℚ] deltaLin e₁ + (e₁.2 • d₂) ⊗ₜ[ℚ] deltaLin e₂ =
        (((e₁.1 • d₁).1 • d₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) + ((e₁.1 • d₁).2 • d₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₁)) +
        (((e₁.2 • d₂).1 • d₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₂) + ((e₁.2 • d₂).2 • d₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₂))
      simpa [e₁, e₂, d₁, d₂] using two_tmul_two_tmul e₁)
    (by
      show (e₂.1 • d₁) ⊗ₜ[ℚ] deltaLin e₁ + (e₂.2 • d₂) ⊗ₜ[ℚ] deltaLin e₂ =
        (((e₂.1 • d₁).1 • d₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₁) + ((e₂.1 • d₁).2 • d₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₁)) +
        (((e₂.2 • d₂).1 • d₁) ⊗ₜ[ℚ] (e₁ ⊗ₜ[ℚ] e₂) + ((e₂.2 • d₂).2 • d₂) ⊗ₜ[ℚ] (e₂ ⊗ₜ[ℚ] e₂))
      simpa [e₁, e₂, d₁, d₂] using two_tmul_two_tmul e₂)
  mul_comul := hom_ext₂
    (by
      show deltaLin (e₁ * e₁) = (e₁.1 • d₁) ⊗ₜ[ℚ] (e₁ * e₁) + (e₁.2 • d₂) ⊗ₜ[ℚ] (e₂ * e₁)
      simp [e₁, e₂, d₁, d₂])
    (by
      show deltaLin (e₁ * e₂) = (e₁.1 • d₁) ⊗ₜ[ℚ] (e₁ * e₂) + (e₁.2 • d₂) ⊗ₜ[ℚ] (e₂ * e₂)
      simp [e₁, e₂, d₁, d₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₁) = (e₂.1 • d₁) ⊗ₜ[ℚ] (e₁ * e₁) + (e₂.2 • d₂) ⊗ₜ[ℚ] (e₂ * e₁)
      simp [e₁, e₂, d₁, d₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₂) = (e₂.1 • d₁) ⊗ₜ[ℚ] (e₁ * e₂) + (e₂.2 • d₂) ⊗ₜ[ℚ] (e₂ * e₂)
      simp [e₁, e₂, d₁, d₂, Prod.mk_zero_zero])
  mul_comul' := hom_ext₂
    (by
      show deltaLin (e₁ * e₁) = (e₁ * (e₁.1 • d₁)) ⊗ₜ[ℚ] e₁ + (e₁ * (e₁.2 • d₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, d₁, d₂])
    (by
      show deltaLin (e₁ * e₂) = (e₁ * (e₂.1 • d₁)) ⊗ₜ[ℚ] e₁ + (e₁ * (e₂.2 • d₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, d₁, d₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₁) = (e₂ * (e₁.1 • d₁)) ⊗ₜ[ℚ] e₁ + (e₂ * (e₁.2 • d₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, d₁, d₂, Prod.mk_zero_zero])
    (by
      show deltaLin (e₂ * e₂) = (e₂ * (e₂.1 • d₁)) ⊗ₜ[ℚ] e₁ + (e₂ * (e₂.2 • d₂)) ⊗ₜ[ℚ] e₂
      simp [e₁, e₂, d₁, d₂])

/-- The diagonal `r ↦ (r, r)`, a morphism from the unit object `ℚ` of `Mod_ℚ` to `pair`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def diag : 𝟙_ (ModuleCat.{0} ℚ) ⟶ pair := ModuleCat.ofHom etaLin

/-- The map `r ↦ (2 r, 0)` from the unit object `ℚ` of `Mod_ℚ` to `pair`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def twiceFirst : 𝟙_ (ModuleCat.{0} ℚ) ⟶ pair :=
  ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ ((2 : ℚ) • LinearMap.id))

/-- The endomorphism `(a, b) ↦ (a, a)` of `pair`, a ring map of `ℚ × ℚ`.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def firstDiag : pair ⟶ pair := ModuleCat.ofHom (etaLin ∘ₗ LinearMap.fst ℚ ℚ ℚ)

/-- The linear form `x ⊗ y ↦ x.1 * y.2` on `(ℚ × ℚ) ⊗ (ℚ × ℚ)`, which tells tensors apart.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
def crossForm : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))

/-- The value of `crossForm` on a pure tensor.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §2,
Proposition 2, printed p. 571, pdf p. 3.
-/
@[simp] theorem crossForm_tmul (x y : ℚ × ℚ) : crossForm (x ⊗ₜ y) = x.1 * y.2 := by
  simp [crossForm]

end

end HalfTracePair
