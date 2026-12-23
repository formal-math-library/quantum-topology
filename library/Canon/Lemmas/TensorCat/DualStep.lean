/-
Twist scalars along a morphism `A ⊗ X ⟶ B` and along its companion on the duals.
-/
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Simple
import Mathlib.Tactic.Ring

/-!
# A step and the dual step

A nonzero morphism `A ⊗ X ⟶ B` of a rigid braided category gives a nonzero morphism
`Bᘁ ⊗ X ⟶ Aᘁ`.  If the category is ribbon, the twists of `A`, `B` and `X` are scalars, and the
double braidings act on the two morphisms by `a` and `a'`, then `a * a' * τ ^ 2 = 1` for the
twist `τ` of `X`, as the twist of a dual is the twist of the object.

## Main results

* `TensorCat.exists_ne_zero_dual_step`: the morphism between the duals.
* `TensorCat.twist_app_rightDual_of_scalar`: the twist of the dual of an object with scalar twist.
* `TensorCat.mul_mul_sq_twist_eq_one`: the relation of the scalars.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] [RightRigidCategory C]

/-- A nonzero morphism `A ⊗ X ⟶ B` gives a nonzero morphism `Bᘁ ⊗ X ⟶ Aᘁ`. -/
theorem exists_ne_zero_dual_step {A B X : C} (f : A ⊗ X ⟶ B) (hf : f ≠ 0) :
    ∃ g : (Bᘁ : C) ⊗ X ⟶ (Aᘁ : C), g ≠ 0 := by
  let e₁ := tensorLeftHomEquiv (X ⊗ A) B (Bᘁ) (𝟙_ C)
  let e₂ := tensorRightHomEquiv ((Bᘁ : C) ⊗ X) A (Aᘁ) (𝟙_ C)
  refine ⟨e₂ ((α_ _ _ _).hom ≫ e₁.symm (((β_ X A).hom ≫ f) ≫ (ρ_ B).inv)) ≫ (λ_ _).hom,
    fun h => hf ?_⟩
  have h1 : e₂ ((α_ _ _ _).hom ≫ e₁.symm (((β_ X A).hom ≫ f) ≫ (ρ_ B).inv)) = e₂ 0 := by
    rw [← cancel_mono (λ_ (Aᘁ : C)).hom, h]
    simp [e₂, tensorRightHomEquiv]
  have h2 := e₂.injective h1
  have h3 : e₁.symm (((β_ X A).hom ≫ f) ≫ (ρ_ B).inv) = e₁.symm 0 := by
    rw [← cancel_epi (α_ (Bᘁ : C) X A).hom, h2]
    simp [e₁, tensorLeftHomEquiv]
  have h4 := e₁.symm.injective h3
  rw [← cancel_epi (β_ X A).hom, ← cancel_mono (ρ_ B).inv, h4]
  simp

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

/-- In a ribbon category the dual of an object with twist `a` has twist `a`. -/
theorem twist_app_rightDual_of_scalar {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {a : k} {A : C}
    (h : θ.hom.app A = a • 𝟙 A) : θ.hom.app (Aᘁ : C) = a • 𝟙 (Aᘁ : C) := by
  rw [← hθ.2 A]
  change rightAdjointMate (θ.hom.app A) = _
  rw [h]
  exact rightAdjointMate_smul_id k a A

omit [RightRigidCategory C] in
/-- Along a nonzero morphism `A ⊗ X ⟶ B` with double braiding `a` the twists multiply. -/
theorem twist_scalar_mul_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {A B X : C} {α b τ a : k}
    (hA : θ.hom.app A = α • 𝟙 A) (hB : θ.hom.app B = b • 𝟙 B) (hX : θ.hom.app X = τ • 𝟙 X)
    {f : A ⊗ X ⟶ B} (hf : f ≠ 0)
    (hM : (β_ A X).hom ≫ (β_ X A).hom ≫ f = a • f) : α * τ * a = b := by
  have hn := θ.hom.naturality f
  simp only [Functor.id_obj, Functor.id_map] at hn
  rw [hθ, hA, hX, hB, Linear.comp_smul, Category.comp_id, tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    whiskerLeft_id, Linear.smul_comp, Category.id_comp, smul_smul, Category.assoc,
    Category.assoc, Linear.smul_comp] at hn
  erw [Category.id_comp, Linear.comp_smul, Linear.comp_smul, hM, smul_smul] at hn
  have h0 : (α * τ * a - b) • f = 0 := by rw [sub_smul, ← hn, sub_self]
  by_contra hne
  apply hf
  rw [← one_smul k f, ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h0, smul_zero]

/-- **The scalars of a step and of the dual step.** -/
theorem mul_mul_sq_twist_eq_one {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {A B X : C} {α b τ a a' : k}
    (hA : θ.hom.app A = α • 𝟙 A) (hB : θ.hom.app B = b • 𝟙 B) (hX : θ.hom.app X = τ • 𝟙 X)
    {f : A ⊗ X ⟶ B} (hf : f ≠ 0) (hM : (β_ A X).hom ≫ (β_ X A).hom ≫ f = a • f)
    {g : (Bᘁ : C) ⊗ X ⟶ (Aᘁ : C)} (hg : g ≠ 0)
    (hM' : (β_ (Bᘁ : C) X).hom ≫ (β_ X (Bᘁ : C)).hom ≫ g = a' • g) :
    a * a' * τ ^ 2 = 1 := by
  have h1 := twist_scalar_mul_eq hθ.1 hA hB hX hf hM
  have h2 := twist_scalar_mul_eq hθ.1 (twist_app_rightDual_of_scalar hθ hB)
    (twist_app_rightDual_of_scalar hθ hA) hX hg hM'
  have hb : b ≠ 0 := by
    intro h
    apply hf
    have : 𝟙 B = 0 := (θ.app B).hom_inv_id.symm.trans (by
      rw [Iso.app_hom, hB, h, zero_smul]
      exact zero_comp)
    rw [← Category.comp_id f, this, comp_zero]
  apply mul_left_cancel₀ hb
  calc b * (a * a' * τ ^ 2) = b * τ * a' * (τ * a) := by ring
    _ = b * 1 := by rw [h2, ← h1]; ring

end TensorCat
