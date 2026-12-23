/-
The reversed monoidal structure of a monoidal category, on the same category.
-/
import Canon.PrTensor.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The reversed monoidal structure

A monoidal category has a second monoidal structure on the same objects and morphisms, with
the tensor product taken in the other order. Mathlib has it on a copy of the category, the
monoidal opposite; here it is kept on the category itself, so that every other structure of
the category is untouched.

* `PrTensorLemmas.reverseMonoidal C`: the reversed monoidal structure.
* `PrTensorLemmas.mopFunctorMonoidal C`: for the reversed structure, the functor to the
  monoidal opposite that is the identity on objects and on morphisms is monoidal.
* `PrTensorLemmas.isPrTensor_reverseMonoidal`: the reversed structure of a tensor category
  in the presentable setting is again one.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The reversed monoidal structure of a monoidal category: the tensor product `x ⊗ y` is
replaced by `y ⊗ x`, the associator by its inverse, and the two unitors are exchanged. -/
@[reducible]
def reverseMonoidal : MonoidalCategory C where
  tensorObj X Y := Y ⊗ X
  whiskerLeft X _ _ f := f ▷ X
  whiskerRight f X := X ◁ f
  tensorHom f g := g ⊗ₘ f
  tensorHom_def _ _ := tensorHom_def' _ _
  tensorHom_comp_tensorHom _ _ _ _ := by simp
  tensorUnit := 𝟙_ C
  associator X Y Z := (α_ Z Y X).symm
  leftUnitor X := ρ_ X
  rightUnitor X := λ_ X
  associator_naturality f g h := by simp
  leftUnitor_naturality f := by simp
  rightUnitor_naturality f := by simp
  triangle X Y := by dsimp; monoidal_coherence
  pentagon W X Y Z := by dsimp; monoidal_coherence

/-- For the reversed monoidal structure, the functor to the monoidal opposite that is the
identity on objects and on morphisms is monoidal, with identities as structure morphisms. -/
@[instance_reducible]
def mopFunctorMonoidal : @Functor.Monoidal C _ (reverseMonoidal C) Cᴹᵒᵖ _ _ (mopFunctor C) :=
  @Functor.CoreMonoidal.toMonoidal C _ (reverseMonoidal C) Cᴹᵒᵖ _ _ (mopFunctor C)
    (@Functor.CoreMonoidal.mk C _ (reverseMonoidal C) Cᴹᵒᵖ _ _ (mopFunctor C) (Iso.refl _)
      (fun _ _ => Iso.refl _)
      (fun f Z => by
        refine (Category.comp_id _).trans ((Category.id_comp _).symm.trans ?_)
        rfl)
      (fun Z f => by
        refine (Category.comp_id _).trans ((Category.id_comp _).symm.trans ?_)
        rfl)
      (fun X Y Z => by
        apply Quiver.Hom.unmop_inj
        change Z ◁ 𝟙 (Y ⊗ X) ≫ 𝟙 (Z ⊗ (Y ⊗ X)) ≫ (α_ Z Y X).inv =
          (α_ Z Y X).inv ≫ 𝟙 (Z ⊗ Y) ▷ X ≫ 𝟙 ((Z ⊗ Y) ⊗ X)
        simp)
      (fun X => by
        apply Quiver.Hom.unmop_inj
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
        simp)
      (fun X => by
        apply Quiver.Hom.unmop_inj
        change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
        simp))

end

/-- The reversed monoidal structure of a tensor category in the presentable setting is again
one: tensoring on the left for the reversed structure is tensoring on the right. -/
theorem isPrTensor_reverseMonoidal (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] (h : PrTensor.IsPrTensor k A) :
    @PrTensor.IsPrTensor k _ A _ _ _ (reverseMonoidal A) := by
  have h₁ := h.monoidalPreadditiveB
  have h₂ := h.monoidalLinear
  have h₃ : @MonoidalPreadditive A _ _ (reverseMonoidal A) :=
    @MonoidalPreadditive.mk A _ _ (reverseMonoidal A)
      (fun {X Y Z} => MonoidalPreadditive.zero_whiskerRight (X := X) (Y := Y) (Z := Z))
      (fun {X Y Z} => MonoidalPreadditive.whiskerLeft_zero (X := X) (Y := Y) (Z := Z))
      (fun {X Y Z} f g => MonoidalPreadditive.add_whiskerRight (X := X) f g)
      (fun {X Y Z} f g => MonoidalPreadditive.whiskerLeft_add (X := X) f g)
  exact @PrTensor.IsPrTensor.mk k _ A _ _ _ (reverseMonoidal A) h.locallyPresentable h₃
    (@MonoidalLinear.mk k _ A _ _ _ (reverseMonoidal A) h₃
      (fun X {Y Z} r f => MonoidalLinear.smul_whiskerRight r f X)
      (fun r {Y Z} f X => MonoidalLinear.whiskerLeft_smul X r f))
    (fun x => h.preservesColimits_tensorRight x)
    (fun x => h.preservesColimits_tensorLeft x)

end PrTensorLemmas
