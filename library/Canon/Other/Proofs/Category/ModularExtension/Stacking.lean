import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Modular.DeligneProduct
import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Retract

/-!
# Stacking of minimal modular extensions

Condensing an object `φ` with `φ ⊗ φ ≅ 𝟙` and trivial self-braiding passes to the local modules
over the algebra `𝟙 ⊞ φ`. Stacking a minimal modular extension of `B` with one of super vector
spaces condenses the product of the two fermions in their Deligne product.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v v' v₁ v₂ u u' u₁ u₂

section Condensation

variable (k : Type w) [Field k] {Q : Type u₁} [Category.{v₁} Q] [Abelian Q] [Linear k Q]
  [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q] [RigidCategory Q]
  [BraidedCategory Q]
  {P : Type u₂} [Category.{v₂} P] [Abelian P] [Linear k P]
  [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] [RigidCategory P]
  [BraidedCategory P]

/-- For braided fusion categories `Q` and `P` and an object `φ` of `Q` with `φ ⊗ φ ≅ 𝟙`, a linear
braided functor `F` from the centralizer of `φ` exhibits `P` as the category of local modules over
the algebra `𝟙 ⊞ φ`: its image generates `P` under retracts, and it has a right adjoint taking the
unit to `𝟙 ⊞ φ`. -/
def IsCondensation [IsFusionCategory k Q] [IsFusionCategory k P] (φ : Q)
    (F : (centralizer (ObjectProperty.singleton φ)).FullSubcategory ⥤ P) [F.Braided] [F.Additive]
    [F.Linear k] : Prop :=
  Nonempty (φ ⊗ φ ≅ 𝟙_ Q) ∧ (∀ Y : P, ∃ X, Nonempty (Retract Y (F.obj X))) ∧
    ∃ R : P ⥤ (centralizer (ObjectProperty.singleton φ)).FullSubcategory,
      Nonempty (F ⊣ R) ∧ Nonempty ((R.obj (𝟙_ P)).obj ≅ 𝟙_ Q ⊞ φ)

end Condensation

section FirstFactor

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory D]

/-- The inclusion `X ↦ (X, 𝟙)` of the first factor in a product of monoidal categories. -/
def firstFactor : C ⥤ C × D :=
  (𝟭 C).prod' ((Functor.const C).obj (𝟙_ D))

instance : (firstFactor C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.prod (Iso.refl (X ⊗ Y)) (λ_ (𝟙_ D))
      μIso_hom_natural_left _ _ := by ext <;> simp [firstFactor]
      μIso_hom_natural_right _ _ := by ext <;> simp [firstFactor]
      associativity _ _ _ := by ext <;> simp [firstFactor, unitors_equal]
      left_unitality _ := by ext <;> simp [firstFactor, unitors_equal]
      right_unitality _ := by ext <;> simp [firstFactor, unitors_equal] }

end FirstFactor

namespace MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The action of minimal modular extensions of super vector spaces on those of a category with
that Müger centre: `P` is obtained by stacking `M` with `N` when, for the transparent fermions `f`
of `B` and `g` of the super vector spaces `E`, the carrier of `P` is the category of local modules
over `𝟙 ⊞ (f ⊠ g)` in a Deligne product of the carriers of `M` and `N`, the embedding of `B` being,
monoidally, `X ↦ X ⊠ 𝟙` followed by condensation. For `B = E` this is the product in the group of
extensions of super vector spaces.


-/
def IsStacking (M : MinimalModularExtension B) (N : MinimalModularExtension E)
    (P : MinimalModularExtension B) : Prop :=
  letI := M.ribbon
  letI := N.ribbon
  HasSuperVectorMuegerCentre B ∧ IsSuperVectorCategory E ∧
  ∃ (f : B) (g : E), IsFermion f ∧ muegerCentre B f ∧ IsFermion g ∧ muegerCentre E g ∧
    ∃ (Q : Type u) (_ : Category.{v} Q) (_ : Abelian Q) (_ : Linear ℂ Q) (_ : MonoidalCategory Q)
      (_ : MonoidalPreadditive Q) (_ : MonoidalLinear ℂ Q) (_ : RigidCategory Q)
      (_ : IsFusionCategory ℂ Q) (_ : BraidedCategory Q) (_ : RibbonCategory Q)
      (G : M.carrier × N.carrier ⥤ Q) (_ : G.Monoidal),
      IsRibbonDeligneProduct ℂ G ∧
      ∃ (F : (centralizer (ObjectProperty.singleton
            (G.obj (M.incl.obj f, N.incl.obj g)))).FullSubcategory ⥤ P.carrier)
        (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ),
        IsCondensation ℂ _ F ∧
        ∃ (J : B ⥤ (centralizer (ObjectProperty.singleton
              (G.obj (M.incl.obj f, N.incl.obj g)))).FullSubcategory) (_ : J.Monoidal)
          (i : J ⋙ (centralizer _).ι ≅ M.incl ⋙ firstFactor M.carrier N.carrier ⋙ G)
          (j : J ⋙ F ≅ P.incl),
          NatTrans.IsMonoidal i.hom ∧ NatTrans.IsMonoidal j.hom

end MinimalModularExtension

end Canon
