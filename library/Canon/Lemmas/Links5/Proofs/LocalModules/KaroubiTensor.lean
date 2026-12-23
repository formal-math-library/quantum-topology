/-
The two tensor products on the idempotent completion of a monoidal category.
-/
import Canon.Lemmas.CategoryTheory.KaroubiMonoidalExtension
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Monoidal

/-!
# The two tensor products on an idempotent completion

`CategoryTheory.Idempotents.Karoubi.monoidalCategory` and `Canon.karoubiMonoidal` are the same
tensor product on the idempotent completion of a monoidal category: the identity functor is
monoidal from the one to the other, with identities as structure morphisms.  So the extension of
a monoidal functor to the completions is monoidal for the second structure on its target.

## Main definitions

* `Links5.karoubiIdMonoidal`: the identity functor as a monoidal functor.
* `Links5.karoubiExtensionMonoidal`: the extension of a monoidal functor.
-/

universe v u v' u'

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

namespace Links5

variable (D : Type u) [Category.{v} D] [MonoidalCategory D]

/-- The identity of the idempotent completion is monoidal from the one tensor product to the
other. -/
@[instance_reducible]
def karoubiIdMonoidal :
    @Functor.Monoidal (Karoubi D) _ Karoubi.monoidalCategory (Karoubi D) _
      (Canon.karoubiMonoidal D) (𝟭 (Karoubi D)) :=
  @Functor.CoreMonoidal.toMonoidal (Karoubi D) _ Karoubi.monoidalCategory (Karoubi D) _
    (Canon.karoubiMonoidal D) (𝟭 (Karoubi D))
    (@Functor.CoreMonoidal.mk (Karoubi D) _ Karoubi.monoidalCategory (Karoubi D) _
      (Canon.karoubiMonoidal D) (𝟭 (Karoubi D))
      (Iso.refl (@MonoidalCategoryStruct.tensorUnit (Karoubi D) _ (Canon.karoubiMonoidalStruct D)))
      (fun P Q => Iso.refl (@MonoidalCategoryStruct.tensorObj (Karoubi D) _
        (Canon.karoubiMonoidalStruct D) P Q))
      (fun {P P'} f Q => Karoubi.hom_ext _ _ <| by
        change (f.f ⊗ₘ Q.p) ≫ (P'.p ⊗ₘ Q.p) = (P.p ⊗ₘ Q.p) ≫ (f.f ⊗ₘ Q.p)
        simp)
      (fun {Q Q'} P f => Karoubi.hom_ext _ _ <| by
        change (P.p ⊗ₘ f.f) ≫ (P.p ⊗ₘ Q'.p) = (P.p ⊗ₘ Q.p) ≫ (P.p ⊗ₘ f.f)
        simp)
      (fun P Q R => Karoubi.hom_ext _ _ <| by
        change ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫
            (α_ P.X Q.X R.X).hom =
          (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom) ≫ (P.p ⊗ₘ (Q.p ⊗ₘ R.p)) ≫
            (P.p ⊗ₘ (Q.p ⊗ₘ R.p))
        simp)
      (fun P => Karoubi.hom_ext _ _ <| by
        change (λ_ P.X).hom ≫ P.p = (𝟙 (𝟙_ D) ⊗ₘ P.p) ≫ (𝟙 (𝟙_ D) ⊗ₘ P.p) ≫
          (𝟙_ D ◁ P.p) ≫ (λ_ P.X).hom
        simp)
      (fun P => Karoubi.hom_ext _ _ <| by
        change (ρ_ P.X).hom ≫ P.p = (P.p ⊗ₘ 𝟙 (𝟙_ D)) ≫ (P.p ⊗ₘ 𝟙 (𝟙_ D)) ≫
          (P.p ▷ 𝟙_ D) ≫ (ρ_ P.X).hom
        simp))

variable {D} {C : Type u'} [Category.{v'} C] [MonoidalCategory C] (G : C ⥤ D) [G.Monoidal]

/-- The extension of a monoidal functor to the idempotent completions is monoidal, for the one
tensor product on the source and the other on the target. -/
@[instance_reducible]
def karoubiExtensionMonoidal :
    @Functor.Monoidal (Karoubi C) _ Karoubi.monoidalCategory (Karoubi D) _
      (Canon.karoubiMonoidal D) ((functorExtension₂ C D).obj G) :=
  @Functor.Monoidal.instComp (Karoubi C) _ Karoubi.monoidalCategory (Karoubi D) _
    Karoubi.monoidalCategory (Karoubi D) _ (Canon.karoubiMonoidal D)
      ((functorExtension₂ C D).obj G) (𝟭 (Karoubi D)) (Karoubi.functorExtensionMonoidal G)
        (karoubiIdMonoidal D)

end Links5
