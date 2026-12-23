import Canon.Lemmas.MicrolocalSheaf.Derived.Plus

/-!
# Right derived functors are additive

The right derived functor of an additive functor, on bounded below derived categories, is additive.
-/

noncomputable section

namespace CategoryTheory.Functor

instance {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] : F.mapHomotopyCategoryPlus.Additive where
  map_add := ObjectProperty.hom_ext _ (F.mapHomotopyCategory (ComplexShape.up ℤ)).map_add

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

instance : (DerivedCategory.Plus.Qh (C := C)).Additive where
  map_add := ObjectProperty.hom_ext _ DerivedCategory.Qh.map_add

instance : (DerivedCategory.Plus.modelFunctor C).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance (F : C ⥤ D) [F.Additive] [EnoughInjectives C] : F.rightDerivedFunctorPlus.Additive :=
  have : (DerivedCategory.Plus.modelFunctor C ⋙ F.rightDerivedFunctorPlus).Additive :=
    additive_of_iso F.rightDerivedModelIso.symm
  additive_of_full_essSurj_comp (DerivedCategory.Plus.modelFunctor C) _

end CategoryTheory.Functor
