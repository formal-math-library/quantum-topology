import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ScalarRestriction

/-!
# Restriction and coextension of scalars for sheaves

Let `O` be an algebra over `A`. The restriction of scalars for sheaves of modules is exact, and the
coextension of scalars is right adjoint to it. The sheaf of the maps from a restriction of scalars
to a complex `L` comes from the maps to the value at `L` of the derived right adjoint.

## Main definitions

* `WebsterWilliamson.restrictSheafScalars`: the restriction of scalars.
* `WebsterWilliamson.coextendSheafScalars`: the coextension of scalars.
* `WebsterWilliamson.sheafMapsScalarIso`: the sheaves of maps.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {A O : Type} [CommRing A] [CommRing O] [Algebra A O]

variable (A O) in
/-- The restriction of scalars for sheaves of modules. -/
abbrev restrictSheafScalars : Sheaf J (ModuleCat.{0} O) ⥤ Sheaf J (ModuleCat.{0} A) :=
  sheafCompose J (ModuleCat.restrictScalars.{0} (algebraMap A O))

variable (A O) in
/-- The coextension of scalars for sheaves of modules. -/
abbrev coextendSheafScalars : Sheaf J (ModuleCat.{0} A) ⥤ Sheaf J (ModuleCat.{0} O) :=
  sheafCompose J (ModuleCat.coextendScalars.{0, 0, 0} (algebraMap A O))

instance : (restrictSheafScalars J A O).Additive where

variable (A O) in
/-- The coextension of scalars is right adjoint to the restriction of scalars. -/
def restrictCoextendSheafAdj : restrictSheafScalars J A O ⊣ coextendSheafScalars J A O :=
  sheafComposeAdjunction J (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O))

instance : (coextendSheafScalars J A O).Additive :=
  (restrictCoextendSheafAdj J A O).right_adjoint_additive

instance : PreservesFiniteColimits (restrictSheafScalars J A O) :=
  have := (restrictCoextendSheafAdj J A O).leftAdjoint_preservesColimits
  inferInstance

/-- The sheaf of the maps from a restriction of scalars to `L`. -/
def sheafMapsScalarIso [EssentiallySmall.{0} C] [HasDerivedCategory (Sheaf J (ModuleCat.{0} A))]
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} O))]
    [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} A)))]
    [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} O)))]
    {T : Sheaf J (ModuleCat.{0} A) ⥤ Sheaf J (ModuleCat.{0} O)} [T.Additive]
    (adj : restrictSheafScalars J A O ⊣ T) (L : Plus (Sheaf J (ModuleCat.{0} A))) :
    (restrictSheafScalars J A O).mapDerivedPlus.op ⋙ (sheafMaps J A).obj L ≅
      (sheafMaps J O).obj (T.rightDerivedFunctorPlus.obj L) ⋙ restrictSheafScalars J A O :=
  mapsSheafRestrictIso J adj.derivedPlus
    (fun K a ↦ (map_smul_mapDerivedPlus (fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext
      fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))) (𝟙 K)).trans
      (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    (derivedFamilySquareIso (restrictionScalarIso A O J)
      (restrictionScalarIso_naturality J)) L

end WebsterWilliamson
