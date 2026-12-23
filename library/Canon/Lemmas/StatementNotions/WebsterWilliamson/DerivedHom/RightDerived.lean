import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.FamilyHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.SheafHomology

/-!
# The right derived functor of the complex of the sheaves of maps

The complex `Hom(K, L)` of the sheaves of maps between two complexes of sheaves has a right derived
functor `RHom(K, L)` in both variables, for complexes that are bounded below. The sheaves
`Ext^j(K, L)` are its cohomology sheaves, naturally in `K` and `L`.

## Main definitions and results

* `WebsterWilliamson.hasRightDerivedFunctor_homFunctor`: the right derived functor exists.
* `WebsterWilliamson.extHomology`: the map from the cohomology sheaves of `Hom(K, L)` to
  `Ext^j(K, L)`.
* `WebsterWilliamson.exists_homology_extSheaf_iso`: the sheaves `Ext^j(K, L)` are the cohomology
  sheaves of every right derived functor.
-/

open CategoryTheory Functor Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]

instance hasRightDerivedFunctor_homFunctor :
    ((CochainComplex.Plus.ι (Sheaf J (ModuleCat.{0} R))).op.prod (CochainComplex.Plus.ι _) ⋙
      homFunctor J R ⋙ Q).HasRightDerivedFunctor (quasiIsoPairs _) :=
  hasRightDerivedFunctor_sheafMaps (sheafificationAdjunction J _) (homFunctorIso J R)

variable (J R) in
/-- The sheaves `Ext^j(K, L)` are the sheaves of maps for the restriction to the objects. -/
def extSheafIso (j : ℤ) : (shiftFunctor (Plus (Sheaf J (ModuleCat.{0} R))) j ⋙
      mapsPresheaf R (derivedFamily (extendedRestriction J R)) ⋙
        (whiskeringRight _ _ _).obj (presheafToSheaf J (ModuleCat.{0} R))).flip ≅ extSheaf J R j :=
  Iso.refl _

variable (J R) in
/-- The map from the cohomology sheaves of `Hom(K, L)` to the sheaves `Ext^j(K, L)`. It sends the
class of a cocycle to the map that it defines in the derived category. -/
def extHomology (j : ℤ) :
    ((CochainComplex.Plus.ι (Sheaf J (ModuleCat.{0} R))).op.prod (CochainComplex.Plus.ι _) ⋙
      homFunctor J R ⋙ Q) ⋙ DerivedCategory.homologyFunctor _ j ⟶
        derivedPairs _ ⋙ uncurry.obj (extSheaf J R j) :=
  sheafHomology (sheafificationAdjunction J _) (homFunctorIso J R) (extSheafIso J R) j

/-- The sheaves `Ext^j(K, L)` are the cohomology sheaves of the right derived functor of the complex
`Hom(K, L)` of the sheaves of maps, naturally in `K` and `L`. -/
theorem exists_homology_extSheaf_iso
    {RF : (Plus (Sheaf J (ModuleCat.{0} R)))ᵒᵖ × Plus (Sheaf J (ModuleCat.{0} R)) ⥤
      DerivedCategory (Sheaf J (ModuleCat.{0} R))}
    (α : (CochainComplex.Plus.ι (Sheaf J (ModuleCat.{0} R))).op.prod (CochainComplex.Plus.ι _) ⋙
      homFunctor J R ⋙ Q ⟶ derivedPairs _ ⋙ RF)
    [RF.IsRightDerivedFunctor α (quasiIsoPairs _)] (j : ℤ) :
    ∃ e : RF ⋙ DerivedCategory.homologyFunctor _ j ≅ uncurry.obj (extSheaf J R j),
      whiskerRight α _ ≫ whiskerLeft (derivedPairs _) e.hom = extHomology J R j :=
  exists_homology_sheafMaps_iso (sheafificationAdjunction J _) (homFunctorIso J R)
    (extSheafIso J R) α j

end WebsterWilliamson
