import Canon.Lemmas.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ExactFactors
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.DModuleTensor
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.RestrictedBifunctor
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.PullbackTuples

/-!
# External products of quasi-coherent D-modules

On smooth schemes over a field of characteristic zero, external products of quasi-coherent D-modules
are quasi-coherent and exact in each variable, so they pass to derived categories.  On K-flat
complexes the external product is the tensor product of the inverse images along the projections.

## Main definitions and results

* `SatakeTheory.externalDModuleFunctor`, `SatakeTheory.derivedExternalDModule`: the external products.
* `SatakeTheory.nonempty_externalDModuleFunctor_iso`: K-flat complexes.
-/

universe w w' w'' u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsSatake
open ComplexShape (up)
open DerivedGeometry.SmoothCrystals (fromKFlat)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X Y : Over (Spec (CommRingCat.of k)))

instance additive_externalProduct : (externalProduct X Y).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun N =>
    ((externalProduct X Y).flip.obj N).map_add (f := f) (g := g))

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The external product of quasi-coherent D-modules. -/
def externalDModuleFunctor : DModule X ⥤ DModule Y ⥤ DModule (X ⨯ Y) :=
  restrictBifunctor (isQuasicoherentDModule X) (isQuasicoherentDModule Y) (F := externalProduct X Y)
    fun _ _ => isQuasicoherentDModule_externalProduct X Y

instance additive_externalDModuleFunctor : (externalDModuleFunctor X Y).Additive :=
  inferInstanceAs (restrictBifunctor _ _ _).Additive

instance additive_externalDModuleFunctor_obj (M : DModule X) :
    ((externalDModuleFunctor X Y).obj M).Additive :=
  inferInstanceAs ((restrictBifunctor _ _ _).obj M).Additive

/-- **External products of complexes of quasi-coherent D-modules**, on derived categories. -/
def derivedExternalDModule [HasDerivedCategory.{w} (DModule X)]
    [HasDerivedCategory.{w'} (DModule Y)] [HasDerivedCategory.{w''} (DModule (X ⨯ Y))] :
    DerivedCategory (DModule X) × DerivedCategory (DModule Y) ⥤ DerivedCategory (DModule (X ⨯ Y)) :=
  derivedPairs (externalDModuleFunctor X Y) (isInvertedBy_totalPairs_restrictBifunctor _)

/-- It is given by total complexes. -/
def derivedExternalDModuleFactors [HasDerivedCategory.{w} (DModule X)]
    [HasDerivedCategory.{w'} (DModule Y)] [HasDerivedCategory.{w''} (DModule (X ⨯ Y))] :
    DerivedCategory.Q.prod DerivedCategory.Q ⋙ derivedExternalDModule X Y ≅
      totalPairs (externalDModuleFunctor X Y) ⋙ DerivedCategory.Q :=
  derivedPairsFactors _ _

/-- **On K-flat complexes the external product is the tensor product of the inverse images** along
the projections. -/
theorem nonempty_externalDModuleFunctor_iso [Smooth (X ⨯ Y).hom]
    {m : (isKFlatDModuleComplex (X ⨯ Y)).FullSubcategory ×
      (isKFlatDModuleComplex (X ⨯ Y)).FullSubcategory ⥤
        (isKFlatDModuleComplex (X ⨯ Y)).FullSubcategory} (hm : IsTotalTensor m) :
    Nonempty (((transferKFlat (prod.fst : X ⨯ Y ⟶ X)).prod
        (transferKFlat (prod.snd : X ⨯ Y ⟶ Y)) ⋙ m) ⋙ fromKFlat (X ⨯ Y) ≅
      (fromKFlat X).prod (fromKFlat Y) ⋙ totalPairs (externalDModuleFunctor X Y)) :=
  nonempty_fromKFlat_iso_totalPairs (T := dModuleTensor (X ⨯ Y)) (F := externalProduct X Y) _
    (eqToIso (externalProduct_eq_comp Y).symm) (H₁ := transferComplex prod.fst) rfl _
    (H₂ := transferComplex prod.snd) rfl _ hm.nonempty_iso

end SatakeTheory

end
