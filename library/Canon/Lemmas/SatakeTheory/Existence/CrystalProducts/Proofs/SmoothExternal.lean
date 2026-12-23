import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalDModule
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.SingleProducts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts

/-!
# External products on smooth separated schemes of finite type

The external products of complexes of D-modules for all pairs of smooth separated schemes of finite
type over a field of characteristic zero, and their values at D-modules in one degree.

## Main definitions

* `SatakeTheory.smoothExternal`, `SatakeTheory.smoothExternalDModule`: external products.
* `SatakeTheory.smoothExternalSingleIso`: complexes in one degree.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [h : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  (X Y : (smoothSeparatedFiniteType k).FullSubcategory)

/-- The external product of complexes of D-modules. -/
def smoothExternal : DerivedCategory (DModule X.obj) × DerivedCategory (DModule Y.obj) ⥤
    DerivedCategory (DModule (smoothProd X Y).obj) :=
  letI : HasDerivedCategory.{w} (DModule (X.obj ⨯ Y.obj)) := h (smoothProd X Y)
  derivedExternalDModule X.obj Y.obj

/-- The external product of D-modules, as a functor. -/
def smoothExternalDModule : DModule X.obj ⥤ DModule Y.obj ⥤ DModule (smoothProd X Y).obj :=
  externalDModuleFunctor X.obj Y.obj

/-- The external product of two D-modules in one degree. -/
def smoothExternalSingleIso {m n r : ℤ} (e : m + n = r) :
    (DerivedCategory.singleFunctor (DModule X.obj) m).prod
        (DerivedCategory.singleFunctor (DModule Y.obj) n) ⋙ smoothExternal X Y ≅
      Functor.uncurry.obj (smoothExternalDModule X Y) ⋙
        DerivedCategory.singleFunctor (DModule (smoothProd X Y).obj) r :=
  letI : HasDerivedCategory.{w} (DModule (X.obj ⨯ Y.obj)) := h (smoothProd X Y)
  derivedSinglePairsIso (externalDModuleFunctor X.obj Y.obj) _ e

end SatakeTheory

end
