import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.UntwistProduct

/-!
# Half-twisted crystals with a parameter are stable

Half-twisted crystals on the product of a prestack with another one, twisted along the first factor,
form a stable infinity-category with small colimits.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `SatakeTheory.CoarseFunctor.isStableCategory_halfTwistedProd`
* `SatakeTheory.CoarseFunctor.isCocomplete_halfTwistedProd`
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat InfinityFoundations DerivedGeometry LanglandsStatement

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- Half-twisted crystals with a parameter form a stable infinity-category. -/
theorem isStableCategory_halfTwistedProd :
    IsStableCategory (halfTwistedProd L T : SSet.{u + 1}) :=
  have := Tori.isIso_halfTwistedProdTo L T
  isStableCategory_of_iso (asIso (Tori.halfTwistedProdTo L T)).symm
    (isStableCategory_halfTwisted (Tori.prodLine L T))

/-- Half-twisted crystals with a parameter have small colimits. -/
theorem isCocomplete_halfTwistedProd :
    IsCocomplete.{u} (halfTwistedProd L T : SSet.{u + 1}) :=
  have := Tori.isIso_halfTwistedProdTo L T
  have := (isStableCategory_halfTwistedProd L T).quasicategory
  have := (isStableCategory_halfTwisted (Tori.prodLine L T)).quasicategory
  FurtherTheory.hasSmallColimits_of_isEquivalence
    (isEquivalence_of_isIso (inv (Tori.halfTwistedProdTo L T)))
      (isCocomplete_halfTwisted (Tori.prodLine L T))

end SatakeTheory.CoarseFunctor

end
