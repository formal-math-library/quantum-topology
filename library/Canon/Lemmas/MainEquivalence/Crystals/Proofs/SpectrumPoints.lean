import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointSheaves

/-!
# The points of an affine scheme

The points of an algebra are those of its spectrum, naturally in the algebra.

## Main results

* `SatakeTheory.MainEquivalence.isIso_deRhamMap_toSpec`: the de Rham prestacks are isomorphic.
* `SatakeTheory.MainEquivalence.deRhamMap_comp_toSpec`: naturality.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (schemeDeRham)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (R : CommAlgCat.{u} k)

/-- **The points of an algebra are those of its spectrum.** -/
theorem isIso_deRhamMap_toSpec : IsIso (deRhamMap (toSpec R)) :=
  inferInstanceAs (IsIso ((functorDeRham k).map (toSpectrumPoints R)))

variable {R} {S : CommAlgCat.{u} k}

/-- The points of algebras are natural. -/
theorem deRhamMap_comp_toSpec (φ : R ⟶ S) :
    deRhamMap (ofFunctorMap (coyoneda.map φ.op)) ≫ deRhamMap (toSpec R) =
      deRhamMap (toSpec S) ≫ (schemeDeRham k).map ((algSpec (.of k)).map φ.op) :=
  ((functorDeRham k).map_comp _ _).symm.trans
    ((congrArg (functorDeRham k).map (coyoneda_map_comp_toSpectrumPoints φ)).trans
      ((functorDeRham k).map_comp _ _))

end SatakeTheory.MainEquivalence

end
