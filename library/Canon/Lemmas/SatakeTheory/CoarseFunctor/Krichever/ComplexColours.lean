import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.OperatorCategory
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.RestrictionFunctor
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# The monoidal category of complexes of representations

Complexes of representations of an affine group are a monoidal category, and restriction along a map
of groups is a monoidal functor.

## Main definitions

* `SatakeTheory.CoarseFunctor.ComplexColours`: the monoidal category.
* `SatakeTheory.CoarseFunctor.restrictColours`: restriction.
* `SatakeTheory.CoarseFunctor.forgetColours`: the underlying complexes of vector spaces.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ComoduleTuple InfinityCat InfinityCat.Operators

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H']

variable (k H) in
/-- The monoidal category of complexes of representations. -/
abbrev ComplexColours :=
  Colours (isOperatorCategory_toFinPtd k H)

/-- Restriction along a map of groups, as a map of categories of operators. -/
def restrictOperators (h : H →ₐc[k] H') : OperatorMap (toFinPtd k H) (toFinPtd k H') where
  functor := ComoduleTuple.restrict h
  over_eq := rfl
  preservesUniversal f hf :=
    have := hf.isStronglyCocartesian (IsHomLift.map _ f)
    isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_restrict_map h f)

/-- **Restriction** along a map of groups. -/
abbrev restrictColours (h : H →ₐc[k] H') : ComplexColours k H ⥤ ComplexColours k H' :=
  colourFunctor (isOperatorCategory_toFinPtd k H) (isOperatorCategory_toFinPtd k H')
    (restrictOperators h)

variable (k H) in
/-- The underlying complexes of vector spaces. -/
abbrev forgetColours : ComplexColours k H ⥤ ComplexColours k k :=
  restrictColours (Bialgebra.counitBialgHom k H)

end SatakeTheory.CoarseFunctor

end
