import Canon.Lemmas.SatakeTheory.Tori.Orbit.Operators

/-!
# Operators with at most one colour

The operators without scalar colours that have at most one colour suffice to compare the values of
one colour on a module with other modules.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsOneColour`: the operators, with `oneColourToHecke` to all operators.
-/

noncomputable section

universe w

open CategoryTheory LanglandsStatement

namespace SatakeTheory.CoarseFunctor

/-- An operator has at most one colour. -/
def IsOneColour : ObjectProperty PlainOperator.{w} :=
  fun Y => Y.points.index.card ≤ 1

/-- The operators with at most one colour among those of Hecke actions. -/
abbrev oneColourToHecke : IsOneColour.{w}.FullSubcategory ⥤ HeckeActionOperad.{w} :=
  IsOneColour.ι ⋙ PlainOperator.toHecke

end SatakeTheory.CoarseFunctor

end
