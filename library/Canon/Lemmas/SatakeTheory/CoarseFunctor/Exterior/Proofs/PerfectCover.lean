import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus

/-!
# Perfect covers

A perfect cover of a prestack `T` is a map from a perfect stack `Y` along which pullback of
quasi-coherent sheaves detects isomorphisms and has left adjoints that commute with base change.
The main example is the map from a power of a smooth projective curve to its de Rham prestack.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsPerfectCover`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor

/-- A map from a perfect stack along which pullback of sheaves has left adjoints, kept by base
change, and is conservative. -/
structure IsPerfectCover {k : Type u} [Field k] [CharZero k] {Y T : Prestack k} (q : Y ⟶ T) :
    Prop where
  isPerfectArtinStack : IsPerfectArtinStack Y
  isUniversallyLeftAdjointable : IsUniversallyLeftAdjointable q
  leftFibrations : SSet.leftFibrations q.hom.left
  reflectsIsomorphisms : (sheafPullback q).ReflectsIsomorphisms

end SatakeTheory.CoarseFunctor
