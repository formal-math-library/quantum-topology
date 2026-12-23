import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.ForgetAdjoint
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# Restriction of tuples of representations, on complexes

Restricting a complex of comodules as a tuple with one position is restricting the complex.

## Main results

* `SatakeTheory.RankOne.fiberInclusion_comp_restrict`
* `SatakeTheory.RankOne.nerveMap_fiberInclusion_restrict`
* `SatakeTheory.RankOne.nerveMap_restrict_proj`
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.ComoduleTuple
  SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple

namespace SatakeTheory.RankOne

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] (w : H →ₐc[k] H')

/-- Restriction of a complex, as a tuple with one position. -/
theorem fiberInclusion_comp_restrict :
    (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ⋙ ComoduleTuple.restrict w =
      restrictPoint w ⋙ Functor.Fiber.fiberInclusion :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- Restriction of a complex before a map out of the nerve of the tuples. -/
theorem nerveMap_fiberInclusion_restrict {N : SSet.{u + 1}} (l : nerve (ComoduleTuple k H') ⟶ N) :
    (nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ≫
        nerveMap (ComoduleTuple.restrict w)) ≫ l =
      nerveMap (restrictPoint w) ≫
        nerveMap (Functor.Fiber.fiberInclusion : Point k H' ⥤ ComoduleTuple k H') ≫ l :=
  nerveMap_comp_comp_eq_of_square (fiberInclusion_comp_restrict w) l

/-- Restriction keeps the positions of a tuple. -/
theorem restrict_comp_toFinPtd : ComoduleTuple.restrict w ⋙ toFinPtd k H' = toFinPtd k H :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- Restriction of tuples lies over the finite sets of positions. -/
theorem nerveMap_restrict_proj :
    nerveMap (ComoduleTuple.restrict w) ≫ ComoduleTuple.proj k H' = ComoduleTuple.proj k H :=
  nerveMap_comp_eq_of_triangle (restrict_comp_toFinPtd w) (fun _ x => x) (fun _ _ => rfl)
    fun _ _ => rfl

end SatakeTheory.RankOne
