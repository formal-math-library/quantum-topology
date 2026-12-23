import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SplitPairPoints

/-!
# On strict chains of semifree algebras the comparison is the strict functor of points

A chain of maps of semifree algebras gives a chain of functors to Kan complexes on polynomial
algebras, and the comparison with animated algebras takes the first to the second.

## Main definitions and results

* `DerivedGeometry.semifreePoints k`: the functor of points of semifree algebras.
* `DerivedGeometry.semifreePoints_homOfMap`: on maps of dg algebras it is `cyclePointsMap`.
* `DerivedGeometry.ofNerve_toPresheaves`: the comparison on chains.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory InfinityCat.FunctorNerve

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The functor of points of semifree algebras, to Kan complexes. -/
def semifreePoints : SemifreeObj k ⥤ ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) where
  obj X := cyclePoints X.1
  map {X Y} f :=
    { app := fun a => pointsHom f.1 (𝟙 a)
      naturality := fun a b g => by rfl }
  map_id X := by rfl
  map_comp f g := by rfl

variable {k}

/-- On a map of dg algebras it is the map of points. -/
theorem semifreePoints_homOfMap {X Y : SemifreeObj k} (ψ : X.1 ⟶ Y.1) :
    (semifreePoints k).map (homOfMap ψ) = cyclePointsMap ψ := by
  rfl

variable (k)

/-- The comparison of a chain of maps is the chain of functors of points. -/
theorem ofNerve_toPresheaves :
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toPresheaves k =
      nerveMap (semifreePoints k) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
  rw [kanPresheaves, ofFunctorNerve, ← curry_natural_right, ← curry_natural_left]
  refine (curry_natural_left _ (pairing k)).symm.trans ?_
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_))
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext l σ
  rfl

end SatakeTheory.RankOne.DerivedGeometry

end
