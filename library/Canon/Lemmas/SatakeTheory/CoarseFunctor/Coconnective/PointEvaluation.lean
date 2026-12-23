import Canon.DerivedGeometry.PointPrestack
import Canon.LanglandsStatement.LocalSystem

/-!
# The value of a local system at a point

A point `x` of the de Rham prestack `X_dR` gives the restriction of maps `X_dR ⟶ W` to `x`.

## Main definitions

* `SatakeTheory.CoarseFunctor.evaluationAt x W`: the map `Maps(X_dR, W) ⟶ W`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The value of maps out of `X_dR` at the point `x`: the universal map at the section `x`. -/
def evaluationAt (x : point k ⟶ schemeDeRham X) (W : Prestack k) : localSystems X W ⟶ W :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (𝟙 _) ((localSystems X W).obj.hom ≫ x.hom.left)
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w x.hom)).trans (Category.comp_id _))).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w x.hom)).trans (Category.comp_id _)))) ≫ universalLocalSystem X W)

end SatakeTheory.CoarseFunctor

end
