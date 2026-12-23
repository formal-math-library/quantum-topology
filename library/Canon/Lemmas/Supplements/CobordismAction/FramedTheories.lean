import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.Supplements.CobordismAction.PictureSimplices

/-!
# The rotations act on framed theories

The cobordism hypothesis lets the orthogonal group `O(3)` act on the fully dualisable objects of a
symmetric monoidal (∞,3)-category: it identifies them with the framed field theories, by their
values at the point, and the group turns the framings of bordisms.  Here is the action of the
rotations.

## Main definitions

* `Supplements.framedTheories E`: the space of framed theories of dimension three.
* `Supplements.framedTheories.modObj`: the action of the rotations on it.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

variable (E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The space of framed field theories of dimension three with values in `E`. -/
def framedTheories : SSet.{0} :=
  (symmMonoidalFun (PBordFrGamma 3 3) E).core

/-- The rotations act on the framed theories, as the orthogonal group does, by turning the framings
of bordisms. -/
instance framedTheories.modObj : ModObj smallRotations (framedTheories E) :=
  letI : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
      (framedTheories E) := PBordFrGamma.symmMonoidalFunModObj 3 E
  Mod.scalarRestriction (extSing.map (Matrix.rotationGroup.inclusion 3 :
    C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))) (framedTheories E)

end Supplements

end
