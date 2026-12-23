/-
The object of the Drinfeld centre of a bulk excitation, in the proof and in the library.
-/
import Canon.Published3.StringNet.CenterObject

/-!
# The object of the centre of a bulk excitation

A universal state of an excitation in the bulk gives an object of the Drinfeld centre.  The proof
that every excitation comes from the centre chooses the half-braiding, one crossing at a time, and
the library takes the only half-braiding that turns a string around the state from the left into one
from the right.  The two objects are equal.

## Main results

* `Published3.Links.centerObject_eq`: the objects agree.
-/

namespace Published3.Links

open CategoryTheory MonoidalCategory TensorCat StringNet

universe w v u

attribute [local instance] twoSidedLeftAction

/-- The object of the Drinfeld centre that the library gives to a universal state is the object of
the proof. -/
theorem centerObject_eq {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] {E : BoundaryExcitation k (C × Cᴹᵒᵖ) C}
    (S : BulkFusion.State E) : centerObject S.bijective = S.centerObj :=
  congrArg (DrinfeldCenter.mk S.label) ((existsUnique_halfBraiding S.bijective).unique
    (existsUnique_halfBraiding S.bijective).choose_spec.1 S.mapLeft_crossing)

end Published3.Links
