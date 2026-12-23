/-
The duals of a linear ribbon category.
-/
import Canon.Lemmas.TensorCat.RibbonDualChoice
import Canon.TensorCat.LinearRibbonCat

/-!
# The duals of a linear ribbon category

A linear ribbon category records a right dual for each object.  Its ribbon structures are the same
for every other choice of duals.

## Main results

* `TensorCat.LinearRibbonCat.isRibbon_iff`
-/

universe v w u

namespace TensorCat.LinearRibbonCat

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] (C : LinearRibbonCat.{v, w} k)

/-- **The recorded duals do not matter**: an automorphism of the identity functor of a linear ribbon
category is a ribbon structure with the recorded duals exactly when it is one with any others. -/
theorem isRibbon_iff (θ : 𝟭 C.Obj ≅ 𝟭 C.Obj) (r : RightRigidCategory C.Obj) :
    @IsRibbon C.Obj _ _ _ C.rightRigid θ ↔ @IsRibbon C.Obj _ _ _ r θ :=
  isRibbon_congr_rightRigid C.rightRigid r θ

end TensorCat.LinearRibbonCat
