/-
Elementary rules for extended mapping classes.
-/
import Canon.Surface.DehnNielsenBaer

/-!
# Rules for `Homeomorph.MappingClassGroup`

The outer action at the class of a homeomorphism is the outer class of the homeomorphism.
-/

namespace Homeomorph.MappingClassGroup

variable {X : Type*} [TopologicalSpace X]

/-- The value at the class of a homeomorphism is its outer class. -/
theorem toOuterMulAut_mk [PathConnectedSpace X] (x : X) (f : X ≃ₜ X) :
    toOuterMulAut x (mk f) = f.toOuterMulAut x :=
  rfl

end Homeomorph.MappingClassGroup
