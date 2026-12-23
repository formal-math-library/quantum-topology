import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# The elements of a von Neumann algebra as a complex vector space

The addition and the complex multiples of the elements of a von Neumann algebra, under names of
their own. Both are found by instance search too; as local instances they keep the terms of linear
maps between such algebras short.

## Main definitions

* `VonNeumannAlgebra.elementsAddCommMonoid`: the addition.
* `VonNeumannAlgebra.elementsModule`: the complex multiples.
-/

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)

/-- The addition of the elements of a von Neumann algebra. -/
@[reducible]
noncomputable def elementsAddCommMonoid : AddCommMonoid M.toStarSubalgebra :=
  inferInstance

attribute [local instance] elementsAddCommMonoid in
/-- The complex multiples of the elements of a von Neumann algebra. -/
@[reducible]
noncomputable def elementsModule : Module ℂ M.toStarSubalgebra :=
  inferInstance

end VonNeumannAlgebra
