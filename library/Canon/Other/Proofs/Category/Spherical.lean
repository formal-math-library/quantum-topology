import Canon.Other.Proofs.Category.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Additive spherical categories

The standing setting of Barrett and Westbury: a spherical category which is linear over a field,
has finite-dimensional spaces of morphisms, and whose ground field is the endomorphism ring of the
unit object; and the non-degeneracy of its trace pairing.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]

/-- An additive spherical category: a spherical category with bilinear composition and tensor
product over the field `k`, in which every space of morphisms is finite dimensional and
`c ↦ c • 𝟙` identifies `k` with the endomorphism ring of the unit object.


-/
class IsAdditiveSpherical [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsSpherical C where
  /-- Every space of morphisms is finite dimensional. -/
  finiteDimensional : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)
  /-- The scalars are exactly the endomorphisms of the unit object. -/
  unit_bijective : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)

/-- A spherical category is non-degenerate if the trace pairing between the morphisms from `X` to
`Y` and those from `Y` to `X` has trivial kernel for all `X` and `Y`: only the zero morphism is
negligible.


-/
def IsNondegenerateSpherical : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsNegligible f → f = 0

end Canon
