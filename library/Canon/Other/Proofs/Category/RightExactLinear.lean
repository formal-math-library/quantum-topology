import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Right exact linear functors

Functors between linear categories which are additive, linear over the scalars and right exact,
and the category that they form.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ u₁ u₂

variable (k : Type w) [CommRing k]

variable {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear k M]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear k N]

/-- A linear functor in the right exact sense: additive, linear over the scalars and preserving
finite colimits.


-/
structure IsRightExactLinear (F : M ⥤ N) : Prop where
  /-- The functor is additive on morphisms. -/
  additive : F.Additive
  /-- The functor commutes with scalar multiplication. -/
  linear : F.Linear k
  /-- The functor is right exact. -/
  preservesFiniteColimits : PreservesFiniteColimits F

/-- Right exact linear functors, as a property of objects of the functor category. -/
def rightExactLinearFunctors : ObjectProperty (M ⥤ N) := fun F ↦ IsRightExactLinear k F

variable (M N)

/-- The category of right exact linear functors between two linear categories, with all natural
transformations as morphisms.

-/
abbrev RightExactLinearFunctor :=
  (rightExactLinearFunctors k (M := M) (N := N)).FullSubcategory

end Canon
