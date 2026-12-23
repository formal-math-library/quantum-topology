/-
The ray space of a real vector space.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Ray

/-!
# The ray space of a real vector space

For a real vector space `V`, the ray space `PV` is the set of non-zero vectors of `V` in which two
vectors are identified when one is a positive real multiple of the other.  Mathlib has this
quotient, over any ordered commutative semiring of scalars, as `Module.Ray`; the ray space is its
instance over the real numbers.

* `Module.RaySpace V` : the ray space of the real vector space `V`.

The point of `Module.RaySpace V` carried by a non-zero vector `v` is `rayOfNeZero ℝ v hv`.
-/

/-- The ray space `PV` of a real vector space `V`: the type of rays of `V`, that is, the non-zero
vectors of `V`, two of them giving the same point exactly when one is the other multiplied by a
positive real number.  It is Mathlib's `Module.Ray` with the real numbers for scalars; the point
given by a non-zero vector `v` is `rayOfNeZero ℝ v hv`.

See more: andersen-ueno-rt-from-cft p.4
See more: andersen-ueno-rt-from-cft p.4 -/
abbrev Module.RaySpace (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  Module.Ray ℝ V
