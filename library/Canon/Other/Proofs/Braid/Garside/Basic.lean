import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Order.Bounds.Defs

/-!
# The prefix order, canonical factors, infimum and supremum

The basic vocabulary of Garside theory for a group `G` with a submonoid `P` of positive elements
and a fundamental element `Δ`. For the braid group there are two such pairs: the positive braids
with the half twist, and the monoid of band generators with the dual fundamental braid.

## Main definitions

* `Canon.Garside.LeftDivides P a b`: the prefix order `a ≼ b`, that is `a⁻¹ * b ∈ P`.
* `Canon.Garside.IsCanonicalFactor P Δ a`: `a` lies between `1` and `Δ`.
* `Canon.Garside.IsInfimum P Δ x r`, `Canon.Garside.IsSupremum P Δ x s`: the greatest power of
  `Δ` below `x` and the least power above it.
-/

namespace Canon.Garside

variable {G : Type*} [Group G]

/-- The prefix order of a group with a submonoid `P` of positive elements: `a` left-divides `b`
when `b = a * c` for a positive `c`.


-/
def LeftDivides (P : Submonoid G) (a b : G) : Prop := a⁻¹ * b ∈ P

/-- A canonical factor: an element between the identity and the fundamental element in the prefix
order, that is a positive left divisor of `Δ`.


-/
def IsCanonicalFactor (P : Submonoid G) (Δ a : G) : Prop :=
  LeftDivides P 1 a ∧ LeftDivides P a Δ

/-- `r` is the Garside infimum of `x`: the greatest exponent with `Δ ^ r ≼ x`, that is, with
`x = Δ ^ r * c` for a positive `c`.


-/
def IsInfimum (P : Submonoid G) (Δ x : G) (r : ℤ) : Prop :=
  IsGreatest {i : ℤ | LeftDivides P (Δ ^ i) x} r

/-- `s` is the Garside supremum of `x`: the least exponent with `x ≼ Δ ^ s`.


-/
def IsSupremum (P : Submonoid G) (Δ x : G) (s : ℤ) : Prop :=
  IsLeast {i : ℤ | LeftDivides P x (Δ ^ i)} s

end Canon.Garside
