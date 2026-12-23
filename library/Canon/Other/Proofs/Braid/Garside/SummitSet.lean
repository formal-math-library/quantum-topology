import Canon.Other.Proofs.Braid.Garside.Basic
import Mathlib.Algebra.Group.Conj

/-!
# The super summit set

The super summit set of Elrifai and Morton, for a group with positive elements `P` and
fundamental element `Δ`.
-/

namespace Canon.Garside

variable {G : Type*} [Group G]

/-- The super summit set of `x`: the conjugates `y` of `x` whose infimum is the greatest and
whose supremum is the least over all conjugates of `x`.


-/
def superSummitSet (P : Submonoid G) (Δ x : G) : Set G :=
  {y | IsConj x y ∧ ∃ r s : ℤ, IsInfimum P Δ y r ∧ IsSupremum P Δ y s ∧
    ∀ z, IsConj x z →
      (∀ i : ℤ, LeftDivides P (Δ ^ i) z → i ≤ r) ∧ ∀ i : ℤ, LeftDivides P z (Δ ^ i) → s ≤ i}

end Canon.Garside
