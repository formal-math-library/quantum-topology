import Canon.Other.Proofs.Braid.Basic
import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# The positive braid monoid on Artin's generators
-/

namespace Canon

/-- One defining relation of the positive braid monoid, read from left to right: two far-apart
generators commute, two neighbouring ones satisfy the braid relation.


-/
inductive PositiveBraidRel (n : ℕ) :
    FreeMonoid (Fin (n - 1)) → FreeMonoid (Fin (n - 1)) → Prop
  | comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      PositiveBraidRel n (FreeMonoid.of i * FreeMonoid.of j) (FreeMonoid.of j * FreeMonoid.of i)
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      PositiveBraidRel n (FreeMonoid.of i * FreeMonoid.of j * FreeMonoid.of i)
        (FreeMonoid.of j * FreeMonoid.of i * FreeMonoid.of j)

/-- The positive braid monoid `B_n⁺`: the monoid with Artin's generators and relations, as a
monoid presentation.

-/
def PositiveBraidMonoid (n : ℕ) : Type := PresentedMonoid (PositiveBraidRel n)
deriving Monoid

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- The generator of the positive braid monoid with the given index.


-/
def σ (i : Fin (n - 1)) : PositiveBraidMonoid n := PresentedMonoid.of _ i

/-- The homomorphism from the positive braid monoid to the braid group that sends each generator
to the generator of the same index.

-/
def toBraidGroup : PositiveBraidMonoid n →* BraidGroup n :=
  PresentedMonoid.lift BraidGroup.σ <| by
    rintro a b h
    cases h <;> simp only [map_mul, FreeMonoid.lift_eval_of] <;>
      first | exact BraidGroup.σ_comm (by omega) | exact BraidGroup.σ_braid (by omega)

@[simp]
theorem toBraidGroup_σ (i : Fin (n - 1)) : toBraidGroup (σ i) = BraidGroup.σ i :=
  PresentedMonoid.lift_of ..

end PositiveBraidMonoid

/-- The submonoid of positive braids in the braid group: the braids that are finite products of
Artin's generators, with no inverse among them.

-/
def BraidGroup.positiveSubmonoid (n : ℕ) : Submonoid (BraidGroup n) :=
  Submonoid.closure (Set.range BraidGroup.σ)

end Canon
