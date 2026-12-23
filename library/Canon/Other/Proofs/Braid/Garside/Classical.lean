import Canon.Other.Proofs.Braid.Garside.Basic
import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Braid.PositiveMonoid

/-!
# Permutation braids and Thurston's normal form

The classical Garside structure of the braid group: positive braids in Artin's generators, with
the half twist as fundamental element.
-/

namespace Canon.BraidGroup

open Canon.Garside

variable {n : ℕ}

/-- A permutation braid: a positive left divisor of the half twist among the positive braids.


-/
def IsPermutationBraid (x : BraidGroup n) : Prop :=
  IsCanonicalFactor (positiveSubmonoid n) (halfTwist n) x

/-- Thurston's normal form (left greedy form) of a positive braid `P`: a factorisation into
permutation braids with the fewest factors, in which no permutation braid of greater length than
a given factor can begin a factorisation of the tail that starts at that factor.


-/
def IsThurstonNormalForm (P : BraidGroup n) (L : List (BraidGroup n)) : Prop :=
  (∀ x ∈ L, IsPermutationBraid x) ∧ L.prod = P ∧
    (∀ L' : List (BraidGroup n), (∀ x ∈ L', IsPermutationBraid x) → L'.prod = P →
      L.length ≤ L'.length) ∧
    ∀ (front : List (BraidGroup n)) (x : BraidGroup n) (back : List (BraidGroup n)),
      L = front ++ x :: back →
      ∀ (y : BraidGroup n) (rest : List (BraidGroup n)), IsPermutationBraid y →
        (∀ z ∈ rest, IsPermutationBraid z) → y * rest.prod = x * back.prod →
          (exponentSum y).toAdd ≤ (exponentSum x).toAdd

/-- The left greedy normal form `Δ ^ r * P₁ * ⋯ * Pₛ` of a braid: `r` is the infimum and the
permutation braids `Pᵢ` form Thurston's normal form of the positive braid that remains.


-/
def IsGarsideThurstonNormalForm (x : BraidGroup n) (r : ℤ) (L : List (BraidGroup n)) : Prop :=
  IsInfimum (positiveSubmonoid n) (halfTwist n) x r ∧
    IsThurstonNormalForm ((halfTwist n ^ r)⁻¹ * x) L

end Canon.BraidGroup
