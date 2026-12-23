import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Braid.Garside.Basic
import Mathlib.Data.List.Chain

/-!
# Left-canonical forms, cycling and decycling

The braid group has two Garside structures: the positive braids in Artin's generators with the
half twist `Δ`, whose canonical factors are the permutation braids, and the positive band words
with the dual fundamental braid `δ`. The left-canonical form, cycling and decycling are defined
once, for a submonoid `P` of positive braids and a fundamental braid `Δ`; the length of a positive
braid is its exponent sum, which counts Artin generators and bands alike.
-/

namespace Canon.BraidGroup

open Canon.Garside

variable {n : ℕ} (P : Submonoid (BraidGroup n)) (Δ : BraidGroup n)

/-- The pair `(A, B)` of canonical factors is left-weighted: `A` is at least as long as every
first factor of a splitting of `A * B` into two canonical factors.


-/
def IsLeftWeighted (A B : BraidGroup n) : Prop :=
  IsCanonicalFactor P Δ A ∧ IsCanonicalFactor P Δ B ∧
    ∀ A' B' : BraidGroup n, IsCanonicalFactor P Δ A' → IsCanonicalFactor P Δ B' →
      A' * B' = A * B → (exponentSum A').toAdd ≤ (exponentSum A).toAdd

/-- The left-canonical form `Δ ^ u * A₁ * ⋯ * A_k` of a braid, also called its left greedy normal
form: each `Aᵢ` is a canonical factor other than `1` and `Δ`, and every two neighbouring factors
form a left-weighted pair.


-/
def IsLeftCanonicalForm (x : BraidGroup n) (u : ℤ) (L : List (BraidGroup n)) : Prop :=
  x = Δ ^ u * L.prod ∧ (∀ A ∈ L, IsCanonicalFactor P Δ A ∧ A ≠ 1 ∧ A ≠ Δ) ∧
    List.IsChain (IsLeftWeighted P Δ) L

/-- `y` is the cycling of `x = Δ ^ u * A₁ * ⋯ * A_k` (left-canonical form): the conjugate
`a⁻¹ * x * a` by `a = Δ ^ u * A₁ * Δ ^ (-u)`, so that the first factor moves to the end.


-/
def IsCycling (x y : BraidGroup n) : Prop :=
  ∃ (u : ℤ) (L : List (BraidGroup n)), IsLeftCanonicalForm P Δ x u L ∧
    y = (Δ ^ u * L.headD 1 * (Δ ^ u)⁻¹)⁻¹ * x * (Δ ^ u * L.headD 1 * (Δ ^ u)⁻¹)

/-- `y` is the decycling of `x = Δ ^ u * A₁ * ⋯ * A_k` (left-canonical form): the conjugate
`A_k * x * A_k⁻¹`, so that the last factor moves to the front.


-/
def IsDecycling (x y : BraidGroup n) : Prop :=
  ∃ (u : ℤ) (L : List (BraidGroup n)), IsLeftCanonicalForm P Δ x u L ∧
    y = L.getLastD 1 * x * (L.getLastD 1)⁻¹

end Canon.BraidGroup
