import Canon.Other.Proofs.Braid.Basic

/-!
# The Dehornoy ordering of the braid groups

Braid words in which the generator of smallest index occurs with one sign only, the braids that
they represent, and the relation on the braid group that they define.
-/

namespace Canon

variable {n : ℕ}

/-- A word is `σᵢ`-positive if `σᵢ` occurs in it, with exponent `+1` only, and no generator of
smaller index occurs with either exponent.


-/
def IsSigmaPositiveWord (i : Fin (n - 1)) (w : BraidWord n) : Prop :=
  (i, true) ∈ w ∧ ∀ l ∈ w, i ≤ l.1 ∧ (l.1 = i → l.2 = true)

namespace BraidGroup

/-- A braid is `σᵢ`-positive if some `σᵢ`-positive word represents it.

-/
def IsSigmaPositiveAt (i : Fin (n - 1)) (β : BraidGroup n) : Prop :=
  ∃ w : BraidWord n, IsSigmaPositiveWord i w ∧ ofWord w = β

/-- A braid is `σᵢ`-negative if its inverse is `σᵢ`-positive.

-/
def IsSigmaNegativeAt (i : Fin (n - 1)) (β : BraidGroup n) : Prop :=
  IsSigmaPositiveAt i β⁻¹

/-- A braid is `σ`-positive if it is `σᵢ`-positive for some index `i`.

-/
def IsSigmaPositive (β : BraidGroup n) : Prop :=
  ∃ i, IsSigmaPositiveAt i β

/-- A braid is `σ`-negative if it is `σᵢ`-negative for some index `i`.

-/
def IsSigmaNegative (β : BraidGroup n) : Prop :=
  ∃ i, IsSigmaNegativeAt i β

/-- The Dehornoy ordering: `β` is smaller than `β'` when `β⁻¹β'` is `σ`-positive.


-/
def dehornoyLT (β β' : BraidGroup n) : Prop :=
  IsSigmaPositive (β⁻¹ * β')

end BraidGroup

end Canon
