import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Knot.Families.TwoBridge

/-!
# The notation `b(p, m)` for two-bridge knots and links

A two-bridge link is the denominator closure of a rational tangle. If the tangle has the value
`n / p` then the link is `b(p, n)`: its double branched cover is the lens space `L(p, n)`. The
links `b(p, m)` and `b(p, n)` are the same, with the same hand, exactly when `m` is `n` or the
inverse of `n` modulo `p`, and `b(p, -n)` is the mirror image of `b(p, n)`.
-/

noncomputable section

namespace Canon.Link

open UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)

/-- The pair `(a, d)`, read as the fraction `a / d`, names `b(p, m)`: it is `n / p` written with
`(a, d) = ± (n, p)`, and `m ≡ n` or `m * n ≡ 1` modulo `p`. -/
abbrev IsSchubertPair (p : ℕ) (m : ℤ) (v : ℤ × ℤ) : Prop :=
  (v.2 = p ∧ ((p : ℤ) ∣ m - v.1 ∨ (p : ℤ) ∣ m * v.1 - 1)) ∨
    (v.2 = -p ∧ ((p : ℤ) ∣ m + v.1 ∨ (p : ℤ) ∣ m * v.1 + 1))

/-- A two-bridge knot or link `b(p, m)`: one drawn by the denominator closure of a rational tangle
of value `n / p` with `m ≡ n` or `m * n ≡ 1` modulo `p`.

-/
def IsTwoBridgeOfType (p : ℕ) (m : ℤ) (L : Link) : Prop :=
  ∃ l : List ℤ, (denominatorClosure (rationalTangle l)).Represents L ∧
    IsSchubertPair p m (continuedFractionPair l)

end Canon.Link

end
