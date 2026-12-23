import Canon.Other.Proofs.Lemmas.Braid.Braiding.Pieces
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Mathlib.LinearAlgebra.Ray

/-!
# Pairs of crossings to be switched together

In a projection, a pair of crossings to be switched together is made by two arcs, one over the
other at both crossings, that run anticlockwise about the origin. Different pairs are seen from
the origin in different directions, so that braiding keeps the pairs apart in time.

## Main definitions

* `Canon.Link.SwitchPairs`: the pairs.
* `Canon.Link.SwitchPairs.IsSwitching`: heights with the pairs outside a set switched.
-/

noncomputable section

open Set

namespace Canon.Link

/-- `d` pairs of crossings of the projection of `L`, the two crossings of a pair having opposite
signs and lying on two arcs that turn anticlockwise about the origin, the same one higher at
both. -/
structure SwitchPairs (L : Link) (d : ℕ) where
  /-- The component of the higher arc. -/
  upper : Fin d → Fin L.numComponents
  /-- The component of the lower arc. -/
  lower : Fin d → Fin L.numComponents
  /-- Where the higher arc meets the first crossing. -/
  upperStart : Fin d → ℝ
  /-- Where the higher arc meets the second crossing. -/
  upperStop : Fin d → ℝ
  /-- Where the lower arc meets the first crossing. -/
  lowerStart : Fin d → ℝ
  /-- Where the lower arc meets the second crossing. -/
  lowerStop : Fin d → ℝ
  ne : ∀ i, upper i ≠ lower i
  upper_lt : ∀ i, upperStart i < upperStop i
  upper_lt_add_one : ∀ i, upperStop i < upperStart i + 1
  lower_lt : ∀ i, lowerStart i < lowerStop i
  lower_lt_add_one : ∀ i, lowerStop i < lowerStart i + 1
  shadow_start : ∀ i, L.shadow (upper i) (upperStart i) = L.shadow (lower i) (lowerStart i)
  shadow_stop : ∀ i, L.shadow (upper i) (upperStop i) = L.shadow (lower i) (lowerStop i)
  higher_start : ∀ i, L.curve (lower i) (lowerStart i) 2 < L.curve (upper i) (upperStart i) 2
  higher_stop : ∀ i, L.curve (lower i) (lowerStop i) 2 < L.curve (upper i) (upperStop i) 2
  cross_mul_cross_neg : ∀ i,
    planeCross (deriv (L.shadow (upper i)) (upperStart i))
        (deriv (L.shadow (lower i)) (lowerStart i)) *
      planeCross (deriv (L.shadow (upper i)) (upperStop i))
        (deriv (L.shadow (lower i)) (lowerStop i)) < 0
  turn_upper : ∀ i, ∀ t ∈ Icc (upperStart i) (upperStop i), 0 < L.turn (upper i) t
  turn_lower : ∀ i, ∀ t ∈ Icc (lowerStart i) (lowerStop i), 0 < L.turn (lower i) t
  /-- Each pair is seen in less than half a turn. -/
  halfPlane : ∀ i, ∃ v : ℝ × ℝ, ∀ P ∈ L.shadow (upper i) '' Icc (upperStart i) (upperStop i) ∪
    L.shadow (lower i) '' Icc (lowerStart i) (lowerStop i), 0 < v.1 * P.1 + v.2 * P.2
  /-- Different pairs are seen in different directions. -/
  not_sameRay : ∀ i j, i ≠ j →
    ∀ P ∈ L.shadow (upper i) '' Icc (upperStart i) (upperStop i) ∪
      L.shadow (lower i) '' Icc (lowerStart i) (lowerStop i),
    ∀ Q ∈ L.shadow (upper j) '' Icc (upperStart j) (upperStop j) ∪
      L.shadow (lower j) '' Icc (lowerStart j) (lowerStop j), ¬SameRay ℝ P Q

namespace SwitchPairs

variable {L : Link} {d : ℕ} (P : L.SwitchPairs d)

/-- The point is where the higher arc of a pair outside `S` meets one of its crossings. -/
def IsSwitched (S : Finset (Fin d)) (p : Fin L.numComponents × ℝ) : Prop :=
  ∃ i ∉ S, p.1 = P.upper i ∧
    ∃ k : ℤ, p.2 = P.upperStart i + k ∨ p.2 = P.upperStop i + k

/-- Heights over the projection in which exactly the pairs outside `S` are switched. -/
def IsSwitching (S : Finset (Fin d)) (f : Fin L.numComponents → ℝ → ℝ) : Prop :=
  ∀ p q : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
      (P.IsSwitched S q → f q.1 q.2 < f p.1 p.2) ∧
      (¬P.IsSwitched S q → f p.1 p.2 < f q.1 q.2)

end SwitchPairs

end Canon.Link
