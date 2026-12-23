import Canon.Other.Proofs.Knot.Diagram.Cable

/-!
# The letter weights of a cabled crossing

A crossing of two bundles of parallels is a grid of crossings. Its weight at letters on the
parallels before and after it is the product of the Kauffman bracket vertex weights
`A • id + A⁻¹ • cup cap` of the grid, summed over the letters inside. The letter `true` has weight
`1` and `false` weight `-1`; parallels are counted from the left in the direction of travel.
-/

namespace Canon.QHolonomicity

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The weight of a crossing of two upward strands with letters `u`, `l` at the bottom of the upper
and the lower strand and `u'`, `l'` at their tops. In a positive crossing the upper strand comes
from the left, in a negative one from the right. -/
def crossingWeight (pos : Bool) (u l u' l' : Bool) : R :=
  if u = l then (if u' = u ∧ l' = l then ((if pos then A else A⁻¹ : Rˣ) : R) else 0)
  else if u' = u ∧ l' = l then ((if pos then A⁻¹ else A : Rˣ) : R)
  else if u = false ∧ u' = true ∧ l = true ∧ l' = false then
    (if pos then (A : R) - (↑A⁻¹ : R) ^ 3 else (↑A⁻¹ : R) - (A : R) ^ 3)
  else 0

/-- The weight of one upper strand crossing a bundle of lower parallels. -/
def rowWeight (pos : Bool) : {n : ℕ} → Bool → (Fin n → Bool) → Bool → (Fin n → Bool) → R
  | 0, u, _, u', _ => if u' = u then 1 else 0
  | _ + 1, u, l, u', l' =>
    if pos then ∑ p, crossingWeight A pos u (l 0) p (l' 0) *
      rowWeight pos p (Fin.tail l) u' (Fin.tail l')
    else ∑ p, rowWeight pos u (Fin.tail l) p (Fin.tail l') *
      crossingWeight A pos p (l 0) u' (l' 0)

/-- The weight of a grid: `m` upper parallels crossing `n` lower ones. -/
def gridWeight (pos : Bool) : {m n : ℕ} →
    (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool) → R
  | 0, _, _, l, _, l' => if l' = l then 1 else 0
  | _ + 1, _, u, l, u', l' =>
    if pos then ∑ k, gridWeight pos (Fin.tail u) l (Fin.tail u') k *
      rowWeight A pos (u 0) k (u' 0) l'
    else ∑ k, rowWeight A pos (u 0) l (u' 0) k *
      gridWeight pos (Fin.tail u) k (Fin.tail u') l'

/-- The sum of the weights of the letters of a word. -/
def wordWeight {n : ℕ} (w : Fin n → Bool) : ℤ := ∑ i, if w i then 1 else -1

/-- A labelling of the parallels of the edge that enters each visit. -/
abbrev Letters (D : LinkDiagram) (j : D.Component → ℕ) : Type :=
  ∀ v : Fin D.numCrossings × Bool, Fin (D.strandCopies j v) → Bool

/-- The letters on the edge that leaves a visit. -/
def lettersAfter {D : LinkDiagram} {j : D.Component → ℕ} (w : Letters D j)
    (v : Fin D.numCrossings × Bool) : Fin (D.strandCopies j v) → Bool :=
  w (D.nextVisit v) ∘ Fin.cast (congrArg j (D.componentAt_nextVisit v)).symm

/-- The state sum over letters of a cabled diagram, the edge into a visit `v` weighted by
`(-A²) ^ (s v * wordWeight)`, free circles left aside. -/
def cableStateSum (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
    (j : D.Component → ℕ) : R :=
  ∑ w : Letters D j,
    (∏ c, gridWeight A (D.isPositive c) (w (c, true)) (w (c, false))
      (lettersAfter w (c, true)) (lettersAfter w (c, false))) *
    ∏ v, (↑((-A ^ 2) ^ (s v * wordWeight (w v))) : R)

end Canon.QHolonomicity
