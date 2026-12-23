/-
Example raw codes of tangle diagrams.
-/
import Canon.Lemmas.Tangle.Raw.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Examples of raw tangle codes

The pairings of a few small tangle diagrams (`TangleB.ExampleData`) and their raw codes, with
orientations, for use in tests: vertical strands, closed curves, a cap, a cup, arcs without
crossings, a crossing, a curl, two strands that cross twice, a braid of three strands with three
crossings, a diagram of the Hopf link, the abstract diagram of the virtual Hopf link, a diagram
with two connected pieces, and three codes that no diagram in the strip has.  In the pictures the
four ends at a crossing are numbered `0` at the lower right, `1` at the upper right, `2` at the
upper left and `3` at the lower left.
-/

namespace TangleB

namespace ExampleData

/-- The arc of a cap: the two bottom end points are joined. -/
def capEdge : (Fin 0 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 0) → (Fin 0 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 0)
  | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inl 1)
  | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inl 0)
  | Sum.inl x => x.1.elim0
  | Sum.inr (Sum.inr y) => y.elim0

/-- The arc of a cup: the two top end points are joined. -/
def cupEdge : (Fin 0 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 2) → (Fin 0 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 2)
  | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inr 1)
  | Sum.inr (Sum.inr 1) => Sum.inr (Sum.inr 0)
  | Sum.inl x => x.1.elim0
  | Sum.inr (Sum.inl y) => y.elim0

/-- The arcs of a diagram without crossings with two bottom and four top end points: an arc from
the left bottom end point to the first top end point, an arc from the right bottom end point to
the second top end point, and a cup joining the last two top end points. -/
def arcsEdge : (Fin 0 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 4) → (Fin 0 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 4)
  | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inr 0)
  | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inr 1)
  | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inl 0)
  | Sum.inr (Sum.inr 1) => Sum.inr (Sum.inl 1)
  | Sum.inr (Sum.inr 2) => Sum.inr (Sum.inr 3)
  | Sum.inr (Sum.inr 3) => Sum.inr (Sum.inr 2)
  | Sum.inl x => x.1.elim0

/-- The arcs of two strands that exchange their places without a crossing: the left bottom end
point is joined to the right top end point and the right bottom end point to the left top one. -/
def swapEdge : (Fin 0 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 0 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inr 1)
  | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inr 0)
  | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inl 1)
  | Sum.inr (Sum.inr 1) => Sum.inr (Sum.inl 0)
  | Sum.inl x => x.1.elim0

/-- The two arcs that exchange their places pair the end points. -/
theorem swapEdge_swapEdge : ∀ d, swapEdge (swapEdge d) = d := by decide

/-- The arcs of a diagram with one crossing and four end points: each end at the crossing is
joined to the end point in its corner. -/
def crossingEdge : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inl (_, 0) => Sum.inr (Sum.inl 1)
  | Sum.inl (_, 1) => Sum.inr (Sum.inr 1)
  | Sum.inl (_, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (_, 3) => Sum.inr (Sum.inl 0)
  | Sum.inr (Sum.inl 0) => Sum.inl (0, 3)
  | Sum.inr (Sum.inl 1) => Sum.inl (0, 0)
  | Sum.inr (Sum.inr 0) => Sum.inl (0, 2)
  | Sum.inr (Sum.inr 1) => Sum.inl (0, 1)

/-- The arcs of a code with one crossing whose two lower ends are joined to the bottom end points
in the wrong order: the lower right end to the left bottom end point and the lower left end to the
right one. -/
def twistedEdge : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inl (_, 0) => Sum.inr (Sum.inl 0)
  | Sum.inl (_, 1) => Sum.inr (Sum.inr 1)
  | Sum.inl (_, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (_, 3) => Sum.inr (Sum.inl 1)
  | Sum.inr (Sum.inl 0) => Sum.inl (0, 0)
  | Sum.inr (Sum.inl 1) => Sum.inl (0, 3)
  | Sum.inr (Sum.inr 0) => Sum.inl (0, 2)
  | Sum.inr (Sum.inr 1) => Sum.inl (0, 1)

/-- The arcs of a curl: the bottom end point is joined to the lower left end at the crossing, the
top end point to the upper left end, and the two ends on the right to each other. -/
def curlEdge : (Fin 1 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1) → (Fin 1 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1)
  | Sum.inl (_, 0) => Sum.inl (0, 1)
  | Sum.inl (_, 1) => Sum.inl (0, 0)
  | Sum.inl (_, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (_, 3) => Sum.inr (Sum.inl 0)
  | Sum.inr (Sum.inl 0) => Sum.inl (0, 3)
  | Sum.inr (Sum.inr 0) => Sum.inl (0, 2)

/-- The arcs of two strands that cross twice: the left strand runs through the ends `3`, `1` of
the lower crossing `0` and the ends `0`, `2` of the upper crossing `1`, the right strand through
the ends `0`, `2` of the lower crossing and `3`, `1` of the upper one. -/
def bigonEdge : (Fin 2 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 2 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inl (0, 0) => Sum.inr (Sum.inl 1)
  | Sum.inl (0, 1) => Sum.inl (1, 0)
  | Sum.inl (0, 2) => Sum.inl (1, 3)
  | Sum.inl (0, 3) => Sum.inr (Sum.inl 0)
  | Sum.inl (1, 0) => Sum.inl (0, 1)
  | Sum.inl (1, 1) => Sum.inr (Sum.inr 1)
  | Sum.inl (1, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (1, 3) => Sum.inl (0, 2)
  | Sum.inr (Sum.inl 0) => Sum.inl (0, 3)
  | Sum.inr (Sum.inl 1) => Sum.inl (0, 0)
  | Sum.inr (Sum.inr 0) => Sum.inl (1, 2)
  | Sum.inr (Sum.inr 1) => Sum.inl (1, 1)

/-- The arcs of a braid of three strands with three crossings: the crossing `0` of the two left
strands at the bottom, the crossing `1` of the two right strands in the middle, and the crossing
`2` of the two left strands at the top. -/
def braidEdge : (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3) → (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3)
  | Sum.inl (0, 0) => Sum.inr (Sum.inl 1)
  | Sum.inl (0, 1) => Sum.inl (1, 3)
  | Sum.inl (0, 2) => Sum.inl (2, 3)
  | Sum.inl (0, 3) => Sum.inr (Sum.inl 0)
  | Sum.inl (1, 0) => Sum.inr (Sum.inl 2)
  | Sum.inl (1, 1) => Sum.inr (Sum.inr 2)
  | Sum.inl (1, 2) => Sum.inl (2, 0)
  | Sum.inl (1, 3) => Sum.inl (0, 1)
  | Sum.inl (2, 0) => Sum.inl (1, 2)
  | Sum.inl (2, 1) => Sum.inr (Sum.inr 1)
  | Sum.inl (2, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (2, 3) => Sum.inl (0, 2)
  | Sum.inr (Sum.inl 0) => Sum.inl (0, 3)
  | Sum.inr (Sum.inl 1) => Sum.inl (0, 0)
  | Sum.inr (Sum.inl 2) => Sum.inl (1, 0)
  | Sum.inr (Sum.inr 0) => Sum.inl (2, 2)
  | Sum.inr (Sum.inr 1) => Sum.inl (2, 1)
  | Sum.inr (Sum.inr 2) => Sum.inl (1, 1)

/-- The arcs of the closure of two strands that cross twice. -/
def hopfEdge : (Fin 2 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → (Fin 2 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0)
  | Sum.inl (0, 0) => Sum.inl (1, 1)
  | Sum.inl (0, 1) => Sum.inl (1, 0)
  | Sum.inl (0, 2) => Sum.inl (1, 3)
  | Sum.inl (0, 3) => Sum.inl (1, 2)
  | Sum.inl (1, 0) => Sum.inl (0, 1)
  | Sum.inl (1, 1) => Sum.inl (0, 0)
  | Sum.inl (1, 2) => Sum.inl (0, 3)
  | Sum.inl (1, 3) => Sum.inl (0, 2)
  | Sum.inr (Sum.inl x) => x.elim0
  | Sum.inr (Sum.inr y) => y.elim0

/-- The arcs of the virtual Hopf link: each end at the crossing is joined to the opposite end. -/
def virtualHopfEdge : (Fin 1 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → (Fin 1 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0)
  | Sum.inl (c, i) => Sum.inl (c, i + 2)
  | Sum.inr (Sum.inl x) => x.elim0
  | Sum.inr (Sum.inr y) => y.elim0

/-- The arcs of the virtual Hopf link pair the darts. -/
theorem virtualHopfEdge_virtualHopfEdge : ∀ d, virtualHopfEdge (virtualHopfEdge d) = d := by
  decide

/-- The arcs of a closed curve with one crossing beside a vertical strand: the two ends on the
right of the crossing are joined to each other, the two ends on its left are joined to each
other, and the bottom end point is joined to the top end point. -/
def loopStrandEdge : (Fin 1 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1) → (Fin 1 × ZMod 4) ⊕ (Fin 1 ⊕ Fin 1)
  | Sum.inl (_, 0) => Sum.inl (0, 1)
  | Sum.inl (_, 1) => Sum.inl (0, 0)
  | Sum.inl (_, 2) => Sum.inl (0, 3)
  | Sum.inl (_, 3) => Sum.inl (0, 2)
  | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inr 0)
  | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inl 0)

/-- The arcs of a closed curve with one crossing beside two arcs that exchange their places: the
two ends on the right of the crossing are joined to each other, the two ends on its left are
joined to each other, the left bottom end point is joined to the right top end point and the
right bottom end point to the left top one. -/
def loopSwapEdge : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inl (_, 0) => Sum.inl (0, 1)
  | Sum.inl (_, 1) => Sum.inl (0, 0)
  | Sum.inl (_, 2) => Sum.inl (0, 3)
  | Sum.inl (_, 3) => Sum.inl (0, 2)
  | Sum.inr (Sum.inl 0) => Sum.inr (Sum.inr 1)
  | Sum.inr (Sum.inl 1) => Sum.inr (Sum.inr 0)
  | Sum.inr (Sum.inr 0) => Sum.inr (Sum.inl 1)
  | Sum.inr (Sum.inr 1) => Sum.inr (Sum.inl 0)

/-- The arcs of the closed curve beside two arcs that exchange their places pair the darts. -/
theorem loopSwapEdge_loopSwapEdge : ∀ d, loopSwapEdge (loopSwapEdge d) = d := by decide

end ExampleData

namespace RawPD

namespace Example

open TangleB.ExampleData

/-- The diagram of `n` vertical strands: no crossings, and the `i`-th bottom end point joined to
the `i`-th top end point. -/
abbrev strands (n : ℕ) : RawPD n n where
  numCrossings := 0
  edge := Sum.map id Sum.swap
  edge_edge := by rintro (x | x | x) <;> rfl
  edge_ne := by
    rintro (x | x | x) h
    · exact x.1.elim0
    · cases h
    · cases h
  oddOver := fun _ => false
  loops := 0

/-- The diagram of `k` disjoint closed curves: no crossings and no end points. -/
abbrev circles (k : ℕ) : RawPD 0 0 where
  numCrossings := 0
  edge := Sum.map id Sum.swap
  edge_edge := by rintro (x | x | x) <;> rfl
  edge_ne := by
    rintro (x | x | x) h
    · exact x.1.elim0
    · exact x.elim0
    · exact x.elim0
  oddOver := fun _ => false
  loops := k

/-- The cap: one arc with both end points on the bottom line. -/
abbrev cap : RawPD 2 0 where
  numCrossings := 0
  edge := capEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- The cup: one arc with both end points on the top line. -/
abbrev cup : RawPD 0 2 where
  numCrossings := 0
  edge := cupEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- A diagram without crossings with two bottom and four top end points: two arcs from the bottom
line to the top line and a cup to their right. -/
abbrev arcs : RawPD 2 4 where
  numCrossings := 0
  edge := arcsEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- A code that no diagram in the strip has: two arcs that exchange their places, with no
crossing recorded where they would have to meet. -/
abbrev swapCode : RawPD 2 2 where
  numCrossings := 0
  edge := swapEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- One crossing of two strands that run from the bottom line to the top line.  For `ov = true`
the strand from the lower left to the upper right is in front, for `ov = false` the other one. -/
abbrev crossing (ov : Bool) : RawPD 2 2 where
  numCrossings := 1
  edge := crossingEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => ov
  loops := 0

/-- A second code that no diagram in the strip has: one crossing, with the arcs from its two
lower ends exchanging their places on the way to the bottom line. -/
abbrev twisted : RawPD 2 2 where
  numCrossings := 1
  edge := twistedEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- A strand from the bottom line to the top line with a curl on its right: the strand crosses
itself once.  For `ov = true` the branch through the lower left and the upper right end is in
front, and the crossing is positive; for `ov = false` it is negative. -/
abbrev curl (ov : Bool) : RawPD 1 1 where
  numCrossings := 1
  edge := curlEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => ov
  loops := 0

/-- Two strands from the bottom line to the top line that cross twice, the left strand being in
front at both crossings: the left strand has been pushed over the right one. -/
abbrev bigon : RawPD 2 2 where
  numCrossings := 2
  edge := bigonEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => decide (c = 0)
  loops := 0

/-- A braid of three strands with three crossings, the strand from the lower left to the upper
right being in front at each of them: three crossings wired to each other and to six end
points. -/
abbrev braid : RawPD 3 3 where
  numCrossings := 3
  edge := braidEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- A diagram of the Hopf link, without end points: two closed curves that cross twice, the
strand from the lower left to the upper right being in front at both crossings. -/
abbrev hopf : RawPD 0 0 where
  numCrossings := 2
  edge := hopfEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- The abstract diagram of the virtual Hopf link, without end points: two closed curves that
cross once.  The disc around the crossing and the two bands along the arcs make up a torus with a
hole, and no diagram in the plane has this code. -/
abbrev virtualHopf : RawPD 0 0 where
  numCrossings := 1
  edge := virtualHopfEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- A closed curve that crosses itself once, beside a vertical strand that it does not meet: a
diagram with two connected pieces. -/
abbrev loopStrand : RawPD 1 1 where
  numCrossings := 1
  edge := loopStrandEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- A third code that no diagram in the strip has, with two connected pieces: a closed curve
that crosses itself once, and two arcs that exchange their places with no crossing recorded
where they would have to meet. -/
abbrev loopSwap : RawPD 2 2 where
  numCrossings := 1
  edge := loopSwapEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- The diagram `arcs` with its first arc directed upwards, its second arc downwards, and its cup
directed from its left end to its right end. -/
def arcsOrient : arcs.Orientation where
  out := fun d => match d with
    | Sum.inr (Sum.inl 0) => true
    | Sum.inr (Sum.inl 1) => false
    | Sum.inr (Sum.inr 0) => false
    | Sum.inr (Sum.inr 1) => true
    | Sum.inr (Sum.inr 2) => true
    | Sum.inr (Sum.inr 3) => false
    | Sum.inl x => x.1.elim0
  out_edge := by decide
  out_opp := fun x => x.1.elim0
  loopDir := fun i => i.elim0

/-- The curl directed from the bottom end point to the top end point. -/
def curlUp (ov : Bool) : (curl ov).Orientation where
  out := fun d => match d with
    | Sum.inl (_, 0) => false
    | Sum.inl (_, 1) => true
    | Sum.inl (_, 2) => true
    | Sum.inl (_, 3) => false
    | Sum.inr (Sum.inl 0) => true
    | Sum.inr (Sum.inr 0) => false
  out_edge := by revert ov; decide
  out_opp := by revert ov; decide
  loopDir := fun i => i.elim0

/-- The crossing with the strand through the lower left end directed upwards, and the other
strand directed upwards if `up = true` and downwards otherwise. -/
def crossingOrient (ov up : Bool) : (crossing ov).Orientation where
  out := fun d => match d with
    | Sum.inl (_, 0) => !up
    | Sum.inl (_, 1) => true
    | Sum.inl (_, 2) => up
    | Sum.inl (_, 3) => false
    | Sum.inr (Sum.inl 0) => true
    | Sum.inr (Sum.inl 1) => up
    | Sum.inr (Sum.inr 0) => !up
    | Sum.inr (Sum.inr 1) => false
  out_edge := by revert ov up; decide
  out_opp := by revert ov up; decide
  loopDir := fun i => i.elim0

/-- The two strands that cross twice, both directed upwards. -/
def bigonUp : bigon.Orientation where
  out := fun d => match d with
    | Sum.inl (_, 0) => false
    | Sum.inl (_, 1) => true
    | Sum.inl (_, 2) => true
    | Sum.inl (_, 3) => false
    | Sum.inr (Sum.inl _) => true
    | Sum.inr (Sum.inr _) => false
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

/-- The diagram of the Hopf link with both components directed from the lower ends to the upper
ends at each crossing. -/
def hopfUp : hopf.Orientation where
  out := fun d => match d with
    | Sum.inl (_, 0) => false
    | Sum.inl (_, 1) => true
    | Sum.inl (_, 2) => true
    | Sum.inl (_, 3) => false
    | Sum.inr (Sum.inl x) => x.elim0
    | Sum.inr (Sum.inr y) => y.elim0
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

end Example

end RawPD

end TangleB
