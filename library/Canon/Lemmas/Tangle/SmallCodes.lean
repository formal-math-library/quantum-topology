/-
Example codes of small tangle diagrams.
-/
import Canon.Lemmas.Tangle.Raw.ExampleCodes

/-!
# Examples of tangle diagram codes of a fixed size

The codes of a few small tangle diagrams, with orientations, for use in tests: closed curves, a cap,
a cup, arcs without crossings, a crossing, a curl, two strands that cross twice, a braid of three
strands with three crossings, a diagram of the Hopf link and a diagram with two connected pieces.
Their arcs are the pairings of `TangleB.ExampleData`; that each is drawn in the strip is found by
evaluation.  In the pictures the four ends at a crossing are numbered `0` at the lower right, `1` at
the upper right, `2` at the upper left and `3` at the lower left.
-/

namespace TangleB

namespace PD

namespace Example

open TangleB.ExampleData

/-- The diagram of `k` disjoint closed curves: no crossings and no end points. -/
abbrev circles (k : ℕ) : PD 0 0 where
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
abbrev cap : PD 2 0 where
  numCrossings := 0
  edge := capEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- The cup: one arc with both end points on the top line. -/
abbrev cup : PD 0 2 where
  numCrossings := 0
  edge := cupEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- A diagram without crossings with two bottom and four top end points: two arcs from the bottom
line to the top line and a cup to their right. -/
abbrev arcs : PD 2 4 where
  numCrossings := 0
  edge := arcsEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- One crossing of two strands that run from the bottom line to the top line.  For `ov = true`
the strand from the lower left to the upper right is in front, for `ov = false` the other one. -/
abbrev crossing (ov : Bool) : PD 2 2 where
  numCrossings := 1
  edge := crossingEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => ov
  loops := 0

/-- A strand from the bottom line to the top line with a curl on its right: the strand crosses
itself once.  For `ov = true` the branch through the lower left and the upper right end is in
front, and the crossing is positive; for `ov = false` it is negative. -/
abbrev curl (ov : Bool) : PD 1 1 where
  numCrossings := 1
  edge := curlEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => ov
  loops := 0

/-- Two strands from the bottom line to the top line that cross twice, the left strand being in
front at both crossings: the left strand has been pushed over the right one. -/
abbrev bigon : PD 2 2 where
  numCrossings := 2
  edge := bigonEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => decide (c = 0)
  loops := 0

/-- A braid of three strands with three crossings, the strand from the lower left to the upper
right being in front at each of them: three crossings wired to each other and to six end
points. -/
abbrev braid : PD 3 3 where
  numCrossings := 3
  edge := braidEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0
  planar := by decide +kernel

/-- A diagram of the Hopf link, without end points: two closed curves that cross twice, the
strand from the lower left to the upper right being in front at both crossings. -/
abbrev hopf : PD 0 0 where
  numCrossings := 2
  edge := hopfEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- A closed curve that crosses itself once, beside a vertical strand that it does not meet: a
diagram with two connected pieces. -/
abbrev loopStrand : PD 1 1 where
  numCrossings := 1
  edge := loopStrandEdge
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

end PD

end TangleB
