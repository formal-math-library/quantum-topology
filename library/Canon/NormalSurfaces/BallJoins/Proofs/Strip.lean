/-
Strips that change sides.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Filling

/-!
# Strips

A band in a face is a strip, a disc in the side `false` of a division of a sphere which meets the
side `true` in two opposite arcs of its rim.  When the strip changes sides, it is left with the
other two arcs on the side `false`.

## Main definitions

* `NormalSurfaces.IsStrip`: a strip and the divisions before and after it changes sides.

This file contains lemmas and auxiliary definitions only.
-/

open Set BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- The strip `δ` with the ends `G`, `G'` and the long sides `H`, `H'` changes from the side
`false` of the division `side` to the side `true`, which gives the division `side'`. -/
structure IsStrip (side side' : Bool → Set X) (δ G G' H H' : Set X) : Prop where
  /-- The strip is a disc, bounded by the four arcs. -/
  isBallPair : IsBallPair (EuclideanSpace ℝ (Fin 2)) δ (G ∪ G' ∪ H ∪ H')
  /-- The four arcs lie on the strip. -/
  rim_subset : G ∪ G' ∪ H ∪ H' ⊆ δ
  /-- Each end is an arc that meets the long sides in its end points. -/
  isBallPair_end : ∀ A ∈ ({G, G'} : Set (Set X)), IsBallPair ℝ A (H ∪ H')
  /-- Each long side is an arc that meets the ends in its end points. -/
  isBallPair_side : ∀ A ∈ ({H, H'} : Set (Set X)), IsBallPair ℝ A (G ∪ G')
  /-- The ends are disjoint. -/
  disjoint_ends : Disjoint G G'
  /-- The long sides are disjoint. -/
  disjoint_sides : Disjoint H H'
  /-- The strip is on the side `false`. -/
  subset : δ ⊆ side false
  /-- It meets the side `true` in its ends. -/
  inter_true : δ ∩ side true = G ∪ G'
  /-- Afterwards it meets the side `false` in its long sides. -/
  inter_false : δ ∩ side' false = H ∪ H'
  /-- The side `true` gains the strip. -/
  true_eq : side' true = side true ∪ δ
  /-- The side `false` loses the strip. -/
  false_eq : side' false ∪ δ = side false

end NormalSurfaces
