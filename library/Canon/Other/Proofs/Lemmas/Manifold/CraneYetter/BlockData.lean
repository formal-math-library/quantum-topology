import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Model
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Rows

/-!
# The faces and the rims of the block of a 4-simplex

The block of a simplex `01234` puts out a finger for each of its five tetrahedra, for the positive
simplex those opposite to `4`, `1`, `3`, `0`, `2` from the left, and has an arc for each of its ten
triangles, numbered by the finger and the strand at which it enters the block. The block of a
negative simplex is the mirror image with all arcs reversed.

In the boundary of the simplex less the neighbourhood of the graph of centres, the face of a
finger is the part of height `level` in its tetrahedron and the rim of an arc the part beside its
triangle where the drop is as large as allowed.

## Main definitions

* `Canon.CraneYetter.arcTriangle`, `arcEnd`: the combinatorics of a block;
* `Canon.CraneYetter.blockFaceSet`, `blockRim`: the faces and rims.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

/-- The triangle of an arc, its vertices in increasing order. -/
def arcTriangle : Fin 10 → Fin 3 → Fin 5 :=
  ![![0, 1, 3], ![1, 2, 3], ![0, 2, 3], ![0, 3, 4], ![0, 1, 2], ![0, 2, 4], ![1, 2, 4],
    ![2, 3, 4], ![0, 1, 4], ![1, 3, 4]]

/-- The finger and strand of the ends of the arcs of a positive block, where they enter at `false`
and where they leave at `true`. -/
def positiveArcEnd (j : Fin 10) : Bool → Fin 5 × Fin 4
  | false => (![0, 0, 1, 1, 2, 2, 3, 3, 4, 4] j, ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1] j)
  | true => (![4, 3, 0, 4, 0, 1, 2, 1, 2, 3] j, ![3, 3, 2, 2, 3, 3, 2, 2, 3, 2] j)

/-- The finger and strand of the ends of the arcs of a block of either sign. -/
def arcEnd (positive : Bool) (j : Fin 10) (e : Bool) : Fin 5 × Fin 4 :=
  if positive then positiveArcEnd j e
  else ((positiveArcEnd j (!e)).1.rev, (positiveArcEnd j (!e)).2.rev)

/-- The crossings of a block, the arc on top first: `034` and `134` over `123`, and `014` and
`012` each over a whole bundle. -/
def arcCrossing : Fin 10 → Fin 10 × Fin 10 :=
  ![(3, 1), (9, 1), (8, 1), (8, 9), (8, 7), (8, 6), (4, 5), (4, 7), (4, 3), (4, 2)]

/-- Whether the velocities of the arc on top and of the arc below at a crossing are an
anticlockwise pair. -/
def crossingLeft (positive : Bool) (c : Fin 10) : Bool :=
  positive == ![true, false, false, false, true, true, false, false, true, true] c

/-- The face of a finger: height `level` in its tetrahedron. -/
def blockFaceSet (positive : Bool) (k : Fin 5) : Set (Fin 5 → ℝ) :=
  {y | y (fingerFace positive k) = 0 ∧ height y = level}

/-- The rim of an arc: beside its triangle, the drop as large as allowed. -/
def blockRim (j : Fin 10) : Set (Fin 5 → ℝ) :=
  {y | level * drop y = corner * height y ∧
    ∀ u ∉ range (arcTriangle j), ∀ i, y u ≤ y (arcTriangle j i)}

/-- An arc enters where one of the first two strands of a finger is, and leaves at one of the last
two. -/
theorem arcEnd_strand (positive : Bool) (j : Fin 10) :
    (arcEnd positive j false).2 < 2 ∧ 2 ≤ (arcEnd positive j true).2 := by
  revert positive j; decide

/-- Every strand of every finger is the end of one arc. -/
theorem bijective_arcEnd (positive : Bool) :
    Function.Bijective fun p : Fin 10 × Bool => arcEnd positive p.1 p.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by revert positive; decide, by simp⟩

/-- The faces at the ends of an arc are those opposite to the two vertices off its triangle. -/
theorem fingerFace_arcEnd (positive : Bool) (j : Fin 10) (e : Bool) (i : Fin 3) :
    fingerFace positive (arcEnd positive j e).1 ≠ arcTriangle j i := by
  revert positive j e i; decide

end Canon.CraneYetter

end
