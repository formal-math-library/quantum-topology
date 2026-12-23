import Canon.Lemmas.StringNet.Walk

/-!
# Spheres with embedded discs

The cell decompositions of the sphere with one and with two embedded discs in which every
disc is bounded by a loop at its marked point and an edge joins a central vertex to every
marked point, as combinatorial maps, with an orientation of their edges and the walks along
their faces.

## Main definitions and results

* `CombinatorialMapB.onePuncturedSphere`, `CombinatorialMapB.twoPuncturedSphere`: the
  combinatorial maps.
* `StringNet.onePuncturedSphereOrientation`, `StringNet.twoPuncturedSphereOrientation`: the
  orientations in which every edge leaves the central vertex and every loop runs along the
  outer face.
* `StringNet.walk_onePuncturedSphere`, `StringNet.walk_twoPuncturedSphere`: the sides of the
  faces.
-/

namespace CombinatorialMapB

/-- The sphere with one embedded disc: the central vertex `0` and the marked point `1`, an
edge from the central vertex to the marked point with the darts `0` and `1`, and a loop at the
marked point with the darts `2` and `3`. The loop bounds the disc, the face `1`, whose only
side is the dart `2`; the outer face `0` has the sides `0, 3, 1`. -/
def onePuncturedSphere : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
  ofTables ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    ![0, 1, 1, 1] ![0, 0, 1, 1] ![0, 0, 1, 0] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The sphere with two embedded discs: the central vertex `0` and the marked points `1` and
`2`; the edges from the central vertex to the marked points have the darts `0, 1` and `4, 5`,
and the loops at the marked points have the darts `2, 3` and `6, 7`. The loops bound the discs,
the faces `1` and `2`, whose only sides are the darts `2` and `6`; the outer face `0` has the
sides `0, 3, 1, 4, 7, 5`. -/
def twoPuncturedSphere : CombinatorialMapB (Fin 8) (Fin 3) (Fin 4) (Fin 3) :=
  ofTables ⟨![4, 2, 3, 1, 0, 6, 7, 5], ![4, 3, 1, 2, 0, 7, 5, 6], by decide, by decide⟩
    ⟨![1, 0, 3, 2, 5, 4, 7, 6], ![1, 0, 3, 2, 5, 4, 7, 6], by decide, by decide⟩
    ![0, 1, 1, 1, 0, 2, 2, 2] ![0, 0, 1, 1, 2, 2, 3, 3] ![0, 0, 1, 0, 0, 0, 2, 0] 8
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end CombinatorialMapB

namespace StringNet

open CombinatorialMapB

/-- The orientation of the edges of the sphere with one embedded disc with positive darts `0`,
the end at the central vertex, and `3`, the side of the loop along the outer face. -/
def onePuncturedSphereOrientation : Orientation onePuncturedSphere :=
  ⟨![true, false, false, true], by decide⟩

/-- The orientation of the edges of the sphere with two embedded discs with positive darts
`0` and `4`, the ends at the central vertex, and `3` and `7`, the sides of the loops along the
outer face. -/
def twoPuncturedSphereOrientation : Orientation twoPuncturedSphere :=
  ⟨![true, false, false, true, true, false, false, true], by decide⟩

/-- The faces of the sphere with one embedded disc: the outer face has the sides `0, 3, 1`,
and the disc has the side `2`. -/
theorem walk_onePuncturedSphere (i : Fin 2) :
    walk onePuncturedSphere (![0, 2] i) = ![[0, 3, 1], [2]] i := by
  fin_cases i
  · rw [walk_eq_iterate (n := 3) onePuncturedSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 1) onePuncturedSphere (by norm_num) (by decide) (by decide)]
    decide

/-- The faces of the sphere with two embedded discs: the outer face has the sides
`0, 3, 1, 4, 7, 5`, and the discs have the sides `2` and `6`. -/
theorem walk_twoPuncturedSphere (i : Fin 3) :
    walk twoPuncturedSphere (![0, 2, 6] i) = ![[0, 3, 1, 4, 7, 5], [2], [6]] i := by
  fin_cases i
  · rw [walk_eq_iterate (n := 6) twoPuncturedSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 1) twoPuncturedSphere (by norm_num) (by decide) (by decide)]
    decide
  · rw [walk_eq_iterate (n := 1) twoPuncturedSphere (by norm_num) (by decide) (by decide)]
    decide

end StringNet
