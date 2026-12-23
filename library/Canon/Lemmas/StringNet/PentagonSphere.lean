import Canon.Lemmas.StringNet.Walk

/-!
# A pentagon on the sphere

The sphere cut by a pentagon into two faces with five sides each, as a combinatorial map, with
an orientation of its edges and the walks along its two faces.

## Main definitions and results

* `CombinatorialMapB.pentagonSphere`: the combinatorial map.
* `StringNet.pentagonSphereOrientation`: the orientation of its edges along the inner face.
* `StringNet.walk_pentagonSphere_zero`, `StringNet.walk_pentagonSphere_five`: the sides of
  the two faces.
-/

namespace CombinatorialMapB

/-- A pentagon on the sphere: five vertices, five edges and two faces. The darts `0, …, 4` run
counterclockwise along the sides of the face `0`, the dart `i` from the vertex `i` to the next
one; the darts `5, …, 9` are their other ends and are the sides of the face `1`, in the order
`5, 9, 8, 7, 6`. -/
def pentagonSphere : CombinatorialMapB (Fin 10) (Fin 5) (Fin 5) (Fin 2) :=
  ofTables ⟨![9, 5, 6, 7, 8, 1, 2, 3, 4, 0], ![9, 5, 6, 7, 8, 1, 2, 3, 4, 0], by decide,
      by decide⟩
    ⟨![5, 6, 7, 8, 9, 0, 1, 2, 3, 4], ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4], by decide, by decide⟩
    ![0, 1, 2, 3, 4, 1, 2, 3, 4, 0] ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1] 10
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end CombinatorialMapB

namespace StringNet

open CombinatorialMapB

/-- The orientation of the edges of the pentagon on the sphere with positive darts
`0, …, 4`, the sides of the face `0`. -/
def pentagonSphereOrientation : Orientation pentagonSphere :=
  ⟨![true, true, true, true, true, false, false, false, false, false], by decide⟩

/-- The inner face of the pentagon on the sphere has the sides `0, 1, 2, 3, 4`. -/
theorem walk_pentagonSphere_zero : walk pentagonSphere 0 = [0, 1, 2, 3, 4] := by
  rw [walk_eq_iterate (n := 5) pentagonSphere (by norm_num) (by decide) (by decide)]
  decide

/-- The outer face of the pentagon on the sphere has the sides `5, 9, 8, 7, 6`. -/
theorem walk_pentagonSphere_five : walk pentagonSphere 5 = [5, 9, 8, 7, 6] := by
  rw [walk_eq_iterate (n := 5) pentagonSphere (by norm_num) (by decide) (by decide)]
  decide

end StringNet
