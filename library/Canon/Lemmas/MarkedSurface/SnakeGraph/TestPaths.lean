/-
Paths of triangles through small side patterns.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.TestTriangles
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.SnakeGraph.CrossingPath

/-!
# Test paths of triangles

The labelled sides of the pentagon cut by two chords, run through in both directions. The middle
triangle is left by the side after the entry side in one direction and before it in the other.
A third path winds twice around the inner side of a self-folded triangle. A fourth runs through a
self-folded triangle inside a bigon, crossing the loop, the inner side and the loop again between
the two sides of the bigon.
-/

noncomputable section

namespace MarkedSurface.TestTriangles

/-- From the first triangle to the third: the middle one is left by the side after its entry. -/
def forwardPath : CrossingPath pentagonSides 2 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := fun j => (![0, 1, 2] : Fin 3 → Fin 3) j
  exit := ![1, 0]
  entry := ![2, 2]
  label := ![1, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> simp
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

/-- From the third triangle to the first: the middle one is left by the side before its entry. -/
def backwardPath : CrossingPath pentagonSides 2 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := fun j => (![2, 1, 0] : Fin 3 → Fin 3) j
  exit := ![2, 2]
  entry := ![0, 1]
  label := ![0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> simp
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

/-- Twice across the inner side of a self-folded triangle: one arc carries all the crossings and
all but the boundary sides of the tiles. -/
def windingPath : CrossingPath foldedSides 2 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := fun _ => 0
  exit := fun _ => 1
  entry := fun _ => 2
  label := fun _ => 0
  side_exit _ := rfl
  side_entry _ := rfl
  exit_ne_entry _ := by simp
  entry_ne_exit _ _ _ := by simp

/-- A bigon with sides `2`, `3` around a self-folded triangle with loop `1` and inner side `0`,
and a triangle outside each side of the bigon. -/
def bigonSides : Fin 4 → Fin 3 → Fin 4 ⊕ Fin 4 :=
  ![![Sum.inl 1, Sum.inl 0, Sum.inl 0], ![Sum.inl 2, Sum.inl 3, Sum.inl 1],
    ![Sum.inl 2, Sum.inr 0, Sum.inr 1], ![Sum.inl 3, Sum.inr 2, Sum.inr 3]]

/-- Across the bigon from one side to the other, around the puncture: a triple tile between two
further tiles. -/
def tripleTilePath : CrossingPath bigonSides 5 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![2, 1, 0, 0, 1, 3]
  exit := ![0, 2, 1, 0, 1]
  entry := ![0, 0, 2, 2, 0]
  label := ![2, 1, 0, 1, 3]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

end MarkedSurface.TestTriangles

end
