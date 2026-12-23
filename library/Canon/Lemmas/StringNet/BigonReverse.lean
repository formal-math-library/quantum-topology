import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.StringNet.Transition

/-!
# Moves that turn an edge around

A sequence of elementary moves can change the orientation of an edge of a cell decomposition
and leave the decomposition as it is. On the sphere with two vertices and two edges, add a
third edge next to one of the two, so that the two bound a face with two sides; add a fourth
edge across that face and erase it from its other side, which moves the first side of the face
from the new edge to the old one; then erase the old edge. The new edge takes the place of the
old one, and it may have the other orientation.

## Main statements

* `CombinatorialMapB.quadSphere_isEdgeErasure_thetaSphere_seven`,
  `CombinatorialMapB.thetaSphere_isEdgeErasure_bigonSphere_three`: two erasures of an edge.
* `StringNet.exists_isTransition_bigonSphere_reverse`: the sequence of four moves.
-/

namespace CombinatorialMapB

/-- Erasing the edge of the dart `7` of four edges between two vertices, the other dart of the
edge of the dart `3`, gives the theta graph on the sphere. -/
theorem quadSphere_isEdgeErasure_thetaSphere_seven :
    quadSphere.IsEdgeErasure thetaSphere ![0, 1, 2, 4, 5, 6] 7 :=
  IsEdgeErasure.of_checks _ _ _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Erasing the edge of the dart `3` of the theta graph on the sphere gives two edges between
two vertices, whose darts `0, 1, 2, 3` are the darts `2, 1, 5, 4` of the theta graph. -/
theorem thetaSphere_isEdgeErasure_bigonSphere_three :
    thetaSphere.IsEdgeErasure bigonSphere ![2, 1, 5, 4] 3 :=
  IsEdgeErasure.of_checks _ _ _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

end CombinatorialMapB

namespace StringNet

universe w v u

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

/-- The orientation of the theta graph on the sphere with positive darts `0`, `4` and `5`. -/
def thetaReverseOrientation : Orientation thetaSphere :=
  ⟨![true, false, false, false, true, true], by decide⟩

/-- The orientation of four edges between two vertices of the sphere with positive darts `0`,
`3`, `5` and `6`. -/
def quadReverseOrientation : Orientation quadSphere :=
  ⟨![true, false, false, true, false, true, true, false], by decide⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- On the sphere with two vertices and two edges, a sequence of four moves joins the
decomposition with positive darts `0` and `3` to the same decomposition with positive darts
`2` and `3`, with the same first sides `0` and `2` of the two faces: the edge of the darts `0`
and `2` is turned around. The moves add the edge of the dart `2` of the theta graph, add a
fourth edge across the face between it and the edge of the dart `0`, erase the fourth edge
from its other side, and erase the edge of the dart `0` of the theta graph. -/
theorem exists_isTransition_bigonSphere_reverse :
    ∃ f R, IsTransition k (C := C) r Dg bigonSphere ⟨![true, false, false, true], by decide⟩
      ⟨![0, 2], by decide⟩ bigonSphere ⟨![false, false, true, true], by decide⟩
      ⟨![0, 2], by decide⟩ f R := by
  have h1 := IsTransition.addEdge (Dg := Dg) thetaSphere_isEdgeErasure_bigonSphere
    (o₁ := ⟨![true, false, false, true], by decide⟩) (o₂ := thetaReverseOrientation)
    (base₁ := ⟨![0, 2], by decide⟩) (base₂ := ⟨![0, 5, 2], by decide⟩) (by decide) (by decide)
    (by decide) (by decide) (IsTransition.refl (k := k) (C := C) (r := r))
  have h2 := IsTransition.addEdge (Dg := Dg) quadSphere_isEdgeErasure_thetaSphere_seven
    (o₁ := thetaReverseOrientation) (o₂ := quadReverseOrientation)
    (base₁ := ⟨![0, 5, 2], by decide⟩) (base₂ := ⟨![0, 6, 7, 3], by decide⟩) (by decide)
    (by decide) (by decide) (by decide) h1
  have h3 := IsTransition.eraseEdge (Dg := Dg) quadSphere_isEdgeErasure_thetaSphere
    (o₁ := quadReverseOrientation) (o₂ := thetaReverseOrientation)
    (base₁ := ⟨![0, 6, 7, 3], by decide⟩) (base₂ := ⟨![0, 5, 3], by decide⟩) (by decide)
    (by decide) (by decide) (by decide) h2
  have h4 := IsTransition.eraseEdge (Dg := Dg) thetaSphere_isEdgeErasure_bigonSphere_three
    (o₁ := thetaReverseOrientation) (o₂ := ⟨![false, false, true, true], by decide⟩)
    (base₁ := ⟨![0, 5, 3], by decide⟩) (base₂ := ⟨![0, 2], by decide⟩) (by decide) (by decide)
    (by decide) (by decide) h3
  exact ⟨_, _, h4⟩

end StringNet
