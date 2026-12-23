/-
The coloured words of a centred boundary, and the colours admitted by the class of the tangles of
a ribbon diagram without coupons.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.RibbonGraph.Eval.Objects
import Canon.Lemmas.Tangle.Coloured.Classes

/-!
# The colours of the tangles of a diagram without coupons

The points of a boundary of ribbon diagrams, read in order, give a word of colours with
directions (`RibbonGraphB.Boundary.colWord`). For a centred boundary its directions form the word
of directions of the boundary, and the class of the tangles of a diagram without coupons between
centred boundaries admits the colours of the bottom on its lower line and the colours of the top
on its upper line: colour every string by the colour of its ribbon.

* `RibbonGraphB.Boundary.colWord`: the word of colours with directions of a boundary.
* `RibbonGraphB.Boundary.IsCentred.signs_eq`: its directions, for a centred boundary.
* `RibbonGraphB.Diagram.admits_tangleClass`: the class of the tangles of a diagram admits the
  colours of the bottom and of the top.
* `RibbonGraphB.Diagram.noCircles_tangleClass`: it has no closed component when the diagram has
  no annular ribbon.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Boundary

/-- The word of colours with directions of a boundary: the colours and the directions of its
points, in the order in which the points are read. -/
noncomputable def colWord (A : Boundary C) : List (C × Bool) :=
  A.pointList.map fun a => (a.2.2.1, a.2.2.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The word of a boundary without points is empty. -/
@[simp]
theorem colWord_empty : (empty : Boundary C).colWord = [] := by
  rw [colWord, pointList_empty]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The word of a boundary with a single point has one letter. -/
theorem colWord_of_pts_eq_singleton {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : A.pts = {a}) : A.colWord = [(a.2.2.1, a.2.2.2)] := by
  rw [colWord, pointList_of_pts_eq_singleton h]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The word of a juxtaposition is the concatenation of the words. -/
theorem colWord_tensor (A B : Boundary C) : (A.tensor B).colWord = A.colWord ++ B.colWord := by
  rw [colWord, pointList_tensor, List.map_append, List.map_map, List.map_map]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a centred boundary are read by increasing second coordinate. -/
theorem IsCentred.pairwise_pointList {A : Boundary C} (hA : A.IsCentred) :
    A.pointList.Pairwise fun a a' => a.1.2 < a'.1.2 := by
  refine A.pairwise_pointList.imp_of_mem ?_
  rintro a a' ha ha' (h | ⟨-, h⟩)
  · exact h
  · rw [(hA a (A.mem_pointList.1 ha)).1, (hA a' (A.mem_pointList.1 ha')).1] at h
    exact absurd h (lt_irrefl _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The directions of the word of colours of a centred boundary form its word of directions. -/
theorem IsCentred.signs_eq {A : Boundary C} (hA : A.IsCentred) :
    A.signs = A.colWord.map Prod.snd := by
  rw [A.signs_eq_map (fun a => A.mem_pointList) hA.pairwise_pointList, colWord, List.map_map]
  rfl

end Boundary

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
  (hB : B.IsCentred)

/-- **The colours of the tangles of a diagram.** The class of the tangles of a diagram without
coupons between centred boundaries admits the colours of the bottom on its lower line and the
colours of the top on its upper line: every string has the colour of its ribbon. -/
theorem admits_tangleClass :
    (D.tangleClass h0 hA hB).Admits (A.colWord.map Prod.fst) (B.colWord.map Prod.fst) := by
  have : Nonempty C := ⟨𝟙_ C⟩
  refine (TangleB.FramedHom.isClassOf_mk _ _).admits_iff.2 ?_
  rw [TangleB.admits_iff_exists_colWord]
  refine ⟨fun i => D.colouring.ribbon (D.graph.arcEquiv i).1, ?_, ?_⟩
  · have h := D.map_ends_eq_map_points h0 hA hB D.graph.arcEquiv D.graph.circleEquiv false
      (TangleB.mem_faceEnds _ false) (TangleB.pairwise_faceEnds _ false)
      (fun a => A.mem_pointList) hA.pairwise_pointList
    exact congrArg (List.map Prod.fst) h
  · have h := D.map_ends_eq_map_points h0 hA hB D.graph.arcEquiv D.graph.circleEquiv true
      (TangleB.mem_faceEnds _ true) (TangleB.pairwise_faceEnds _ true)
      (fun a => B.mem_pointList) hB.pairwise_pointList
    exact congrArg (List.map Prod.fst) h

/-- The class of the tangles of a diagram without coupons and without annular ribbons has no
closed component. -/
theorem noCircles_tangleClass (h : ∀ r, D.graph.annular r = false) :
    (D.tangleClass h0 hA hB).NoCircles := by
  have key : ∀ (c : ℕ) (T : FramedTangleB D.graph.numArcs c), c = 0 →
      (D.tangleClass h0 hA hB).IsClassOf T → (D.tangleClass h0 hA hB).NoCircles := by
    rintro c T rfl hT
    exact ⟨_, T, hT⟩
  refine key _ (D.tangle h0 hA hB) ?_ (TangleB.FramedHom.isClassOf_mk _ _)
  unfold RibbonGraphB.numCircles
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun r => by simpa [h r.1] using r.2⟩

end Diagram

end RibbonGraphB
