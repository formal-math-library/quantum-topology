/-
The coloured points of the figures of ribbon diagrams over the square.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Coloured points of figures

A figure in the cube records the points of its ribbons with tangent and framing directions.
Forgetting the directions leaves the set of its coloured points, which is enough to tell on
which side a ribbon passes, in which half of the cube a part of a figure lies, and where a
ribbon ends. This file computes the coloured points of the figures that the structure morphisms
of ribbon diagrams over the square are built from.

## Main definitions

* `RibbonGraphB.Figure.points`: the coloured points of a figure.
-/

universe v u

open CategoryTheory Set

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The coloured points of a figure: the positions of the points of its ribbons, each with its
colour. -/
def Figure.points (T : Figure C) : Set ((ℝ × ℝ × ℝ) × C) :=
  (fun z => (z.1, z.2.2.2)) '' T.1

/-- The coloured points of a union of two figures. -/
theorem Figure.points_sup (S T : Figure C) : (S ⊔ T).points = S.points ∪ T.points :=
  image_union _ _ _

/-- The coloured points of a union of a family of figures. -/
theorem Figure.points_iSup {ι : Sort*} (T : ι → Figure C) :
    (⨆ i, T i).points = ⋃ i, (T i).points := by
  rw [Figure.points, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  rfl

/-- The coloured points of the image of a figure under a map of space are moved by the map. -/
theorem Figure.points_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (T.map h).points = (fun w => (h w.1, w.2)) '' T.points := by
  simp only [Figure.points, Figure.map, image_image]

/-- The coloured points of the vertical ribbons over an object. -/
theorem Boundary.points_cylinder (A : Boundary C) :
    A.cylinder.points =
      {w | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, w = ((a.1.1, a.1.2, t), a.2.2.1)} := by
  ext w
  simp only [Figure.points, Boundary.cylinder, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, z, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The coloured points of the tube of an object carried along a path of blocks: over each
point of the object, at each height, the point moved by the block of that height. -/
theorem Boundary.points_tubeFigure (A : Boundary C) (P : ℝ → Block) :
    (A.tubeFigure P).points =
      {w | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1,
        w = ((((P t).app a.1).1, ((P t).app a.1).2, t), a.2.2.1)} := by
  rw [Boundary.tubeFigure, Figure.points_map, Boundary.points_cylinder]
  ext w
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨_, ⟨a, ha, t, ht, rfl⟩, rfl⟩

/-- The coloured points of the ribbon along an arc. -/
theorem points_arcFigure (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C) :
    (arcFigure top c p v σ X).points = (fun s => (arc top c p s, X)) '' Icc (0 : ℝ) 1 := by
  ext w
  simp only [Figure.points, arcFigure, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The coloured points of the arcs over an object. -/
theorem Boundary.points_arcsFigure (top : Bool) (c : ℝ) (A : Boundary C) :
    (A.arcsFigure top c).points =
      {w | ∃ a ∈ A.pts, ∃ s ∈ Icc (0 : ℝ) 1, w = (arc top c a.1 s, a.2.2.1)} := by
  rw [Boundary.arcsFigure, Figure.points_iSup]
  ext w
  simp only [Figure.points_iSup, points_arcFigure, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, s, hs, rfl⟩
    exact ⟨a, ha, s, hs, rfl⟩
  · rintro ⟨a, ha, s, hs, rfl⟩
    exact ⟨a, ha, s, hs, rfl⟩

/-- At the height `1 / 3` the path of a crossing has compressed its block into the half that it
crosses through. -/
theorem Block.cross_third (h m m' : Block) : Block.cross h m m' (1 / 3) = h.comp m := by
  rw [Block.cross, Block.slide3_of_le (by norm_num),
    smoothStep_of_ge (by norm_num) (by norm_num)]
  simp

end RibbonGraphB
