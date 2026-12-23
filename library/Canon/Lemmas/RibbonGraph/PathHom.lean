/-
The morphisms of ribbon diagrams over the square given by vertical ribbons carried along paths
of block configurations (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.SlideMaps

/-!
# Morphisms given by paths of block configurations

The vertical ribbons over a family of objects carried along a path of block configurations form
a diagram, hence a morphism of the category of ribbon diagrams. It depends only on the homotopy
class of the path, the concatenation of paths gives the composite, and a constant path gives the
identity.

## Main definitions and results

* `RibbonGraphB.RibbonCat.pathHom`: the morphism given by a path of block configurations.
* `RibbonGraphB.RibbonCat.pathHom_congr`: homotopic paths give the same morphism.
* `RibbonGraphB.RibbonCat.stackHom_pathHom`: the composite of the morphisms of two paths is the
  morphism of any path homotopic to their concatenation.
* `RibbonGraphB.RibbonCat.pathHom_const`: a constant path gives the identity.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

/-- Isomorphic diagrams give the same morphism. -/
theorem Diagram.toHom_eq_of_isomorphic {A B : Boundary C} {E E' : Diagram A B}
    (h : E.Isomorphic E') : E.toHom k = E'.toHom k := by
  unfold Diagram.toHom
  rw [Quot.sound h]

/-- Diagrams with the same figure give the same morphism. -/
theorem Diagram.toHom_eq_of_figure_eq {A B : Boundary C} {E E' : Diagram A B}
    (h : E'.figure = E.figure) : E.toHom k = E'.toHom k :=
  Diagram.toHom_eq_of_isomorphic k (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq h))

namespace RibbonCat

variable {κ : Type} [Fintype κ] (A : κ → Boundary C) {P Q R : ℝ → κ → Block}
  {X Y Z : Boundary C}

/-- The morphism given by a path of block configurations: the class of the diagrams that
consist of the vertical ribbons over the objects of a family, carried along the path. Its source
is any object whose points are the points of the family moved by the blocks at the start of the
path, and its target any object whose points are those points moved by the blocks at the end. -/
def pathHom (hP : Block.IsPath P) (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) : RibbonCat.Hom k X Y :=
  (Classical.choose (exists_diagram_tubeFigure A hP X Y hX hY)).toHom k

variable {A}

/-- The morphism given by a path is the morphism of every diagram that consists of the vertical
ribbons carried along the path. -/
theorem pathHom_eq (hP : Block.IsPath P)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) {E : Diagram X Y}
    (hE : E.figure = ⨆ j, (A j).tubeFigure fun t => P t j) :
    pathHom k A hP hX hY = E.toHom k :=
  Diagram.toHom_eq_of_figure_eq k
    (hE.trans (Classical.choose_spec (exists_diagram_tubeFigure A hP X Y hX hY)).symm)

/-- Homotopic paths of block configurations give the same morphism. -/
theorem pathHom_congr (hP : Block.IsPath P) (hQ : Block.IsPath Q) (h : Block.Homotopic P Q)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hX' : X.pts = ⋃ j, Boundary.movePt (Q 0 j) '' (A j).pts)
    (hY' : Y.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (A j).pts) :
    pathHom k A hP hX hY = pathHom k A hQ hX' hY' := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A hP X Y hX hY
  obtain ⟨E', hE'⟩ := exists_diagram_tubeFigure A hQ X Y hX' hY'
  rw [pathHom_eq k hP hX hY hE, pathHom_eq k hQ hX' hY' hE']
  exact Diagram.toHom_eq_of_isomorphic k (isomorphic_tubes (fun j => Relation.EqvGen.refl _) hP h
    hX hY (hE.trans (Boundary.iSup_tubeFigure_eq A P))
    (hE'.trans (Boundary.iSup_tubeFigure_eq A Q)))

/-- The composite of the morphisms given by two paths of block configurations, the second of
which starts where the first ends, is the morphism given by any path homotopic to their
concatenation. -/
theorem stackHom_pathHom (hP : Block.IsPath P) (hQ : Block.IsPath Q) (hR : Block.IsPath R)
    (hPQ : P 1 = Q 0) (h : Block.Homotopic (Block.concat P Q) R)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hY' : Y.pts = ⋃ j, Boundary.movePt (Q 0 j) '' (A j).pts)
    (hZ : Z.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (A j).pts)
    (hX' : X.pts = ⋃ j, Boundary.movePt (R 0 j) '' (A j).pts)
    (hZ' : Z.pts = ⋃ j, Boundary.movePt (R 1 j) '' (A j).pts) :
    stackHom k (pathHom k A hP hX hY) (pathHom k A hQ hY' hZ) = pathHom k A hR hX' hZ' := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A hP X Y hX hY
  obtain ⟨E', hE'⟩ := exists_diagram_tubeFigure A hQ Y Z hY' hZ
  obtain ⟨E'', hE''⟩ := exists_diagram_tubeFigure A hR X Z hX' hZ'
  obtain ⟨S, hS⟩ := E.exists_isStack E'
  rw [pathHom_eq k hP hX hY hE, pathHom_eq k hQ hY' hZ hE', pathHom_eq k hR hX' hZ' hE'',
    stackHom_toHom k hS]
  exact Diagram.toHom_eq_of_isomorphic k
    (isomorphic_stack_tubeFigure A hP hQ hPQ h hX hZ hE hE' hS hE'')

/-- The morphism given by a constant path of block configurations is the identity. -/
theorem pathHom_const {c : κ → Block} (hc : Block.IsConfig c)
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts) :
    pathHom k A (Block.isPath_const hc) hX hX = idHom k X := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A (Block.isPath_const hc) X X hX hX
  rw [pathHom_eq k (Block.isPath_const hc) hX hX hE]
  exact (idHom_eq k (Diagram.isVertical_of_tubes_const
    (fun j => (A j).isVertical_cylinderDiagram) c hX
    (hE.trans (Boundary.iSup_tubeFigure_eq A fun _ => c)))).symm

/-! ### Straight slides between configurations of strips -/

section Slide

variable {n : ℕ} (A : Fin n → Boundary C) {c c' c'' : Fin n → Block} {X Y Z : Boundary C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the family at the start of a straight slide. -/
theorem pts_slide_zero (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts) :
    X.pts = ⋃ j, Boundary.movePt (Block.slide (c j) (c' j) 0) '' (A j).pts := by
  simpa only [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] using hX

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the family at the end of a straight slide. -/
theorem pts_slide_one (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) :
    Y.pts = ⋃ j, Boundary.movePt (Block.slide (c j) (c' j) 1) '' (A j).pts := by
  simpa only [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)] using hY

/-- The morphism given by the straight slide from a configuration of strips to another: the
class of the diagrams of vertical ribbons over a family of objects, each carried along the
straight path of blocks from its strip in the first configuration to its strip in the second. -/
def slideHom (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) : RibbonCat.Hom k X Y :=
  pathHom k A (Block.isPath_slide_of_isStrip hc hc') (pts_slide_zero A hX) (pts_slide_one A hY)

variable {A}

/-- The morphism given by a straight slide is the morphism of every diagram that consists of
the vertical ribbons carried along the slide. -/
theorem slideHom_eq (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) {E : Diagram X Y}
    (hE : E.figure = ⨆ j, (A j).tubeFigure (Block.slide (c j) (c' j))) :
    slideHom k A hc hc' hX hY = E.toHom k :=
  pathHom_eq k _ _ _ hE

/-- There is a diagram that consists of the vertical ribbons carried along a straight slide. -/
theorem exists_diagram_slide (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) :
    ∃ E : Diagram X Y, E.figure = ⨆ j, (A j).tubeFigure (Block.slide (c j) (c' j)) :=
  exists_diagram_tubeFigure A (Block.isPath_slide_of_isStrip hc hc') X Y (pts_slide_zero A hX)
    (pts_slide_one A hY)

/-- The composite of two straight slides is the straight slide from the first configuration to
the last. -/
theorem stackHom_slideHom (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hc'' : Block.IsStrip c'') (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts)
    (hZ : Z.pts = ⋃ j, Boundary.movePt (c'' j) '' (A j).pts) :
    stackHom k (slideHom k A hc hc' hX hY) (slideHom k A hc' hc'' hY hZ) =
      slideHom k A hc hc'' hX hZ := by
  have hP := Block.isPath_slide_of_isStrip hc hc'
  have hQ := Block.isPath_slide_of_isStrip hc' hc''
  have hR := Block.isPath_slide_of_isStrip hc hc''
  have hPQ : (fun j => Block.slide (c j) (c' j) 1) = fun j => Block.slide (c' j) (c'' j) 0 := by
    funext j
    rw [Block.slide_of_ge (by norm_num), Block.slide_of_le (by norm_num)]
  refine stackHom_pathHom k hP hQ hR hPQ ?_ _ _ _ _ _ _
  refine Block.homotopic_of_isStrip (hP.concat hQ hPQ) hR ?_ ?_
    (Block.isStrip_concat hP hQ hPQ (hc.slide hc') (hc'.slide hc'')) (hc.slide hc'')
  · rw [Block.concat_zero _ hQ]
    funext j
    rw [Block.slide_of_le (by norm_num), Block.slide_of_le (by norm_num)]
  · rw [Block.concat_one hP hPQ]
    funext j
    rw [Block.slide_of_ge (by norm_num), Block.slide_of_ge (by norm_num)]

/-- The straight slide from a configuration of strips to itself is the identity. -/
theorem slideHom_self (hc : Block.IsStrip c)
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts) :
    slideHom k A hc hc hX hX = idHom k X := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A (Block.isPath_const hc.isConfig) X X hX hX
  have hE' : E.figure = ⨆ j, (A j).tubeFigure (Block.slide (c j) (c j)) := by
    rw [hE]
    refine iSup_congr fun j => ?_
    congr 1
    funext t
    rw [Block.slide_self]
  rw [slideHom_eq k hc hc hX hX hE', ← pathHom_eq k (Block.isPath_const hc.isConfig) hX hX hE,
    pathHom_const k hc.isConfig]

end Slide

end RibbonCat

end RibbonGraphB

end
