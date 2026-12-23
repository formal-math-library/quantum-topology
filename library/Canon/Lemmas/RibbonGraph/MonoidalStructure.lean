/-
The monoidal structure of the category of coloured ribbon diagrams over the square: associator,
unitors, their naturality, the pentagon and the triangle (Cooke, Excision of skein categories
and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.TubeAlgebra

/-!
# The monoidal structure of juxtaposition

The associator and the unitors of the juxtaposition of ribbon diagrams are the straight slides
between the configurations of strips in which the tensor factors sit. This file defines them
as morphisms, proves that they are invertible and natural and that they satisfy the pentagon
and the triangle identities, and assembles the monoidal structure.

## Main definitions and results

* `RibbonGraphB.RibbonCat.assocHom`, `RibbonGraphB.RibbonCat.leftUnitorHom`,
  `RibbonGraphB.RibbonCat.rightUnitorHom`: the associator and the unitors.
* `RibbonGraphB.RibbonCat.pentagon`, `RibbonGraphB.RibbonCat.triangle`: the coherence identities.
* `RibbonGraphB.RibbonCat.monoidalCategory`: the monoidal structure of juxtaposition.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The places of three tensor factors in `(A ⊗ B) ⊗ D` form a configuration of strips. -/
theorem isStrip_assoc_source : IsStrip ![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] :=
  ⟨isRect_assoc_source, fun _ _ h => yBelow_assoc_source h⟩

/-- The places of three tensor factors in `A ⊗ (B ⊗ D)` form a configuration of strips. -/
theorem isStrip_assoc_target : IsStrip ![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] :=
  ⟨isRect_assoc_target, fun _ _ h => yBelow_assoc_target h⟩

/-- The places of four tensor factors in `((W ⊗ X) ⊗ Y) ⊗ Z` form a configuration of strips. -/
theorem isStrip_pentagon₁ : IsStrip ![lHalf.comp (lHalf.comp lHalf),
    lHalf.comp (lHalf.comp rHalf), lHalf.comp rHalf, rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The places of four tensor factors in `(W ⊗ (X ⊗ Y)) ⊗ Z` form a configuration of strips. -/
theorem isStrip_pentagon₂ : IsStrip ![lHalf.comp lHalf, lHalf.comp (rHalf.comp lHalf),
    lHalf.comp (rHalf.comp rHalf), rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The places of four tensor factors in `W ⊗ ((X ⊗ Y) ⊗ Z)` form a configuration of strips. -/
theorem isStrip_pentagon₃ : IsStrip ![lHalf, rHalf.comp (lHalf.comp lHalf),
    rHalf.comp (lHalf.comp rHalf), rHalf.comp rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The places of four tensor factors in `W ⊗ (X ⊗ (Y ⊗ Z))` form a configuration of strips. -/
theorem isStrip_pentagon₄ : IsStrip ![lHalf, rHalf.comp lHalf, rHalf.comp (rHalf.comp lHalf),
    rHalf.comp (rHalf.comp rHalf)] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The places of four tensor factors in `(W ⊗ X) ⊗ (Y ⊗ Z)` form a configuration of strips. -/
theorem isStrip_pentagon₅ : IsStrip ![lHalf.comp lHalf, lHalf.comp rHalf, rHalf.comp lHalf,
    rHalf.comp rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The places of two tensor factors in `(X ⊗ 𝟙) ⊗ Y` form a configuration of strips. -/
theorem isStrip_triangle₁ : IsStrip ![lHalf.comp lHalf, rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h
    simp only [lHalf, rHalf, comp_rect]
    norm_num [YBelow, rect]

/-- The places of two tensor factors in `X ⊗ (𝟙 ⊗ Y)` form a configuration of strips. -/
theorem isStrip_triangle₂ : IsStrip ![lHalf, rHalf.comp rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at h
    simp only [lHalf, rHalf, comp_rect]
    norm_num [YBelow, rect]

/-- The two halves of the square form a configuration of strips. -/
theorem isStrip_halves : IsStrip ![lHalf, rHalf] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j
    · exact isRect_lHalf
    · exact isRect_rHalf
  · fin_cases i <;> fin_cases j <;> simp at h
    norm_num [YBelow, lHalf, rHalf, rect]

end Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Boundary

open Block

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `((W ⊗ X) ⊗ Y) ⊗ Z` are the points of the four factors moved to their
places. -/
theorem pts_pentagon₁ (W X Y Z : Boundary C) :
    (((W.tensor X).tensor Y).tensor Z).pts = ⋃ j : Fin 4, movePt (![lHalf.comp (lHalf.comp lHalf),
      lHalf.comp (lHalf.comp rHalf), lHalf.comp rHalf, rHalf] j) '' (![W, X, Y, Z] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_four]
  simp [tensor, image_union, image_movePt_comp, union_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `(W ⊗ (X ⊗ Y)) ⊗ Z` are the points of the four factors moved to their
places. -/
theorem pts_pentagon₂ (W X Y Z : Boundary C) :
    ((W.tensor (X.tensor Y)).tensor Z).pts = ⋃ j : Fin 4, movePt (![lHalf.comp lHalf,
      lHalf.comp (rHalf.comp lHalf), lHalf.comp (rHalf.comp rHalf), rHalf] j) ''
        (![W, X, Y, Z] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_four]
  simp [tensor, image_union, image_movePt_comp, union_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `W ⊗ ((X ⊗ Y) ⊗ Z)` are the points of the four factors moved to their
places. -/
theorem pts_pentagon₃ (W X Y Z : Boundary C) :
    (W.tensor ((X.tensor Y).tensor Z)).pts = ⋃ j : Fin 4, movePt (![lHalf,
      rHalf.comp (lHalf.comp lHalf), rHalf.comp (lHalf.comp rHalf), rHalf.comp rHalf] j) ''
        (![W, X, Y, Z] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_four]
  simp [tensor, image_union, image_movePt_comp, union_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `W ⊗ (X ⊗ (Y ⊗ Z))` are the points of the four factors moved to their
places. -/
theorem pts_pentagon₄ (W X Y Z : Boundary C) :
    (W.tensor (X.tensor (Y.tensor Z))).pts = ⋃ j : Fin 4, movePt (![lHalf, rHalf.comp lHalf,
      rHalf.comp (rHalf.comp lHalf), rHalf.comp (rHalf.comp rHalf)] j) ''
        (![W, X, Y, Z] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_four]
  simp [tensor, image_union, image_movePt_comp, union_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `(W ⊗ X) ⊗ (Y ⊗ Z)` are the points of the four factors moved to their
places. -/
theorem pts_pentagon₅ (W X Y Z : Boundary C) :
    ((W.tensor X).tensor (Y.tensor Z)).pts = ⋃ j : Fin 4, movePt (![lHalf.comp lHalf,
      lHalf.comp rHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) '' (![W, X, Y, Z] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_four]
  simp [tensor, image_union, image_movePt_comp, union_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `𝟙 ⊗ A` are the points of `A` moved into the second half of the square. -/
theorem empty_tensor_pts (A : Boundary C) :
    (empty.tensor A).pts = ⋃ _ : Fin 1, movePt rHalf '' A.pts := by
  simp [tensor, empty, iUnion_const]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `A ⊗ 𝟙` are the points of `A` moved into the first half of the square. -/
theorem tensor_empty_pts (A : Boundary C) :
    (A.tensor empty).pts = ⋃ _ : Fin 1, movePt lHalf '' A.pts := by
  simp [tensor, empty, iUnion_const]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `(X ⊗ 𝟙) ⊗ Y` are the points of the two factors moved to their places. -/
theorem pts_triangle₁ (X Y : Boundary C) :
    ((X.tensor empty).tensor Y).pts =
      ⋃ j : Fin 2, movePt (![lHalf.comp lHalf, rHalf] j) '' (![X, Y] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_two]
  simp [tensor, empty, image_movePt_comp]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `X ⊗ (𝟙 ⊗ Y)` are the points of the two factors moved to their places. -/
theorem pts_triangle₂ (X Y : Boundary C) :
    (X.tensor (empty.tensor Y)).pts =
      ⋃ j : Fin 2, movePt (![lHalf, rHalf.comp rHalf] j) '' (![X, Y] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_two]
  simp [tensor, empty, image_movePt_comp]

end Boundary

/-- The family of three diagrams. -/
def Diagram.triple {A₁ B₁ A₂ B₂ A₃ B₃ : Boundary C} (F₁ : Diagram A₁ B₁) (F₂ : Diagram A₂ B₂)
    (F₃ : Diagram A₃ B₃) : ∀ j : Fin 3, Diagram (![A₁, A₂, A₃] j) (![B₁, B₂, B₃] j)
  | 0 => F₁
  | 1 => F₂
  | 2 => F₃

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-! ### The associator and the unitors -/

/-- The associator: the three tensor factors slide from their places in `(A ⊗ B) ⊗ D` to their
places in `A ⊗ (B ⊗ D)`. -/
def assocHom (A B D : Boundary C) :
    RibbonCat.Hom k ((A.tensor B).tensor D) (A.tensor (B.tensor D)) :=
  slideHom k ![A, B, D] Block.isStrip_assoc_source Block.isStrip_assoc_target
    (Boundary.tensor_tensor_pts A B D) (Boundary.tensor_tensor_pts' A B D)

/-- The inverse of the associator: the three tensor factors slide back. -/
def assocInvHom (A B D : Boundary C) :
    RibbonCat.Hom k (A.tensor (B.tensor D)) ((A.tensor B).tensor D) :=
  slideHom k ![A, B, D] Block.isStrip_assoc_target Block.isStrip_assoc_source
    (Boundary.tensor_tensor_pts' A B D) (Boundary.tensor_tensor_pts A B D)

/-- The associator is the morphism of every diagram whose figure is the figure of the
associator. -/
theorem assocHom_eq (A B D : Boundary C)
    {E : Diagram ((A.tensor B).tensor D) (A.tensor (B.tensor D))}
    (hE : E.figure = Boundary.assocFigure A B D) : assocHom k A B D = E.toHom k :=
  slideHom_eq k _ _ _ _ (hE.trans (Boundary.assocFigure_eq_iSup A B D))

/-- The associator followed by its inverse is the identity. -/
theorem stackHom_assocHom_assocInvHom (A B D : Boundary C) :
    stackHom k (assocHom k A B D) (assocInvHom k A B D) = idHom k _ := by
  rw [assocHom, assocInvHom, stackHom_slideHom, slideHom_self]

/-- The inverse of the associator followed by the associator is the identity. -/
theorem stackHom_assocInvHom_assocHom (A B D : Boundary C) :
    stackHom k (assocInvHom k A B D) (assocHom k A B D) = idHom k _ := by
  rw [assocHom, assocInvHom, stackHom_slideHom, slideHom_self]

/-- The left unitor: the object slides from the second half of the square to the whole
square. -/
def leftUnitorHom (A : Boundary C) : RibbonCat.Hom k (Boundary.empty.tensor A) A :=
  slideHom k (fun _ : Fin 1 => A) (Block.isStrip_single Block.isRect_rHalf)
    (Block.isStrip_single Block.isRect_one) (Boundary.empty_tensor_pts A) A.pts_eq_iUnion_one

/-- The inverse of the left unitor: the object slides from the whole square to its second
half. -/
def leftUnitorInvHom (A : Boundary C) : RibbonCat.Hom k A (Boundary.empty.tensor A) :=
  slideHom k (fun _ : Fin 1 => A) (Block.isStrip_single Block.isRect_one)
    (Block.isStrip_single Block.isRect_rHalf) A.pts_eq_iUnion_one (Boundary.empty_tensor_pts A)

/-- The left unitor is the morphism of every diagram whose figure is the figure of the left
unitor. -/
theorem leftUnitorHom_eq (A : Boundary C) {E : Diagram (Boundary.empty.tensor A) A}
    (hE : E.figure = A.tubeFigure (Block.slide Block.rHalf Block.one)) :
    leftUnitorHom k A = E.toHom k :=
  slideHom_eq k _ _ _ _ (hE.trans iSup_const.symm)

/-- The left unitor followed by its inverse is the identity. -/
theorem stackHom_leftUnitorHom_leftUnitorInvHom (A : Boundary C) :
    stackHom k (leftUnitorHom k A) (leftUnitorInvHom k A) = idHom k _ := by
  rw [leftUnitorHom, leftUnitorInvHom, stackHom_slideHom, slideHom_self]

/-- The inverse of the left unitor followed by the left unitor is the identity. -/
theorem stackHom_leftUnitorInvHom_leftUnitorHom (A : Boundary C) :
    stackHom k (leftUnitorInvHom k A) (leftUnitorHom k A) = idHom k _ := by
  rw [leftUnitorHom, leftUnitorInvHom, stackHom_slideHom, slideHom_self]

/-- The right unitor: the object slides from the first half of the square to the whole
square. -/
def rightUnitorHom (A : Boundary C) : RibbonCat.Hom k (A.tensor Boundary.empty) A :=
  slideHom k (fun _ : Fin 1 => A) (Block.isStrip_single Block.isRect_lHalf)
    (Block.isStrip_single Block.isRect_one) (Boundary.tensor_empty_pts A) A.pts_eq_iUnion_one

/-- The inverse of the right unitor: the object slides from the whole square to its first
half. -/
def rightUnitorInvHom (A : Boundary C) : RibbonCat.Hom k A (A.tensor Boundary.empty) :=
  slideHom k (fun _ : Fin 1 => A) (Block.isStrip_single Block.isRect_one)
    (Block.isStrip_single Block.isRect_lHalf) A.pts_eq_iUnion_one (Boundary.tensor_empty_pts A)

/-- The right unitor is the morphism of every diagram whose figure is the figure of the right
unitor. -/
theorem rightUnitorHom_eq (A : Boundary C) {E : Diagram (A.tensor Boundary.empty) A}
    (hE : E.figure = A.tubeFigure (Block.slide Block.lHalf Block.one)) :
    rightUnitorHom k A = E.toHom k :=
  slideHom_eq k _ _ _ _ (hE.trans iSup_const.symm)

/-- The right unitor followed by its inverse is the identity. -/
theorem stackHom_rightUnitorHom_rightUnitorInvHom (A : Boundary C) :
    stackHom k (rightUnitorHom k A) (rightUnitorInvHom k A) = idHom k _ := by
  rw [rightUnitorHom, rightUnitorInvHom, stackHom_slideHom, slideHom_self]

/-- The inverse of the right unitor followed by the right unitor is the identity. -/
theorem stackHom_rightUnitorInvHom_rightUnitorHom (A : Boundary C) :
    stackHom k (rightUnitorInvHom k A) (rightUnitorHom k A) = idHom k _ := by
  rw [rightUnitorHom, rightUnitorInvHom, stackHom_slideHom, slideHom_self]

/-! ### Juxtapositions and regroupings of slides -/

section Slides

variable {n n₁ n₂ : ℕ} {A : Fin n → Boundary C} {A₁ : Fin n₁ → Boundary C}
  {A₂ : Fin n₂ → Boundary C} {c c' : Fin n → Block} {c₁ c₁' : Fin n₁ → Block}
  {c₂ c₂' : Fin n₂ → Block} {X Y X₁ Y₁ X₂ Y₂ : Boundary C}

/-- Two straight slides over two families of objects give the same morphism when the vertical
ribbons carried along them form the same figure. -/
theorem slideHom_eq_of_figure (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hc₁ : Block.IsStrip c₁) (hc₁' : Block.IsStrip c₁')
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts)
    (hX₁ : X.pts = ⋃ j, Boundary.movePt (c₁ j) '' (A₁ j).pts)
    (hY₁ : Y.pts = ⋃ j, Boundary.movePt (c₁' j) '' (A₁ j).pts)
    (h : ⨆ j, (A j).tubeFigure (Block.slide (c j) (c' j)) =
      ⨆ j, (A₁ j).tubeFigure (Block.slide (c₁ j) (c₁' j))) :
    slideHom k A hc hc' hX hY = slideHom k A₁ hc₁ hc₁' hX₁ hY₁ :=
  pathHom_eq_of_figure k _ _ _ _ _ _ h

/-- The juxtaposition of two straight slides is the straight slide of a third family, when the
vertical ribbons carried along it form the juxtaposition of the figures of the first two. -/
theorem tensorHom_slideHom (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hc₁ : Block.IsStrip c₁) (hc₁' : Block.IsStrip c₁') (hc₂ : Block.IsStrip c₂)
    (hc₂' : Block.IsStrip c₂')
    (hX₁ : X₁.pts = ⋃ j, Boundary.movePt (c₁ j) '' (A₁ j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (c₁' j) '' (A₁ j).pts)
    (hX₂ : X₂.pts = ⋃ j, Boundary.movePt (c₂ j) '' (A₂ j).pts)
    (hY₂ : Y₂.pts = ⋃ j, Boundary.movePt (c₂' j) '' (A₂ j).pts)
    (hX : (X₁.tensor X₂).pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : (Y₁.tensor Y₂).pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts)
    (h : ⨆ j, (A j).tubeFigure (Block.slide (c j) (c' j)) =
      (⨆ j, (A₁ j).tubeFigure (Block.slide (c₁ j) (c₁' j))).map
          (Block.tube fun _ => Block.lHalf) ⊔
        (⨆ j, (A₂ j).tubeFigure (Block.slide (c₂ j) (c₂' j))).map
          (Block.tube fun _ => Block.rHalf)) :
    tensorHom k (slideHom k A₁ hc₁ hc₁' hX₁ hY₁) (slideHom k A₂ hc₂ hc₂' hX₂ hY₂) =
      slideHom k A hc hc' hX hY :=
  tensorHom_pathHom k _ _ _ _ _ _ _ _ _ h

end Slides

/-! ### The pentagon -/

/-- The associator of the first three of four objects, juxtaposed with the identity of the
fourth, is the slide of the four factors. -/
theorem tensorHom_assocHom_idHom (W X Y Z : Boundary C) :
    tensorHom k (assocHom k W X Y) (idHom k Z) =
      slideHom k ![W, X, Y, Z] Block.isStrip_pentagon₁ Block.isStrip_pentagon₂
        (Boundary.pts_pentagon₁ W X Y Z) (Boundary.pts_pentagon₂ W X Y Z) := by
  rw [idHom_eq_slideHom]
  unfold assocHom
  apply tensorHom_slideHom
  simp only [iSup_fin_four, iSup_fin_three, iSup_const, Figure.map_sup,
    Boundary.tubeFigure_slide_map, Matrix.cons_val, Block.comp_one]

/-- The associator of four objects with the middle two grouped is the slide of the four
factors. -/
theorem assocHom_tensor_middle (W X Y Z : Boundary C) :
    assocHom k W (X.tensor Y) Z =
      slideHom k ![W, X, Y, Z] Block.isStrip_pentagon₂ Block.isStrip_pentagon₃
        (Boundary.pts_pentagon₂ W X Y Z) (Boundary.pts_pentagon₃ W X Y Z) := by
  unfold assocHom
  apply slideHom_eq_of_figure
  simp only [iSup_fin_four, iSup_fin_three, Boundary.tubeFigure_tensor_slide,
    Matrix.cons_val, Block.comp_assoc, sup_assoc]

/-- The identity of the first of four objects, juxtaposed with the associator of the last
three, is the slide of the four factors. -/
theorem tensorHom_idHom_assocHom (W X Y Z : Boundary C) :
    tensorHom k (idHom k W) (assocHom k X Y Z) =
      slideHom k ![W, X, Y, Z] Block.isStrip_pentagon₃ Block.isStrip_pentagon₄
        (Boundary.pts_pentagon₃ W X Y Z) (Boundary.pts_pentagon₄ W X Y Z) := by
  rw [idHom_eq_slideHom]
  unfold assocHom
  apply tensorHom_slideHom
  simp only [iSup_fin_four, iSup_fin_three, iSup_const, Figure.map_sup,
    Boundary.tubeFigure_slide_map, Matrix.cons_val, Block.comp_one, sup_assoc]

/-- The associator of four objects with the first two grouped is the slide of the four
factors. -/
theorem assocHom_tensor_left (W X Y Z : Boundary C) :
    assocHom k (W.tensor X) Y Z =
      slideHom k ![W, X, Y, Z] Block.isStrip_pentagon₁ Block.isStrip_pentagon₅
        (Boundary.pts_pentagon₁ W X Y Z) (Boundary.pts_pentagon₅ W X Y Z) := by
  unfold assocHom
  apply slideHom_eq_of_figure
  simp only [iSup_fin_four, iSup_fin_three, Boundary.tubeFigure_tensor_slide,
    Matrix.cons_val, Block.comp_assoc, sup_assoc]

/-- The associator of four objects with the last two grouped is the slide of the four
factors. -/
theorem assocHom_tensor_right (W X Y Z : Boundary C) :
    assocHom k W X (Y.tensor Z) =
      slideHom k ![W, X, Y, Z] Block.isStrip_pentagon₅ Block.isStrip_pentagon₄
        (Boundary.pts_pentagon₅ W X Y Z) (Boundary.pts_pentagon₄ W X Y Z) := by
  unfold assocHom
  apply slideHom_eq_of_figure
  simp only [iSup_fin_four, iSup_fin_three, Boundary.tubeFigure_tensor_slide,
    Matrix.cons_val, Block.comp_assoc, sup_assoc]

/-- **The pentagon identity** for the associator of juxtaposition. -/
theorem pentagon (W X Y Z : Boundary C) :
    stackHom k (tensorHom k (assocHom k W X Y) (idHom k Z))
        (stackHom k (assocHom k W (X.tensor Y) Z) (tensorHom k (idHom k W) (assocHom k X Y Z))) =
      stackHom k (assocHom k (W.tensor X) Y Z) (assocHom k W X (Y.tensor Z)) := by
  rw [tensorHom_assocHom_idHom, assocHom_tensor_middle, tensorHom_idHom_assocHom,
    assocHom_tensor_left, assocHom_tensor_right, stackHom_slideHom, stackHom_slideHom,
    stackHom_slideHom]

/-! ### The triangle -/

/-- The associator with the unit object in the middle is the slide of the two outer
factors. -/
theorem assocHom_empty_middle (X Y : Boundary C) :
    assocHom k X Boundary.empty Y =
      slideHom k ![X, Y] Block.isStrip_triangle₁ Block.isStrip_triangle₂
        (Boundary.pts_triangle₁ X Y) (Boundary.pts_triangle₂ X Y) := by
  unfold assocHom
  apply slideHom_eq_of_figure
  simp only [iSup_fin_two, iSup_fin_three, Boundary.tubeFigure_empty, Matrix.cons_val,
    sup_bot_eq]

/-- The identity of an object juxtaposed with the left unitor of a second is the slide of the
two factors. -/
theorem tensorHom_idHom_leftUnitorHom (X Y : Boundary C) :
    tensorHom k (idHom k X) (leftUnitorHom k Y) =
      slideHom k ![X, Y] Block.isStrip_triangle₂ Block.isStrip_halves
        (Boundary.pts_triangle₂ X Y) (Boundary.tensor_pts_eq_iUnion X Y) := by
  rw [idHom_eq_slideHom]
  unfold leftUnitorHom
  apply tensorHom_slideHom
  simp only [iSup_fin_two, iSup_const, Boundary.tubeFigure_slide_map, Matrix.cons_val,
    Block.comp_one]

/-- The right unitor of an object juxtaposed with the identity of a second is the slide of the
two factors. -/
theorem tensorHom_rightUnitorHom_idHom (X Y : Boundary C) :
    tensorHom k (rightUnitorHom k X) (idHom k Y) =
      slideHom k ![X, Y] Block.isStrip_triangle₁ Block.isStrip_halves
        (Boundary.pts_triangle₁ X Y) (Boundary.tensor_pts_eq_iUnion X Y) := by
  rw [idHom_eq_slideHom]
  unfold rightUnitorHom
  apply tensorHom_slideHom
  simp only [iSup_fin_two, iSup_const, Boundary.tubeFigure_slide_map, Matrix.cons_val,
    Block.comp_one]

/-- **The triangle identity** for the associator and the unitors of juxtaposition. -/
theorem triangle (X Y : Boundary C) :
    stackHom k (assocHom k X Boundary.empty Y) (tensorHom k (idHom k X) (leftUnitorHom k Y)) =
      tensorHom k (rightUnitorHom k X) (idHom k Y) := by
  rw [assocHom_empty_middle, tensorHom_idHom_leftUnitorHom, tensorHom_rightUnitorHom_idHom,
    stackHom_slideHom]

/-! ### Naturality -/

/-- The associator is natural for the morphisms given by three diagrams. -/
theorem stackHom_tensorHom_assocHom_toHom {A₁ B₁ A₂ B₂ A₃ B₃ : Boundary C} (F₁ : Diagram A₁ B₁)
    (F₂ : Diagram A₂ B₂) (F₃ : Diagram A₃ B₃) :
    stackHom k (tensorHom k (tensorHom k (F₁.toHom k) (F₂.toHom k)) (F₃.toHom k))
        (assocHom k B₁ B₂ B₃) =
      stackHom k (assocHom k A₁ A₂ A₃)
        (tensorHom k (F₁.toHom k) (tensorHom k (F₂.toHom k) (F₃.toHom k))) := by
  obtain ⟨H, hH⟩ := F₁.exists_isTensor F₂
  obtain ⟨T, hT⟩ := H.exists_isTensor F₃
  obtain ⟨H', hH'⟩ := F₂.exists_isTensor F₃
  obtain ⟨T', hT'⟩ := F₁.exists_isTensor H'
  rw [tensorHom_toHom k hH, tensorHom_toHom k hT, tensorHom_toHom k hH', tensorHom_toHom k hT']
  have e : T.figure = _ := hT
  have e₁ : H.figure = _ := hH
  have e' : T'.figure = _ := hT'
  have e₁' : H'.figure = _ := hH'
  unfold assocHom
  refine stackHom_toHom_slideHom k (Diagram.triple F₁ F₂ F₃) _ _ _ _ _ _ ?_ ?_
  · rw [iSup_fin_three, e, e₁, Figure.map_sup,
      Figure.map_tube_tube contDiff_const contDiff_const,
      Figure.map_tube_tube contDiff_const contDiff_const]
    rfl
  · rw [iSup_fin_three, e', e₁', Figure.map_sup,
      Figure.map_tube_tube contDiff_const contDiff_const,
      Figure.map_tube_tube contDiff_const contDiff_const, sup_assoc]
    rfl

/-- **Naturality of the associator.** -/
theorem stackHom_tensorHom_assocHom {A₁ B₁ A₂ B₂ A₃ B₃ : Boundary C}
    (f₁ : RibbonCat.Hom k A₁ B₁) (f₂ : RibbonCat.Hom k A₂ B₂) (f₃ : RibbonCat.Hom k A₃ B₃) :
    stackHom k (tensorHom k (tensorHom k f₁ f₂) f₃) (assocHom k B₁ B₂ B₃) =
      stackHom k (assocHom k A₁ A₂ A₃) (tensorHom k f₁ (tensorHom k f₂ f₃)) := by
  induction f₁ using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | smul x₁ F₁ =>
    induction f₂ using hom_induction with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | smul x₂ F₂ =>
      induction f₃ using hom_induction with
      | zero => simp
      | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
      | smul x₃ F₃ =>
        simp only [map_smul, LinearMap.smul_apply, stackHom_tensorHom_assocHom_toHom]

/-- **Naturality of the left unitor.** -/
theorem stackHom_tensorHom_leftUnitorHom {A B : Boundary C} (f : RibbonCat.Hom k A B) :
    stackHom k (tensorHom k (idHom k Boundary.empty) f) (leftUnitorHom k B) =
      stackHom k (leftUnitorHom k A) f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | smul x F =>
    obtain ⟨E, hE⟩ := (Boundary.empty : Boundary C).exists_isVertical
    obtain ⟨T, hT⟩ := E.exists_isTensor F
    have e : T.figure = _ := hT
    have e₁ : E.figure = (Boundary.empty : Boundary C).cylinder := hE
    simp only [map_smul, LinearMap.smul_apply]
    rw [idHom_eq k hE, tensorHom_toHom k hT]
    unfold leftUnitorHom
    congr 1
    refine stackHom_toHom_slideHom k (fun _ : Fin 1 => F) _ _ _ _ _ _ ?_ ?_
    · rw [iSup_const, e, e₁, show (Boundary.empty : Boundary C).cylinder.map
        (Block.tube fun _ => Block.lHalf) = ⊥ from Boundary.tubeFigure_empty _, bot_sup_eq]
    · rw [iSup_const, Block.tube_one, Figure.map_id]

/-- **Naturality of the right unitor.** -/
theorem stackHom_tensorHom_rightUnitorHom {A B : Boundary C} (f : RibbonCat.Hom k A B) :
    stackHom k (tensorHom k f (idHom k Boundary.empty)) (rightUnitorHom k B) =
      stackHom k (rightUnitorHom k A) f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | smul x F =>
    obtain ⟨E, hE⟩ := (Boundary.empty : Boundary C).exists_isVertical
    obtain ⟨T, hT⟩ := F.exists_isTensor E
    have e : T.figure = _ := hT
    have e₁ : E.figure = (Boundary.empty : Boundary C).cylinder := hE
    simp only [map_smul, LinearMap.smul_apply]
    rw [idHom_eq k hE, tensorHom_toHom k hT]
    unfold rightUnitorHom
    congr 1
    refine stackHom_toHom_slideHom k (fun _ : Fin 1 => F) _ _ _ _ _ _ ?_ ?_
    · rw [iSup_const, e, e₁, show (Boundary.empty : Boundary C).cylinder.map
        (Block.tube fun _ => Block.rHalf) = ⊥ from Boundary.tubeFigure_empty _, sup_bot_eq]
    · rw [iSup_const, Block.tube_one, Figure.map_id]

/-! ### The monoidal structure -/

/-- The tensor products, the unit, the associator and the unitors of juxtaposition. -/
@[instance_reducible]
def monoidalCategoryStruct (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] : MonoidalCategoryStruct (RibbonCat k C) where
  tensorObj A B := Boundary.tensor A B
  whiskerLeft A _ _ f := tensorHom k (idHom k A) f
  whiskerRight f B := tensorHom k f (idHom k B)
  tensorHom f g := tensorHom k f g
  tensorUnit := Boundary.empty
  associator A B D :=
    ⟨assocHom k A B D, assocInvHom k A B D, stackHom_assocHom_assocInvHom k A B D,
      stackHom_assocInvHom_assocHom k A B D⟩
  leftUnitor A :=
    ⟨leftUnitorHom k A, leftUnitorInvHom k A, stackHom_leftUnitorHom_leftUnitorInvHom k A,
      stackHom_leftUnitorInvHom_leftUnitorHom k A⟩
  rightUnitor A :=
    ⟨rightUnitorHom k A, rightUnitorInvHom k A, stackHom_rightUnitorHom_rightUnitorInvHom k A,
      stackHom_rightUnitorInvHom_rightUnitorHom k A⟩

/-- **The monoidal structure of juxtaposition** on the category of coloured ribbon diagrams over
the square: the tensor product retracts two copies of the square onto the two halves of the
square in the second coordinate, and the associator and the unitors are the straight slides of
the tensor factors. -/
@[instance_reducible]
def monoidalCategory (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] : MonoidalCategory (RibbonCat k C) :=
  letI := monoidalCategoryStruct k C
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun A B => tensorHom_idHom k A B)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => stackHom_tensorHom k f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => stackHom_tensorHom_assocHom k f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => stackHom_tensorHom_leftUnitorHom k f)
    (rightUnitor_naturality := fun f => stackHom_tensorHom_rightUnitorHom k f)
    (pentagon := fun W X Y Z => pentagon k W X Y Z)
    (triangle := fun X Y => triangle k X Y)

/-- The monoidal structure of juxtaposition is one: its tensor products are the juxtapositions,
and its associator and unitors are given by the diagrams of straight slides. -/
theorem isJuxtaposition_monoidalCategory (k : Type w) [CommRing k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    RibbonCat.IsCrossingTwist.IsJuxtaposition (monoidalCategory k C) := by
  refine ⟨fun _ _ => rfl, rfl, fun f f' g => LinearMap.map_add₂ (tensorHom k) f f' g,
    fun f g g' => (tensorHom k f).map_add g g',
    fun r f g => LinearMap.map_smul₂ (tensorHom k) r f g,
    fun r f g => (tensorHom k f).map_smul r g, fun F G => ?_, fun A B D => ?_, fun A => ?_,
    fun A => ?_⟩
  · obtain ⟨H, hH⟩ := F.exists_isTensor G
    exact ⟨H, hH, congrArg Arrow.mk (tensorHom_toHom k hH)⟩
  · obtain ⟨E, hE⟩ := exists_diagram_associator A B D
    exact ⟨E, hE, congrArg Arrow.mk (assocHom_eq k A B D hE)⟩
  · obtain ⟨E, hE⟩ := exists_diagram_leftUnitor A
    exact ⟨E, hE, congrArg Arrow.mk (leftUnitorHom_eq k A hE)⟩
  · obtain ⟨E, hE⟩ := exists_diagram_rightUnitor A
    exact ⟨E, hE, congrArg Arrow.mk (rightUnitorHom_eq k A hE)⟩

end RibbonCat

end RibbonGraphB

end
