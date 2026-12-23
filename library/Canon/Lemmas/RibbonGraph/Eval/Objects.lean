/-
The object of a ribbon category that the evaluation functor of Reshetikhin and Turaev assigns
to a boundary of ribbon diagrams over the square (Cooke, Excision of skein categories and
factorisation homology, Proposition 1.8; Turaev, Theorem I.2.5).
-/
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFigure
import Mathlib.Data.List.Sort
import Canon.Lemmas.RibbonGraph.MonoidalStructure

/-!
# The evaluation of objects

An object of the category of coloured ribbon diagrams over the square is a finite set of framed,
coloured, directed points of the square. The evaluation functor sends it to the tensor product
of the colours of its points, read in the direction of the second coordinate, where a point of
direction `-` contributes the dual of its colour.

## Main definitions and results

* `RibbonGraphB.Boundary.Before`: the order in which the points are read: by the second
  coordinate, and by the first coordinate for points with the same second coordinate.
* `RibbonGraphB.Boundary.pointList`: the list of the points of an object in this order.
* `RibbonGraphB.Boundary.evalObj`: the tensor product of the colours, or duals of colours, of
  the points of an object.
* `RibbonGraphB.Boundary.evalObj_of_pts_eq_singleton`: an object with a single point of
  direction `+` is sent to the colour of the point.
* `RibbonGraphB.Boundary.evalObjTensor`: the object of a juxtaposition is the tensor product of
  the objects of the two factors; `RibbonGraphB.Boundary.evalObjTensor_assoc`,
  `RibbonGraphB.Boundary.evalObjTensor_empty_left`,
  `RibbonGraphB.Boundary.evalObjTensor_empty_right`: its coherence.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Boundary

/-- The order in which the points of an object are read: the point `a` comes before the point
`b` when its second coordinate is smaller, or when the second coordinates are equal and its
first coordinate is smaller. -/
def Before (a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Prop :=
  a.1.2 < b.1.2 ∨ a.1.2 = b.1.2 ∧ a.1.1 < b.1.1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The order in which points are read is transitive. -/
theorem Before.trans {a b c : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : Before a b) (h' : Before b c) :
    Before a c := by
  rcases h with h | ⟨h, h₁⟩ <;> rcases h' with h' | ⟨h', h₁'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h'.symm ▸ h)
  · exact Or.inl (h ▸ h')
  · exact Or.inr ⟨h.trans h', h₁.trans h₁'⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- No point comes before itself. -/
theorem Before.irrefl (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : ¬ Before a a := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

instance : Std.Irrefl (Before (C := C)) := ⟨Before.irrefl⟩

instance : Std.Antisymm (Before (C := C)) :=
  ⟨fun a _ h h' => absurd (h.trans h') (Before.irrefl a)⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of an object can be listed in the order in which they are read. -/
theorem exists_pointList (A : Boundary C) :
    ∃ l : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool), l.Pairwise Before ∧ ∀ a, a ∈ l ↔ a ∈ A.pts := by
  classical
  let le : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → Bool :=
    fun a b => decide (a.1.2 < b.1.2 ∨ a.1.2 = b.1.2 ∧ a.1.1 ≤ b.1.1)
  let l := A.finite.toFinset.toList.mergeSort le
  have hperm : l.Perm A.finite.toFinset.toList := List.mergeSort_perm _ _
  have hmem : ∀ a, a ∈ l ↔ a ∈ A.pts := fun a => by
    rw [hperm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
  have hnodup : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hsorted : l.Pairwise (fun a b => le a b) := by
    refine List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _
    · simp only [le, decide_eq_true_eq] at hab hbc ⊢
      rcases hab with h | ⟨h, h₁⟩ <;> rcases hbc with h' | ⟨h', h₁'⟩
      · exact Or.inl (h.trans h')
      · exact Or.inl (h'.symm ▸ h)
      · exact Or.inl (h ▸ h')
      · exact Or.inr ⟨h.trans h', h₁.trans h₁'⟩
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy a.1.2 b.1.2 with h₂ | h₂ | h₂
      · exact Or.inl (Or.inl h₂)
      · rcases le_total a.1.1 b.1.1 with h₁ | h₁
        · exact Or.inl (Or.inr ⟨h₂, h₁⟩)
        · exact Or.inr (Or.inr ⟨h₂.symm, h₁⟩)
      · exact Or.inr (Or.inl h₂)
  refine ⟨l, ?_, hmem⟩
  have hboth := hsorted.and hnodup
  refine hboth.imp_of_mem ?_
  intro a b ha hb hab
  obtain ⟨hle, hne⟩ := hab
  simp only [le, decide_eq_true_eq] at hle
  rcases hle with h | ⟨h, h₁⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, lt_of_le_of_ne h₁ fun h₁' => hne ?_⟩
    exact A.position_injective a ((hmem a).1 ha) b ((hmem b).1 hb) (Prod.ext h₁' h)

/-- The list of the points of an object in the order in which they are read: by the second
coordinate, and by the first coordinate for points with the same second coordinate. -/
def pointList (A : Boundary C) : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  Classical.choose A.exists_pointList

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The list of the points of an object is in the order in which the points are read. -/
theorem pairwise_pointList (A : Boundary C) : A.pointList.Pairwise Before :=
  (Classical.choose_spec A.exists_pointList).1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The list of the points of an object holds exactly its points. -/
@[simp]
theorem mem_pointList (A : Boundary C) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ A.pointList ↔ a ∈ A.pts :=
  (Classical.choose_spec A.exists_pointList).2 a

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The list of the points of an object is the only list of its points in the order in which
they are read. -/
theorem eq_pointList (A : Boundary C) {l : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
    (hl : l.Pairwise Before) (h : ∀ a, a ∈ l ↔ a ∈ A.pts) : l = A.pointList :=
  hl.eq_of_mem_iff A.pairwise_pointList fun a => (h a).trans A.mem_pointList.symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The unit object has no point. -/
theorem pointList_empty : (empty : Boundary C).pointList = [] :=
  (eq_pointList empty List.Pairwise.nil (by simp [empty])).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The list of the points of an object with a single point. -/
theorem pointList_of_pts_eq_singleton {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : A.pts = {a}) : A.pointList = [a] :=
  (eq_pointList A (List.pairwise_singleton _ _) (by simp [h])).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a juxtaposition are read as the points of the first factor followed by the
points of the second factor. -/
theorem pointList_tensor (A B : Boundary C) :
    (A.tensor B).pointList =
      A.pointList.map (movePt Block.lHalf) ++ B.pointList.map (movePt Block.rHalf) := by
  refine (eq_pointList _ ?_ ?_).symm
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine A.pairwise_pointList.imp ?_
      intro a b hab
      simp only [Before, movePt, Block.lHalf, Block.app_rect] at hab ⊢
      rcases hab with h | ⟨h, h₁⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [h], by linarith⟩
    · rw [List.pairwise_map]
      refine B.pairwise_pointList.imp ?_
      intro a b hab
      simp only [Before, movePt, Block.rHalf, Block.app_rect] at hab ⊢
      rcases hab with h | ⟨h, h₁⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [h], by linarith⟩
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      have h1 := A.mem_openSquare a' (A.mem_pointList.1 ha')
      have h2 := B.mem_openSquare b' (B.mem_pointList.1 hb')
      simp only [openSquare, mem_prod, mem_Ioo] at h1 h2
      refine Or.inl ?_
      simp only [movePt, Block.lHalf, Block.rHalf, Block.app_rect]
      linarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
  · intro a
    simp only [List.mem_append, List.mem_map, mem_pointList, tensor, mem_union, mem_image]

/-- The object that a point contributes to the evaluation of an object: its colour for the
direction `+`, and the dual of its colour for the direction `-`. -/
def ptObj (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : C :=
  if a.2.2.2 then a.2.2.1 else (a.2.2.1)ᘁ

/-- Moving a point by a block does not change the object that it contributes. -/
@[simp]
theorem ptObj_movePt (m : Block) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    ptObj (movePt m a) = ptObj a := rfl

/-- **The evaluation of an object.** The tensor product of the colours of the points of the
object, read by the second coordinate, where a point of direction `-` contributes the dual of
its colour. The product is bracketed to the right; it is the unit object for the object with no
point and the colour, or its dual, for an object with a single point. -/
abbrev evalObj (A : Boundary C) : C :=
  tensorList (A.pointList.map ptObj)

/-- The evaluation of the unit object is the unit object. -/
theorem evalObj_empty : evalObj (empty : Boundary C) = 𝟙_ C := by
  rw [evalObj, pointList_empty]
  rfl

/-- The evaluation of an object with a single point of direction `+` is the colour of the
point. -/
theorem evalObj_of_pts_eq_singleton {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : A.pts = {a}) (ha : a.2.2.2 = true) : evalObj A = a.2.2.1 := by
  rw [evalObj, pointList_of_pts_eq_singleton h]
  simp [tensorList, ptObj, ha]

/-- The evaluation of an object with a single point. -/
theorem evalObj_of_pts_eq_singleton' {A : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : A.pts = {a}) : evalObj A = ptObj a := by
  rw [evalObj, pointList_of_pts_eq_singleton h]
  rfl

/-- The evaluation of a juxtaposition is the product of the concatenated lists of objects. -/
theorem evalObj_tensor (A B : Boundary C) :
    evalObj (A.tensor B) = tensorList (A.pointList.map ptObj ++ B.pointList.map ptObj) := by
  rw [evalObj, pointList_tensor, List.map_append, List.map_map, List.map_map]
  rfl

/-- **The tensorator.** The evaluation of a juxtaposition of two objects is the tensor product
of the evaluations of the two objects. -/
def evalObjTensor (A B : Boundary C) : evalObj A ⊗ evalObj B ≅ evalObj (A.tensor B) :=
  tensorListAppend (A.pointList.map ptObj) (B.pointList.map ptObj) ≪≫
    eqToIso (evalObj_tensor A B).symm

/-- The evaluations of the two bracketings of a juxtaposition of three objects are equal. -/
theorem evalObj_assoc (A B D : Boundary C) :
    evalObj ((A.tensor B).tensor D) = evalObj (A.tensor (B.tensor D)) := by
  rw [evalObj_tensor, evalObj_tensor, pointList_tensor, pointList_tensor]
  simp only [List.map_append, List.map_map, List.append_assoc]
  rfl

/-- The evaluation of the juxtaposition of the unit object with an object. -/
theorem evalObj_empty_tensor (A : Boundary C) : evalObj (empty.tensor A) = evalObj A := by
  rw [evalObj_tensor, pointList_empty]
  rfl

/-- The evaluation of the juxtaposition of an object with the unit object. -/
theorem evalObj_tensor_empty (A : Boundary C) : evalObj (A.tensor empty) = evalObj A := by
  rw [evalObj_tensor, pointList_empty, List.map_nil, List.append_nil]

/-- The list of the objects contributed by the points of a juxtaposition. -/
theorem map_ptObj_pointList_tensor (A B : Boundary C) :
    (A.tensor B).pointList.map ptObj = A.pointList.map ptObj ++ B.pointList.map ptObj := by
  rw [pointList_tensor, List.map_append, List.map_map, List.map_map]
  rfl

/-- The tensorator is the comparison of the concatenation of the two lists of objects. -/
theorem evalObjTensor_hom (A B : Boundary C) :
    (evalObjTensor A B).hom =
      (tensorListAppend (A.pointList.map ptObj) (B.pointList.map ptObj)).hom ≫
        eqToHom (congrArg tensorList (map_ptObj_pointList_tensor A B).symm) := rfl

/-- **Associativity of the tensorator.** -/
theorem evalObjTensor_assoc (A B D : Boundary C) :
    (evalObjTensor A B).hom ▷ evalObj D ≫ (evalObjTensor (A.tensor B) D).hom ≫
        eqToHom (evalObj_assoc A B D) =
      (α_ (evalObj A) (evalObj B) (evalObj D)).hom ≫ evalObj A ◁ (evalObjTensor B D).hom ≫
        (evalObjTensor A (B.tensor D)).hom := by
  have h := tensorListAppend_assoc (A.pointList.map ptObj) (B.pointList.map ptObj)
    (D.pointList.map ptObj)
  have h₁ := eqToHom_whiskerRight_tensorListAppend (map_ptObj_pointList_tensor A B).symm
    (D.pointList.map ptObj)
  have h₂ := whiskerLeft_eqToHom_tensorListAppend (A.pointList.map ptObj)
    (map_ptObj_pointList_tensor B D).symm
  simp only [evalObjTensor_hom]
  change ((tensorListAppend (A.pointList.map ptObj) (B.pointList.map ptObj)).hom ≫
        eqToHom (congrArg tensorList (map_ptObj_pointList_tensor A B).symm)) ▷
          tensorList (D.pointList.map ptObj) ≫
      ((tensorListAppend ((A.tensor B).pointList.map ptObj) (D.pointList.map ptObj)).hom ≫
        eqToHom _) ≫ eqToHom _ =
    (α_ (tensorList (A.pointList.map ptObj)) (tensorList (B.pointList.map ptObj))
        (tensorList (D.pointList.map ptObj))).hom ≫
      tensorList (A.pointList.map ptObj) ◁
        ((tensorListAppend (B.pointList.map ptObj) (D.pointList.map ptObj)).hom ≫
          eqToHom (congrArg tensorList (map_ptObj_pointList_tensor B D).symm)) ≫
      (tensorListAppend (A.pointList.map ptObj) ((B.tensor D).pointList.map ptObj)).hom ≫
        eqToHom _
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h]
  simp only [eqToHom_trans]

/-- **Left unitality of the tensorator.** -/
theorem evalObjTensor_empty_left (A : Boundary C) :
    eqToHom evalObj_empty.symm ▷ evalObj A ≫ (evalObjTensor empty A).hom ≫
        eqToHom (evalObj_empty_tensor A) = (λ_ (evalObj A)).hom := by
  have h₁ := eqToHom_whiskerRight_tensorListAppend_of_eq_nil
    (show (empty : Boundary C).pointList.map ptObj = [] by rw [pointList_empty]; rfl)
    (A.pointList.map ptObj) evalObj_empty.symm
  rw [evalObjTensor_hom, Category.assoc, reassoc_of% h₁]
  simp

/-- **Right unitality of the tensorator.** -/
theorem evalObjTensor_empty_right (A : Boundary C) :
    evalObj A ◁ eqToHom evalObj_empty.symm ≫ (evalObjTensor A empty).hom ≫
        eqToHom (evalObj_tensor_empty A) = (ρ_ (evalObj A)).hom := by
  have h₂ := whiskerLeft_eqToHom_tensorListAppend_of_eq_nil (A.pointList.map ptObj)
    (show (empty : Boundary C).pointList.map ptObj = [] by rw [pointList_empty]; rfl)
    evalObj_empty.symm
  rw [evalObjTensor_hom, Category.assoc, reassoc_of% h₂]
  simp

end Boundary

end RibbonGraphB

end
