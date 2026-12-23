/-
The word of colours of the boundary of a row, and the comparisons of its products.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows

/-!
# The word of colours of the boundary of a row

The word of colours of the boundary of a row of signed colours consists of the entries of the
row, and the value of a tangle at this word is carried to the objects of rows by the comparison
`RibbonDiagramB.rowListIso`.

* `RibbonDiagramB.colWord_boundary`, `RibbonDiagramB.signs_boundary`: the words of the boundary.
* `RibbonDiagramB.rowListIso`: the object of a row is the product of the objects of its entries.
* `RibbonDiagramB.evalObjIso_conj_boundary`: a morphism between the products of the words of two
  boundaries, seen between the evaluations and between the objects of the rows.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB TangleB.RibbonCat Autonomous

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The word of colours of the boundary of a row consists of the entries of the row. -/
theorem colWord_boundary : ∀ X : FreeMonoidalCategory (C × Bool),
    (boundary X).colWord = ends X
  | FreeMonoidalCategory.of a =>
    Boundary.colWord_of_pts_eq_singleton (a := ((1 / 2, 1 / 2), (1, 0), a.1, a.2)) rfl
  | FreeMonoidalCategory.unit => Boundary.colWord_empty
  | FreeMonoidalCategory.tensor X Y =>
    (Boundary.colWord_tensor _ _).trans
      (congrArg₂ (· ++ ·) (colWord_boundary X) (colWord_boundary Y))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The word of directions of the boundary of a row consists of the signs of the row. -/
theorem signs_boundary
    (X : FreeMonoidalCategory (C × Bool)) : (boundary X).signs = (ends X).map Prod.snd := by
  rw [(isCentred_boundary X).signs_eq, colWord_boundary]

/-- The objects attached to the entries of a row are the objects of their signed colours. -/
theorem endObjs_eq_map' (X : FreeMonoidalCategory (C × Bool)) :
    endObjs X = (ends X).map TangleB.RibbonCat.signedObj :=
  (endObjs_eq_map X).trans (List.map_congr_left fun a _ => by obtain ⟨V, d⟩ := a; cases d <;> rfl)

/-- The object of a row is isomorphic to the product, with a unit factor at the end, of the
objects of its entries. -/
def rowListIso (X : FreeMonoidalCategory (C × Bool)) :
    obj X ≅ listObj TangleB.RibbonCat.signedObj (ends X) :=
  (rowIso X).symm ≪≫ eqToIso (congrArg tensorList (endObjs_eq_map' X)) ≪≫
    tensorListIso TangleB.RibbonCat.signedObj (ends X)

/-- The two comparisons of the evaluation of the boundary of a row with the product of the
objects of the entries of the row agree. -/
theorem evalObjIso_comp_castIso (X : FreeMonoidalCategory (C × Bool)) :
    (boundary X).evalObjIso.hom ≫ (castIso TangleB.RibbonCat.signedObj (colWord_boundary X)).hom =
      (rowEval X).hom ≫ (rowListIso X).hom := by
  have key : ∀ {L M : List C} {l l' : List (C × Bool)} {P : C}
      (e : L = l.map TangleB.RibbonCat.signedObj) (hl : l = l') (e₁ : L = M)
      (e₂ : M = l'.map TangleB.RibbonCat.signedObj) (R : tensorList M ≅ P),
      (eqToHom (congrArg tensorList e) ≫ (tensorListIso TangleB.RibbonCat.signedObj l).hom) ≫
          (castIso TangleB.RibbonCat.signedObj hl).hom =
        (eqToHom (congrArg tensorList e₁) ≫ R.hom) ≫ R.inv ≫
          eqToHom (congrArg tensorList e₂) ≫
            (tensorListIso TangleB.RibbonCat.signedObj l').hom := by
    intro L M l l' P e hl e₁ e₂ R
    subst hl e₁ e₂
    simp
  exact key (boundary X).map_ptObj_pointList (colWord_boundary X)
    (map_ptObj_pointList_boundary X) (endObjs_eq_map' X) (rowIso X)

/-- A morphism between the products of the words of colours of the boundaries of two rows, seen
between the evaluations, is the morphism seen between the objects of the rows, between the
comparisons of the evaluations with the objects. -/
theorem evalObjIso_conj_boundary {X Y : FreeMonoidalCategory (C × Bool)}
    (F : ∀ vb vt : List (C × Bool),
      listObj TangleB.RibbonCat.signedObj vb ⟶ listObj TangleB.RibbonCat.signedObj vt) :
    (boundary X).evalObjIso.hom ≫ F (boundary X).colWord (boundary Y).colWord ≫
        (boundary Y).evalObjIso.inv =
      (rowEval X).hom ≫ ((rowListIso X).hom ≫ F (ends X) (ends Y) ≫ (rowListIso Y).inv) ≫
        (rowEval Y).inv := by
  have hF : ∀ {vb vb' vt vt' : List (C × Bool)} (eb : vb = vb') (et : vt = vt'),
      F vb vt = (castIso TangleB.RibbonCat.signedObj eb).hom ≫ F vb' vt' ≫
        (castIso TangleB.RibbonCat.signedObj et).inv := by
    intro vb vb' vt vt' eb et
    subst eb et
    simp
  have e : (boundary Y).evalObjIso ≪≫ castIso TangleB.RibbonCat.signedObj (colWord_boundary Y) =
      rowEval Y ≪≫ rowListIso Y := Iso.ext (evalObjIso_comp_castIso Y)
  have e' : (castIso TangleB.RibbonCat.signedObj (colWord_boundary Y)).inv ≫
      (boundary Y).evalObjIso.inv =
      (rowListIso Y).inv ≫ (rowEval Y).inv := congrArg Iso.inv e
  rw [hF (colWord_boundary X) (colWord_boundary Y)]
  simp only [Category.assoc, e']
  rw [← Category.assoc, evalObjIso_comp_castIso]
  simp only [Category.assoc]

end RibbonDiagramB

end
