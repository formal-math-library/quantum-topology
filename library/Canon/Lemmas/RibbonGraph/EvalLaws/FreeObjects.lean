/-
The evaluation of a boundary of ribbon diagrams as the tensor product of its word of colours.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.RibbonGraph.Eval.ListObj
import Canon.Lemmas.Tangle.Coloured.Value

/-!
# The evaluation of a boundary and the tensor product of its word of colours

The value of a coloured tangle goes between the tensor products, with a unit factor at the end,
of the objects of its words of colours with signs. The evaluation of a boundary of ribbon
diagrams is the tensor product, without a unit factor, of the objects of its points. This file
compares the two.

* `RibbonGraphB.Boundary.evalObjIso`: the evaluation of a boundary is isomorphic to the tensor
  product of the objects of its word of colours.
* `RibbonGraphB.Boundary.evalObjIso_tensor`: the comparison is compatible with juxtaposition.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Boundary

/-- The object of a point is the object of its colour with its direction as sign. -/
theorem ptObj_eq_signedObj (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    ptObj a = signedObj (a.2.2.1, a.2.2.2) := by
  obtain ⟨p, v, X, d⟩ := a
  cases d <;> rfl

/-- The objects of the points of a boundary are the objects of the letters of its word of
colours. -/
theorem map_ptObj_pointList (A : Boundary C) :
    A.pointList.map ptObj = A.colWord.map signedObj := by
  rw [colWord, List.map_map]
  exact List.map_congr_left fun a _ => ptObj_eq_signedObj a

/-- **The evaluation of a boundary as a product of its word.** The evaluation of a boundary is
isomorphic to the tensor product, with a unit factor at the end, of the objects of its word of
colours. -/
def evalObjIso (A : Boundary C) : A.evalObj ≅ Autonomous.listObj signedObj A.colWord :=
  eqToIso (congrArg tensorList A.map_ptObj_pointList) ≪≫ tensorListIso signedObj A.colWord

omit [RightRigidCategory C] in
/-- The comparison of tensor products for a list with one entry, given up to equality, is the
inverse of the right unitor. -/
theorem tensorListIso_of_eq_singleton {S : Type*} (o : S → C) {L : List C} {l : List S} {x : S}
    (h : L = l.map o) (e : l = [x]) (h' : tensorList L = o x) :
    eqToHom (congrArg tensorList h) ≫ (tensorListIso o l).hom ≫ (Autonomous.castIso o e).hom =
      eqToHom h' ≫ (ρ_ (o x)).inv := by
  subst e h
  rw [tensorListIso_singleton_hom]
  change 𝟙 (o x) ≫ (ρ_ (o x)).inv ≫ 𝟙 (o x ⊗ 𝟙_ C) = 𝟙 (o x) ≫ (ρ_ (o x)).inv
  simp

/-- The comparison for a boundary with a single point is the inverse of the right unitor of the
object of the point. -/
theorem evalObjIso_hom_of_pts_eq_singleton {A : Boundary C}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : A.pts = {a}) :
    (evalObjIso A).hom ≫ (Autonomous.castIso signedObj (colWord_of_pts_eq_singleton h)).hom =
      eqToHom ((evalObj_of_pts_eq_singleton' h).trans (ptObj_eq_signedObj a)) ≫
        (ρ_ (signedObj (a.2.2.1, a.2.2.2))).inv := by
  have := tensorListIso_of_eq_singleton signedObj A.map_ptObj_pointList
    (colWord_of_pts_eq_singleton h) ((evalObj_of_pts_eq_singleton' h).trans (ptObj_eq_signedObj a))
  simpa [evalObjIso] using this

omit [RightRigidCategory C] in
/-- The comparison of tensor products of lists is compatible with concatenation, for lists
given up to equality. -/
theorem tensorListIso_append_of_eq {S : Type*} (o : S → C) {LA LB L : List C} {lA lB l : List S}
    (hA : LA = lA.map o) (hB : LB = lB.map o) (h : L = l.map o) (e : l = lA ++ lB)
    (E : LA ++ LB = L) :
    (tensorListAppend LA LB).hom ≫ eqToHom (congrArg tensorList E) ≫
        (eqToHom (congrArg tensorList h) ≫ (tensorListIso o l).hom) ≫
          (Autonomous.castIso o e).hom ≫ (Autonomous.appIso o lA lB).hom =
      (eqToHom (congrArg tensorList hA) ≫ (tensorListIso o lA).hom) ⊗ₘ
        (eqToHom (congrArg tensorList hB) ≫ (tensorListIso o lB).hom) := by
  subst e hA hB h
  simpa using tensorListIso_append o lA lB

/-- **The comparison is compatible with juxtaposition.** The comparison for a juxtaposition of
two boundaries, between the tensorator of the evaluations and the comparison of the product of
a concatenation of words with the tensor product of the products, is the tensor product of the
comparisons. -/
theorem evalObjIso_tensor (A B : Boundary C) :
    (evalObjTensor A B).hom ≫ (evalObjIso (A.tensor B)).hom ≫
        (Autonomous.castIso signedObj (colWord_tensor A B)).hom ≫
          (Autonomous.appIso signedObj A.colWord B.colWord).hom =
      (evalObjIso A).hom ⊗ₘ (evalObjIso B).hom := by
  have h := tensorListIso_append_of_eq signedObj A.map_ptObj_pointList B.map_ptObj_pointList
    (A.tensor B).map_ptObj_pointList (colWord_tensor A B) (map_ptObj_pointList_tensor A B).symm
  rw [evalObjTensor_hom]
  simpa [evalObjIso] using h

end Boundary

end RibbonGraphB

end
