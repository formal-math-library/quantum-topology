/-
Trifunctors from a 3-fold Segal space to a dicategory object, on classes of 2-morphisms.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.DicategoryClasses
import Canon.Lemmas.StatementNotions.Trifunctor.SimplexClasses
import Canon.StatementNotions.HomotopyTricategory

/-!
# Trifunctors on classes of 2-morphisms

A trifunctor from a 3-fold Segal space to the tricategory of a dicategory object is defined on path
components of 2-morphisms. With its comparisons of composites and identities it satisfies the laws
of a pseudofunctor between the homotopy 2-categories.

## Main definitions

* `StatementNotions.Trifunctor.arrows`: the values on arrows.
* `StatementNotions.Trifunctor.composite`, `StatementNotions.Trifunctor.identityIso`: the comparisons.
* `StatementNotions.Trifunctor.laws`: their laws.
-/

universe w u v

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie HigherCat FieldTheoryResults
open CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

namespace StatementNotions

variable {V : NUpleSimplicialSpace.{w} 3} {hV : IsNFoldSegal V}

/-- The simplices with given vertices and the path components of their morphisms, as objects and
classes of 1-morphisms of a homotopy 2-category. -/
def Simplices.classes (hV : IsNFoldSegal V) (s : LabelledSimplex V.Obj) :
    level (simplexDiagram (n := 1) hV).toFunctor s ⥤
      HomotopyOneCategory ((homotopyTricategory hV).obj (op s)) :=
  componentFunctor (n := 0) (isNFoldSegal_simplexSpace hV s.vert)
    (isSegalSpace_simplexSpace hV s.vert)

namespace Trifunctor

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  (E : Trifunctor (homotopyTricategory hV) C.tricategory) {a b c : V.Obj}

/-- The laws of the values on all simplices. -/
def homotopyReading :
    SimplexReading (simplexDiagram (n := 1) hV).toFunctor (HomotopyTwoCategory C) :=
  (reading (T := simplexSpaces V) (n := 0) (fun s => isSegalSpace_simplexSpace hV s.unop.vert)
    E).ofTricategory

theorem edge_homotopyReading (s : LabelledSimplex V.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    E.homotopyReading.edge s ij =
      Simplices.classes hV s ⋙ HomotopyOneCategory.map (E.hom s ij) := rfl

/-- The values of the arrows from `a` to `b`. -/
def arrows (a b : V.Obj) : level (simplexDiagram (n := 1) hV).toFunctor (pair a b) ⥤
    ((⟨E.obj a⟩ : HomotopyTwoCategory C) ⟶ ⟨E.obj b⟩) :=
  Simplices.classes hV (pair a b) ⋙
    HomotopyOneCategory.map (E.hom (pair a b) (Fin.zero_le (1 : Fin 2)))

theorem arrows_eq (a b : V.Obj) : E.arrows a b = E.homotopyReading.arrows a b :=
  (E.edge_homotopyReading (pair a b) (Fin.zero_le (1 : Fin 2))).symm

/-- The values of the arrows of a simplex. -/
theorem arrows_obj_pr {s : LabelledSimplex V.Obj} (f : pair a b ⟶ s)
    (t : level (simplexDiagram (n := 1) hV).toFunctor s) :
    (E.arrows a b).obj ((pr _ f).obj t) ≍
      (HomotopyOneCategory.map (E.hom s (f.1.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))))).obj
        ((Simplices.classes hV s).obj t) :=
  E.homotopyReading.pr_edge_obj f (Fin.zero_le (1 : Fin 2)) t

/-- The comparison of composites at a 2-simplex. -/
def composite (t : level (simplexDiagram (n := 1) hV).toFunctor (triple a b c)) :
    (E.arrows a b).obj ((pr _ (edge₀₁ a b c)).obj t) ≫
        (E.arrows b c).obj ((pr _ (edge₁₂ a b c)).obj t) ≅
      (E.arrows a c).obj ((pr _ (edge₀₂ a b c)).obj t) :=
  eqToIso (congrArg₂ (· ≫ ·) (eq_of_heq (E.arrows_obj_pr (edge₀₁ a b c) t))
      (eq_of_heq (E.arrows_obj_pr (edge₁₂ a b c) t))) ≪≫
    HomotopyOneCategory.component
      (E.χ (triple a b c) (Fin.zero_le (1 : Fin 3)) (show (1 : Fin 3) ≤ 2 by decide))
      ((Simplices.classes hV (triple a b c)).obj t).as ≪≫
    eqToIso (eq_of_heq (E.arrows_obj_pr (edge₀₂ a b c) t)).symm

theorem composite_eq (t : level (simplexDiagram (n := 1) hV).toFunctor (triple a b c)) :
    E.composite t = E.homotopyReading.composite t := rfl

/-- The comparison of the identity with the degenerate edge. -/
def identityIso (a : V.Obj) : 𝟙 (⟨E.obj a⟩ : HomotopyTwoCategory C) ≅
    (E.arrows a a).obj (𝟙 (⟨a⟩ : HomotopyBicategory V hV)) :=
  HomotopyOneCategory.component (E.ι (pair a a) (0 : Fin 2))
      ((Simplices.classes hV (pair a a)).obj (𝟙 (⟨a⟩ : HomotopyBicategory V hV))).as ≪≫
    eqToIso (E.homotopyReading.edge_unitObj (HomotopyBicategory.basePoint hV) a)

theorem identityIso_eq (a : V.Obj) : E.identityIso a =
    E.homotopyReading.identity (HomotopyBicategory.basePoint hV) a := rfl

/-- The values and the comparisons satisfy the laws of a pseudofunctor. -/
def laws : HomotopyBicategory V hV ⥤ᵖ HomotopyTwoCategory C :=
  EdgeReading.pseudofunctorCopy E.homotopyReading.isAssociative (E.homotopyReading.units _ _)
    (edge := E.arrows) E.arrows_eq
    (glue := E.composite) (fun t => heq_of_eq (E.composite_eq t))
    (unit := E.identityIso) fun a => heq_of_eq (E.identityIso_eq a)

end Trifunctor

end StatementNotions
