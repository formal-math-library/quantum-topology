import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.Tangle.Higher.PointStabilisation
import Canon.Tangle.Higher.Tower

/-!
# Evaluation at the point along the tower

Restriction of monoidal functors along stabilisation commutes with evaluation at the framed point.

## Main results

* `HigherTangle.functorTransition_evalPoint`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherTangle

open HigherBord HigherCat

variable {k : ℕ}

/-- The multi-index of the point with `⦋1⦌` put in is that of the point one codimension higher. -/
theorem insertIndex_obj_cellIndex (m : ℕ) :
    (insertIndex m k).obj (cellIndex (m + k) m) = cellIndex (m + 1 + k) (m + 1) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => simp [insertIndex, selectIndex, cellIndex]
    | cast i => simp [insertIndex, selectIndex, cellIndex]
  | right j =>
    simp [insertIndex, selectIndex, cellIndex]
    omega

/-- Evaluation at the framed point does not depend on the way its multi-index is written. -/
theorem evalAt_point_eq {m : ℕ}
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    {K : Fin (m + k) → SimplexCategory} (h : K = cellIndex (m + k) m) :
    coherentHom.evalAt
        (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
        (F := arrowFunctor (Tang.empty 0 m k)) (G := G) ((1 : Fin 2), op K)
        (TangSimplex.point 0 m k (fun i => (K i).len) 0) =
      Tang.monoidalFun.evalPoint m k G ≫
        eqToHom (congrArg (fun K' => G.obj ((1 : Fin 2), op K'))
          (show cellIndex (m + k) m = K from h.symm)) := by
  subst h
  exact (Category.comp_id _).symm

/-- Restriction along stabilisation followed by evaluation at the point is evaluation at the point
one codimension higher. -/
theorem functorTransition_evalPoint (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (h : (underlyingEm.pointed (m + 1) C).obj ((1 : Fin 2), op (cellIndex (m + 1 + k) (m + 1))) =
      (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m))) :
    (functorTransition m C).app (op (zeroIndex k)) ≫
        Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C) =
      Tang.monoidalFun.evalPoint (m + 1) k (underlyingEm.pointed (m + 1) C) ≫ eqToHom h := by
  refine (coherentHom.map_evalAt (F := arrowFunctor (Tang.empty 0 (m + 1) k))
    (G := underlyingEm.pointed (m + 1) C) (F' := arrowFunctor (Tang.empty 0 m k))
    (G' := underlyingEm.pointed m C) ((𝟭 (Fin 2)).prod (insertIndex m k).op)
    (prod_insertIndex_comp_snd m k) (Tang.stabilisationPointed m k)
    (eqToHom (prod_insertIndex_comp_pointed m C)) ((1 : Fin 2), op (cellIndex (m + k) m))
    (Tang.point 0 m k)).trans ?_
  have hx : ((Tang.stabilisationPointed m k).app ((1 : Fin 2), op (cellIndex (m + k) m))).app
      (op ⦋0⦌) (Tang.point 0 m k) =
        TangSimplex.point 0 (m + 1) k
          (fun i => (((insertIndex m k).obj (cellIndex (m + k) m)) i).len) 0 :=
    (congrArg (fun g : (Tang 0 m k).obj (op (cellIndex (m + k) m)) ⟶
        (Tang 0 (m + 1) k).obj (op ((insertIndex m k).obj (cellIndex (m + k) m))) =>
      g.app (op ⦋0⦌) (Tang.point 0 m k)) (Tang.stabilisationPointed_app m k _).2).trans
      (TangSimplex.insertCoord_point _)
  refine (congrArg (fun x => coherentHom.evalAt _ (F := arrowFunctor (Tang.empty 0 (m + 1) k))
    (G := underlyingEm.pointed (m + 1) C)
    ((1 : Fin 2), op ((insertIndex m k).obj (cellIndex (m + k) m))) x ≫ _) hx).trans ?_
  refine (congrArg (· ≫ _) (evalAt_point_eq (underlyingEm.pointed (m + 1) C)
    (insertIndex_obj_cellIndex m))).trans ?_
  rw [eqToHom_app]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

end HigherTangle
