import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FramedPointEdge
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.Tangle.Higher.ToBordPoint
import Canon.Tangle.Higher.Tower

/-!
# Evaluation at the point and restriction to tangles

In codimension `0` evaluation of the restricted functors at the framed point is, up to homotopy,
evaluation of the field theories at the framed point: the two boxes are joined by an edge.

## Main results

* `HigherTangle.restriction_evalPoint`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherTangle

open HigherBord HigherCat InfinityCat

variable {k : ℕ}

/-- The tail of the multi-index of the point is `(0, …, 0)`. -/
theorem tailIndex_obj_cellIndex (m : ℕ) :
    (tailIndex m k).obj (cellIndex (m + k) m) = zeroIndex k := by
  funext j
  simp [tailIndex, selectIndex, cellIndex, zeroIndex]

/-- The framed point of codimension `0` goes to the framed box from `-3` to `-1`. -/
theorem toBord_point :
    ((Tang.toBord 0 k).app (op (cellIndex (0 + k) 0))).app (op ⦋0⦌) (Tang.point 0 0 k) =
      PBordFrGamma.boxTuple ((tailIndex 0 k).obj (cellIndex (0 + k) 0))
        fun _ => standardIntervals _ 0 := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  exact (Tang.mem_toBord_tangPoint β z).trans (StrSimplex.mem_graphInf_box
    (F := EuclideanSpace ℝ (Fin k))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
    (fun j => standardIntervals ((tailIndex 0 k).obj (cellIndex (0 + k) 0) j).len 0) PUnit.unit
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm z).symm

/-- Evaluation of field theories at a box of intervals from `-3` to `-1` is evaluation at the
standard framed point, up to homotopy. -/
theorem homotopyClass_evalAt_boxTuple (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    {K : Fin k → SimplexCategory} (h : K = zeroIndex k) :
    HomotopyClass.mk (coherentHom.evalAt
        (CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj (PBordFrGamma k k)) (G := Functor.uncurry.obj C)
        (((1 : ℕ), op K) : SegalGamma × _)
        (PBordFrGamma.boxTuple K fun _ => standardIntervals _ 0)) =
      HomotopyClass.mk (PBordFrGamma.evalPoint k C ≫
        eqToHom (congrArg (fun K' => (C.obj (1 : ℕ)).obj (op K'))
          (show zeroIndex k = K from h.symm))) := by
  subst h
  let e := PBordFrGamma.pointEdge k
  let c : ((CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k)).obj
        (((1 : ℕ), op (zeroIndex k)) : SegalGamma × _)).obj (op ⦋1⦌) :=
    ULift.up (Quot.mk _ (toZero (zeroIndex k)))
  let σ : ((Functor.uncurry.obj (PBordFrGamma k k) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k))).obj
          (((1 : ℕ), op (zeroIndex k)) : SegalGamma × _)) _⦋1⦌ := ⟨e, c⟩
  have hH := HomotopyClass.mk_eq_of_homotopy
    (coherentNat.evalAtHomotopy (Functor.uncurry.obj C)
      (((1 : ℕ), op (zeroIndex k)) : SegalGamma × _) σ)
  have h1 : ((Functor.uncurry.obj (PBordFrGamma k k) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k))).obj
          (((1 : ℕ), op (zeroIndex k)) : SegalGamma × _)).map (SimplexCategory.δ 1).op σ =
      ⟨PBordFrGamma.boxTuple (zeroIndex k) fun _ => standardIntervals _ 0,
        ULift.up (Quot.mk _ (toZero (zeroIndex k)))⟩ :=
    Prod.ext (PBordFrGamma.pointEdge_δ_one k) rfl
  refine Eq.trans ?_ (hH.trans (congrArg HomotopyClass.mk ?_))
  · exact congrArg (fun v => HomotopyClass.mk (coherentNat.evalAt _ v)) h1.symm
  · refine Eq.trans ?_ ((Category.comp_id _).trans
      (symmMonoidalFun.evalObj_eq C (PBordFrGamma.point k))).symm
    exact congrArg (fun v => coherentNat.evalAt _ v)
      (Prod.ext (PBordFrGamma.pointEdge_δ_zero k) rfl)

/-- Restriction to the tangles of codimension `0` followed by evaluation at the point is, up to
homotopy, evaluation of field theories at the point. -/
theorem restriction_evalPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (h : (C.obj (1 : ℕ)).core =
      (underlyingEm.pointed 0 C).obj ((1 : Fin 2), op (cellIndex (0 + k) 0))) :
    HomotopyClass.mk ((Tang.restriction 0 C).app (op (zeroIndex k)) ≫
        Tang.monoidalFun.evalPoint 0 k (underlyingEm.pointed 0 C)) =
      HomotopyClass.mk (PBordFrGamma.evalPoint k C ≫ eqToHom h) := by
  refine (congrArg HomotopyClass.mk ((coherentHom.map_evalAt
    (F := Functor.uncurry.obj (PBordFrGamma k k)) (G := Functor.uncurry.obj C)
    (F' := arrowFunctor (Tang.empty 0 0 k)) (G' := underlyingEm.pointed 0 C)
    (arrowFunctor (deloopIndexUnit 0 k)) (arrowFunctor_deloopIndexUnit_comp_snd 0 k)
    (Tang.toBordPointed 0 k) (𝟙 (underlyingEm.pointed 0 C))
    ((1 : Fin 2), op (cellIndex (0 + k) 0)) (Tang.point 0 0 k)).trans
      (Category.comp_id _))).trans ?_
  have hx : ((Tang.toBordPointed 0 k).app ((1 : Fin 2), op (cellIndex (0 + k) 0))).app (op ⦋0⦌)
      (Tang.point 0 0 k) = PBordFrGamma.boxTuple ((tailIndex 0 k).obj (cellIndex (0 + k) 0))
        fun _ => standardIntervals _ 0 :=
    (congrArg (fun g : (Tang 0 0 k).obj (op (cellIndex (0 + k) 0)) ⟶
        (underlyingEm 0 (PBordFrGamma k k)).obj (op (cellIndex (0 + k) 0)) =>
      g.app (op ⦋0⦌) (Tang.point 0 0 k)) (Tang.toBordPointed_app 0 k _).2).trans toBord_point
  refine (congrArg (fun x => HomotopyClass.mk (coherentHom.evalAt _
    (F := Functor.uncurry.obj (PBordFrGamma k k)) (G := Functor.uncurry.obj C)
    (((1 : ℕ), op ((tailIndex 0 k).obj (cellIndex (0 + k) 0))) : SegalGamma × _) x)) hx).trans ?_
  exact homotopyClass_evalAt_boxTuple C (tailIndex_obj_cellIndex 0)

end HigherTangle
