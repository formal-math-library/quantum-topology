import Canon.Lemmas.CobordismProgram.CalabiYau.CounitIdentification
import Canon.Lemmas.HigherCat.UnitCell
import Canon.Lemmas.StandardForms.AnySize.Counits
import Canon.Lemmas.StandardForms.AnySize.IdentityAdjoint

/-!
# Counits of adjunctions on two objects, in any universe

The counit of an adjunction in the full sub-(∞,2)-category on two objects is a counit for its own
pair, without any identification of composable pairs.  An identity is adjoint to itself, and for the
unit of a symmetric monoidal `(∞,2)`-category its counit is a cell of the unit.

## Main results

* `StandardForms.AnySize.isCounitOver_counit`
* `StandardForms.AnySize.isCounitOver_degenerate`: identities are adjoint to themselves.
* `StandardForms.AnySize.id_degenerateSimplex_unitCell`: the counit at the unit.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismProgram

noncomputable section

namespace StandardForms.AnySize

variable (Y : NUpleSimplicialSpace.{w} 2)

/-- The identity at the last vertex of a triangle is the one at the last vertex of its chain. -/
theorem edgeOf_triangleOf_two_two {Y : SimplicialObject (SimplicialObject SSet.{w})} {n : ℕ}
    (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b c : Fin (n + 1)) :
    edgeOf Y (triangleOf Y ω a b c) 2 2 = edgeOf Y ω (a ⊔ b ⊔ c) (a ⊔ b ⊔ c) := by
  unfold edgeOf triangleOf
  erw [map_op_map_op]
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋n⦌ => ((Y.map g.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i <;> simp [SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp] <;> rfl)))

/-- The counit of an adjunction is a counit for the first triangle of the adjunction: no
identification is needed. -/
theorem isCounitOver_counit (hY : IsCompleteNFoldSegal Y)
    {a : ULift.{w} (Fin 2) → Y.Obj}
    {ω : (((onObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow ((onObjects Y a) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (onObjects Y a) ω η ε) :
    IsCounitOver (onObjects.forget Y a)
      ((((onObjects.forget Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf (onObjects Y a) ω 0 1 2)) (ε.map ((onObjects.forget Y a).app (op ⦋1⦌))) := by
  have hS : IsSegalSpace (pairLevels Y _⦋1⦌) := isSegalSpace_splitFirst_obj hY.1.1 (op ⦋1⦌)
  let t := (((onObjects.forget Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
    (triangleOf (onObjects Y a) ω 0 1 2)
  let e := ε.map ((onObjects.forget Y a).app (op ⦋1⦌))
  have hends := (UnitCounitCellOf.map (onObjects.forget Y a) h).ends
  have htgt : e.tgt = edgeOf (pairLevels Y) t 2 2 := by
    refine hends.2.2.2.trans (Eq.trans ?_ ((congrArg (fun z => edgeOf (pairLevels Y) z 2 2)
      (triangleOf_map (onObjects.forget Y a) ω 0 1 2)).trans rfl))
    exact (edgeOf_triangleOf_two_two _ 0 1 2).symm
  refine ⟨htgt, ω, η, ε, HoArrow.id _, e, h, HoArrow.isIso_id _,
    HoArrow.src_id _, HoArrow.tgt_id _, ?_, ?_⟩
  · rw [HoArrow.map_id_arrow]
    erw [← triangleOf_map (onObjects.forget Y a)]
    have hd : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp (0 : Fin 5)
        (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left =
          SimplexCategory.mkOfLe (0 : Fin 5) (0 ⊔ 2) le_sup_left := by decide
    unfold triangleOf
    erw [map_op_map_op (Y := pairLevels Y) _ (SimplexCategory.δ 1), hd]
    have hu := CobordismProgram.isComposite_id_left_of_segal hS e
    rw [show e.src = _ from hends.2.2.1] at hu
    exact hu
  · rw [HoArrow.map_id_arrow]
    erw [show ((((pairLevels Y).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op).app
      (op ⦋0⦌)).app (op ⦋0⦌)) t = e.tgt from htgt.symm]
    exact CobordismProgram.isComposite_id_right_of_segal hS e

/-- Forgetting the label of a labelled copy of an object gives the object. -/
theorem onObjects.forget_labelledPoint {ι : Type w} {x : ι → Y.Obj} {o : Y.Obj}
    (hx : ∀ p, x p = o) (i : ι) :
    (((onObjects.forget Y x).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (labelledPoint Y hx i) =
      degenerateLevelPoint Y o ⦋0⦌ := by
  rw [onObjects.forget_app_app]
  exact hoPullback.fst_app_vertex _ _ _

/-- The identity of the identity of an object is the counit of the adjunction of that identity with
itself. -/
theorem isCounitOver_degenerate (o : Y.Obj) :
    IsCounitOver (onObjects.forget Y fun _ : ULift.{w} (Fin 2) => o)
      (degenerateSimplex (pairLevels Y) 2 (degenerateLevelPoint Y o ⦋0⦌))
      (HoArrow.id (degenerateSimplex (pairLevels Y) 1 (degenerateLevelPoint Y o ⦋0⦌))) := by
  let a : ULift.{w} (Fin 2) → Y.Obj := fun _ => o
  let z := labelledPoint Y (x := a) (o := o) (fun _ => rfl) ⟨0⟩
  let p := degenerateLevelPoint Y o ⦋0⦌
  have hp : ∀ n, (((onObjects.forget Y a).app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (degenerateSimplex (onObjects Y a) n z) = degenerateSimplex (pairLevels Y) n p := fun n =>
    (congrArg (fun t => (ConcreteCategory.hom ((t.app (op ⦋0⦌)).app (op ⦋0⦌))) z)
      ((onObjects.forget Y a).naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)).trans
      (congrArg (((pairLevels Y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
        |>.app (op ⦋0⦌)) (onObjects.forget_labelledPoint Y _ _))
  refine ⟨?_, _, _, _, HoArrow.id (degenerateSimplex (pairLevels Y) 2 p),
    HoArrow.id (degenerateSimplex (pairLevels Y) 1 p),
    unitCounitCellOf_degenerateSimplex z, HoArrow.isIso_id _, ?_, ?_, ?_, ?_⟩
  · rw [HoArrow.tgt_id]
    exact (map_degenerateSimplex (pairLevels Y)
      (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl) p).symm
  · rw [triangleOf_degenerateSimplex, HoArrow.src_id]
    exact (hp 2).symm
  · rw [HoArrow.tgt_id]
  · rw [HoArrow.map_id_arrow]
    erw [map_degenerateSimplex (pairLevels Y) (SimplexCategory.δ 1) p]
    exact HoArrow.isComposite_id _
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, hp 1]
    erw [map_degenerateSimplex (pairLevels Y) (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl) p]
    exact HoArrow.isComposite_id _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}

/-- The restrictions of the object of a unit are its unit cells. -/
theorem degenerateLevelPoint_unitCell (u : (C.obj (0 : ℕ)).Obj)
    {j : (Fin (1 + 1) → SimplexCategory)ᵒᵖ} (k : SimplexCategory)
    (g : op ((consFunctor 1).obj (k, zeroIndex 1)) ⟶ j) :
    ((C.obj (1 : ℕ)).map g).app _ (degenerateLevelPoint (C.obj (1 : ℕ))
      (unitCell C u (1 : ℕ) (op (zeroIndex (1 + 1)))) k) = unitCell C u (1 : ℕ) j :=
  (congrArg _ (unitCell_map_level C u (1 : ℕ) _)).trans (unitCell_map_level C u (1 : ℕ) _)

/-- A degenerate 2-cell on the object of a unit is the identity of the identity. -/
theorem id_degenerateSimplex_unitCell (u : (C.obj (0 : ℕ)).Obj) :
    HoArrow.id (degenerateSimplex (pairLevels (C.obj (1 : ℕ))) 1
        (degenerateLevelPoint (C.obj (1 : ℕ))
          (unitCell C u (1 : ℕ) (op (zeroIndex (1 + 1)))) ⦋0⦌)) =
      HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        (unitCell C u (1 : ℕ) cellTop.2)) := by
  rw [HoArrow.id_eq_ofEdge]
  refine congrArg HoArrow.ofEdge ?_
  refine (congrArg _ (degenerateLevelPoint_unitCell u ⦋0⦌ _)).trans
    ((unitCell_map_level C u (1 : ℕ) _).trans (Eq.symm ?_))
  exact unitCell_map_level C u (1 : ℕ) _

end StandardForms.AnySize
