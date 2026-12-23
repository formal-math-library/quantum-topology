import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionSlices

/-!
# The double looping of a double delooping

A 3-uple Segal space that is contractible at the multi-indices with a zero among the first two
entries is, at one interval in the first two directions, its double looping.

## Main results

* `Supplements.isDwyerKanEquivalence_lastDirection_of_iteratedLooping`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Supplements

/-- The multi-indices with one interval in the first two directions. -/
def loopIndexIso : loopIndexFunctor 2 ≅ lastDirection ![⦋1⦌, ⦋1⦌] :=
  NatIso.ofComponents (fun K =>
    { hom := fun i => match i with | 0 => 𝟙 _ | 1 => 𝟙 _ | 2 => 𝟙 _
      inv := fun i => match i with | 0 => 𝟙 _ | 1 => 𝟙 _ | 2 => 𝟙 _
      hom_inv_id := funext fun i => match i with
        | 0 => Category.comp_id (𝟙 ⦋1⦌)
        | 1 => Category.comp_id (𝟙 ⦋1⦌)
        | 2 => Category.comp_id (𝟙 (K 0))
      inv_hom_id := funext fun i => match i with
        | 0 => Category.comp_id (𝟙 ⦋1⦌)
        | 1 => Category.comp_id (𝟙 ⦋1⦌)
        | 2 => Category.comp_id (𝟙 (K 0)) })
    fun f => funext fun i => match i with
      | 0 => (Category.comp_id (𝟙 ⦋1⦌))
      | 1 => (Category.comp_id (𝟙 ⦋1⦌))
      | 2 => (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm

variable {F F' : NUpleSimplicialSpace.{u} 3}

/-- The double looping at one interval in the first two directions. -/
def toLastDirection (F : NUpleSimplicialSpace.{u} 3) (x : F.Obj) :
    iteratedLooping (n := 1) 2 F x ⟶ (lastDirection ![⦋1⦌, ⦋1⦌]).op ⋙ F :=
  loopCells (n := 1) 2 F x ≫ Functor.whiskerRight (NatTrans.op loopIndexIso.inv) F

/-- The double looping of a double delooping is its row at one interval. -/
theorem isWeakEquivalence_toLastDirection (hF : ∀ K, SSet.KanComplex (F.obj K))
    (h : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F.obj (op c)))) (x : F.Obj) (K) :
    IsWeakEquivalence ((toLastDirection F x).app K) :=
  (isWeakEquivalence_toCell (n := 1) 2 F x hF (fun L i hi hL _ => h L <| by
    obtain rfl | rfl := (by decide : ∀ i : Fin 3, i.val < 2 → i = 0 ∨ i = 1) i hi
    exacts [.inl hL, .inr hL]) K.unop).comp
      (isWeakEquivalence_of_isIso (F.mapIso (loopIndexIso.symm.app K.unop).op).hom)

/-- A map of double deloopings is a Dwyer–Kan equivalence in the last direction for one interval in
the others, if it is one of double loopings. -/
theorem isDwyerKanEquivalence_lastDirection_of_iteratedLooping {t : F ⟶ F'} (hF : IsNUpleSegal F)
    (hF' : IsNUpleSegal F')
    (h : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F.obj (op c))))
    (h' : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F'.obj (op c)))) (x : F.Obj)
    (ht : IsDwyerKanEquivalence (iteratedLoopingMap (n := 1) 2 t (x := x) rfl)) :
    IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection ![⦋1⦌, ⦋1⦌]).op t) := by
  have k (K) : SSet.KanComplex (F.obj K) := IsNUpleSegal.kanComplex_obj hF 0 K.unop
  have k' (K) : SSet.KanComplex (F'.obj K) := IsNUpleSegal.kanComplex_obj hF' 0 K.unop
  have kl := kanComplex_iteratedLooping_obj (n := 1) 2 k x
  have kl' := kanComplex_iteratedLooping_obj (n := 1) 2 k' (objMap t x)
  have e := isWeakEquivalence_toLastDirection k h x
  have e' := isWeakEquivalence_toLastDirection k' h' (objMap t x)
  have s := (isNFoldSegal_ofSimplicial_iff _).2 (isSegalSpace_splitThird_comp hF ![⦋1⦌, ⦋1⦌])
  have s' := (isNFoldSegal_ofSimplicial_iff _).2 (isSegalSpace_splitThird_comp hF' ![⦋1⦌, ⦋1⦌])
  refine (isDwyerKanEquivalence_iff_of_levelwise (a := toLastDirection F x)
    (b := toLastDirection F' (objMap t x)) ?_
    ((isNFoldSegal_iff_of_levelwise _ kl (fun _ => k _) e).2 s)
    ((isNFoldSegal_iff_of_levelwise _ kl' (fun _ => k' _) e').2 s')
    s s' e e' kl kl' (fun _ => k _) fun _ => k' _).1 ht
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (iteratedLoopingMap_comp_cells (n := 1) 2 t rfl)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (loopCells (n := 1) 2 F x ≫ ·)
    (NatTrans.ext (funext fun K => (t.naturality _).symm))).trans (Category.assoc _ _ _).symm)

end Supplements

end
