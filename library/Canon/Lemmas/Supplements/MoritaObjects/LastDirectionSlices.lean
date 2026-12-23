import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.Supplements.MoritaObjects.LastDirection

/-!
# Slices of a 3-uple simplicial space and its last direction

The slices of a 3-uple simplicial space in its last direction are the rows of the simplicial object
in 2-uple simplicial spaces that its last direction gives; the other slices are those of its levels.

## Main results

* `Supplements.sliceLastIso`, `Supplements.sliceCastSuccIso`: the slices.
* `Supplements.isNUpleSegal_joinThird`: the Segal conditions.
* `Supplements.isSegalSpace_splitThird_comp`, `Supplements.isSegalSpace_slice_splitThird_obj`:
  the same for the simplicial object of a given space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

namespace Supplements

/-- Inserting a simplex at the last place and splitting it off again. -/
theorem sliceFunctor_last_comp_lastEntry (x : Fin 3 → SimplexCategory) :
    sliceFunctor (Fin.last 2) x ⋙ lastEntry =
      (𝟭 SimplexCategory).prod' ((Functor.const _).obj ((initFunctor 2).obj x)) := by
  show (sliceFunctor (Fin.last 2) x ⋙ Pi.eval (fun _ : Fin 3 => SimplexCategory) (Fin.last 2)).prod'
    (sliceFunctor (Fin.last 2) x ⋙ initFunctor 2) = _
  rw [sliceFunctor_last_comp_eval, sliceFunctor_last_comp_initFunctor]

/-- Inserting a simplex at another place and splitting off the last entry. -/
theorem sliceFunctor_castSucc_comp_lastEntry (i : Fin 2) (x : Fin 3 → SimplexCategory) :
    sliceFunctor i.castSucc x ⋙ lastEntry =
      ((Functor.const _).obj (x 2)).prod' (sliceFunctor i ((initFunctor 2).obj x)) := by
  show (sliceFunctor i.castSucc x ⋙ Pi.eval (fun _ : Fin 3 => SimplexCategory) (Fin.last 2)).prod'
    (sliceFunctor i.castSucc x ⋙ initFunctor 2) = _
  rw [sliceFunctor_castSucc_comp_eval, sliceFunctor_castSucc_comp_initFunctor]
  rfl

variable (S : SimplicialObject (NUpleSimplicialSpace.{u} 2))

/-- A slice in the last direction is a row. -/
def sliceLastIso (x : Fin 3 → SimplexCategory) : (joinThird.obj S).slice (Fin.last 2) x ≅
    S ⋙ (evaluation _ _).obj (op ((initFunctor 2).obj x)) :=
  eqToIso (congrArg (fun F : SimplexCategory ⥤ SimplexCategory × (Fin 2 → SimplexCategory) =>
    F.op ⋙ (prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj S)
      (sliceFunctor_last_comp_lastEntry x)) ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
        fun {a b} f => by
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact (congrArg ((S.map f).app _ ≫ ·) ((S.obj b).map_id _)).trans (Category.comp_id _)

/-- A slice in another direction is a slice of a level. -/
def sliceCastSuccIso (i : Fin 2) (x : Fin 3 → SimplexCategory) :
    (joinThird.obj S).slice i.castSucc x ≅ (S.obj (op (x 2))).slice i ((initFunctor 2).obj x) :=
  eqToIso (congrArg (fun F : SimplexCategory ⥤ SimplexCategory × (Fin 2 → SimplexCategory) =>
    F.op ⋙ (prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj S)
      (sliceFunctor_castSucc_comp_lastEntry i x)) ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
        fun {a b} f => by
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact (congrArg (· ≫ (S.obj (op (x 2))).map ((sliceFunctor i _).op.map f))
            (NatTrans.congr_app (S.map_id _) _)).trans (Category.id_comp _)

variable {S}

/-- The 3-uple simplicial space of a simplicial object has the Segal conditions when the rows and
the slices of the levels have them. -/
theorem isNUpleSegal_joinThird
    (h : ∀ κ : Fin 2 → SimplexCategory, IsSegalSpace (S ⋙ (evaluation _ _).obj (op κ)))
    (h' : ∀ (a : SimplexCategory) (i : Fin 2) (κ : Fin 2 → SimplexCategory),
      IsSegalSpace ((S.obj (op a)).slice i κ)) : IsNUpleSegal (joinThird.obj S) := fun i x =>
  Fin.lastCases (motive := fun i => IsSegalSpace ((joinThird.obj S).slice i x))
    ((h _).of_iso (sliceLastIso S x).symm)
    (fun i => (h' _ i _).of_iso (sliceCastSuccIso S i x).symm) i

/-- Forgetting a last entry that was put behind a multi-index. -/
theorem initFunctor_obj_appendEntry (a : SimplexCategory) (κ : Fin 2 → SimplexCategory) :
    (initFunctor 2).obj (appendEntry.obj (a, κ)) = κ :=
  funext fun i => match i with | 0 => rfl | 1 => rfl

variable {Y : NUpleSimplicialSpace.{u} 3}

/-- Splitting off the last direction keeps the Segal conditions. -/
theorem isNUpleSegal_joinThird_splitThird (hY : IsNUpleSegal Y) :
    IsNUpleSegal (joinThird.obj (splitThird.obj Y)) := fun i x =>
  (hY i x).of_iso (Functor.isoWhiskerLeft (sliceFunctor i x).op (splitJoinThird.symm.app Y))

/-- The rows in the last direction are Segal spaces. -/
theorem isSegalSpace_splitThird_comp (hY : IsNUpleSegal Y) (κ : Fin 2 → SimplexCategory) :
    IsSegalSpace (splitThird.obj Y ⋙ (evaluation _ _).obj (op κ)) := by
  have h := (isNUpleSegal_joinThird_splitThird hY (Fin.last 2) (appendEntry.obj (⦋0⦌, κ))).of_iso
    (sliceLastIso _ _)
  rwa [initFunctor_obj_appendEntry] at h

/-- The levels in the last direction keep the Segal conditions in the others. -/
theorem isSegalSpace_slice_splitThird_obj (hY : IsNUpleSegal Y) (a : SimplexCategory) (i : Fin 2)
    (κ : Fin 2 → SimplexCategory) : IsSegalSpace (((splitThird.obj Y).obj (op a)).slice i κ) := by
  have h := (isNUpleSegal_joinThird_splitThird hY i.castSucc (appendEntry.obj (a, κ))).of_iso
    (sliceCastSuccIso _ i _)
  rwa [initFunctor_obj_appendEntry] at h

end Supplements
