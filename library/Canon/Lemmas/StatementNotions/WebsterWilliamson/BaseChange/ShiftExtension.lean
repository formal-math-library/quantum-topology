/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Shift/Localization.lean
  Copyright (c) 2023 Joël Riou. Authors: Joël Riou
-/
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Functors that commute with the shift on direct summands

Let every object of a category be a direct summand of a value of a functor `L`. Then a functor on
this category commutes with the shift, if its composition with `L` does.

## Main definitions and results

* `WebsterWilliamson.natTrans_ext_of_retract`: natural transformations that agree on the values
  of `L`.
* `WebsterWilliamson.commShiftOfRetract`: functors that commute with the shift.
-/

open CategoryTheory Functor

namespace WebsterWilliamson

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {L : C ⥤ D}
  (hL : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (L.obj X)))

include hL in
/-- Natural transformations agree, if they agree on the values of the functor `L`. -/
theorem natTrans_ext_of_retract {G G' : D ⥤ E} {σ τ : G ⟶ G'}
    (h : ∀ X, σ.app (L.obj X) = τ.app (L.obj X)) : σ = τ := by
  ext Y
  obtain ⟨X, ⟨r⟩⟩ := hL Y
  rw [← cancel_mono (G'.map r.i), ← σ.naturality, ← τ.naturality, h]

variable {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A] [L.CommShift A]
  {F : C ⥤ E} [F.CommShift A] {F' : D ⥤ E} (e : L ⋙ F' ≅ F)
  (iso : ∀ a : A, shiftFunctor D a ⋙ F' ≅ F' ⋙ shiftFunctor E a)
  (hiso : ∀ a X, (iso a).hom.app (L.obj X) = F'.map ((L.commShiftIso a).inv.app X) ≫
    e.hom.app (X⟦a⟧) ≫ (F.commShiftIso a).hom.app X ≫ (shiftFunctor E a).map (e.inv.app X))

/-- A functor commutes with the shift, if its composition with the functor `L` does. -/
@[implicit_reducible]
def commShiftOfRetract : F'.CommShift A where
  commShiftIso := iso
  commShiftIso_zero := by
    ext1
    refine natTrans_ext_of_retract hL fun X ↦ ?_
    dsimp
    simp only [hiso, comp_obj, commShiftIso_zero, CommShift.isoZero_inv_app, map_comp,
      CommShift.isoZero_hom_app, Category.assoc, ← NatTrans.naturality_assoc,
      ← NatTrans.naturality]
    dsimp
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, id_obj, map_id,
      Category.id_comp, Iso.hom_inv_id_app_assoc]
  commShiftIso_add a b := by
    ext1
    refine natTrans_ext_of_retract hL fun X ↦ ?_
    dsimp
    simp only [hiso, comp_obj, commShiftIso_add, CommShift.isoAdd_inv_app, map_comp,
      CommShift.isoAdd_hom_app, Category.assoc]
    congr 1
    rw [← cancel_epi (F'.map ((shiftFunctor D b).map ((L.commShiftIso a).hom.app X))),
      ← F'.map_comp_assoc, ← map_comp, Iso.hom_inv_id_app, map_id, map_id, Category.id_comp]
    conv_lhs =>
      erw [← NatTrans.naturality_assoc]
      dsimp
      rw [← Functor.map_comp_assoc, ← map_comp_assoc, Category.assoc,
        ← map_comp, Iso.inv_hom_id_app]
      dsimp
      rw [map_id, Category.comp_id, ← NatTrans.naturality]
      dsimp
    conv_rhs =>
      erw [← NatTrans.naturality_assoc]
      dsimp
      rw [← Functor.map_comp_assoc, ← map_comp, Iso.hom_inv_id_app]
      dsimp
      rw [map_id, map_id, Category.id_comp, hiso,
        Category.assoc, Category.assoc, Category.assoc, ← map_comp_assoc,
        Iso.inv_hom_id_app, map_id, Category.id_comp]

theorem commShift_of_retract : letI := commShiftOfRetract hL e iso hiso
    NatTrans.CommShift e.hom A := by
  let := commShiftOfRetract hL e iso hiso
  refine ⟨fun a ↦ ?_⟩
  ext X
  have h : (F'.commShiftIso a).hom.app (L.obj X) = _ := hiso a X
  simp [commShiftIso_comp_hom_app, h, ← Functor.map_comp_assoc, ← Functor.map_comp]

end WebsterWilliamson
