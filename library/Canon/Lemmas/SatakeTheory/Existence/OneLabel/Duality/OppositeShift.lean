import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Shift.ShiftedHomOpposite
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-!
# Shifts of opposite categories and contravariant functors

The shift by `n` of an opposite category is the opposite of the shift by `-n`.  Functors and
transformations which commute with shifts do so after passing to opposites, and a transformation
of functors on a localization commutes with shifts when it does so before localizing.

## Main results

* `CategoryTheory.shift_comm_of_op`: commutation with a shift for a transformation of contravariant
  functors.
* `CategoryTheory.ShiftedHom.opEquiv_map`: opposite shifted maps and functors.
* `CategoryTheory.NatTrans.commShift_of_whiskerLeft`: descent along a localization.
-/

noncomputable section

open Opposite

namespace CategoryTheory

open Pretriangulated Pretriangulated.Opposite

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]

instance Functor.commShift_opComp (F : C ⥤ D) (G : D ⥤ E) [F.CommShift ℤ] [G.CommShift ℤ] :
    NatTrans.CommShift (Functor.opComp F G).hom ℤ where
  shift_comm n := by
    ext K
    have h : (G.map ((shiftFunctorOpIso D n (-n) (add_neg_cancel n)).inv.app
        (op (F.obj K.unop))).unop).op ≫ (G.map ((shiftFunctorOpIso D n (-n)
          (add_neg_cancel n)).hom.app (op (F.obj K.unop))).unop).op = 𝟙 _ := by
      rw [← op_comp, ← G.map_comp, ← unop_comp, Iso.inv_hom_id_app, unop_id, G.map_id, op_id]
    simp [Functor.op_commShiftIso_hom_app _ _ n (-n) (add_neg_cancel n),
      Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_inv_app, reassoc_of% h]

/-- The image of the opposite of a shifted map is the opposite of the image. -/
theorem ShiftedHom.opEquiv_map {X Y : C} {n : ℤ} (x : ShiftedHom X Y n) (F : C ⥤ D)
    [F.CommShift ℤ] : (ShiftedHom.opEquiv n x).map F.op = ShiftedHom.opEquiv n (x.map F) := by
  obtain ⟨y, rfl⟩ := (ShiftedHom.opEquiv n).symm.surjective x
  apply (ShiftedHom.opEquiv n).symm.injective
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ShiftedHom.opEquiv_symm_apply,
    ShiftedHom.opEquiv_symm_apply, ShiftedHom.map, ShiftedHom.map, F.map_comp,
    Functor.map_opShiftFunctorEquivalence_unitIso_inv_app_unop]
  simp

/-- A transformation of functors on a localization commutes with shifts if it does so before
localizing. -/
theorem NatTrans.commShift_of_whiskerLeft (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [L.CommShift ℤ] {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    [NatTrans.CommShift (Functor.whiskerLeft L τ) ℤ] : NatTrans.CommShift τ ℤ where
  shift_comm n := by
    refine Localization.natTrans_ext L W fun X => ?_
    have h := NatTrans.shift_app_comm (Functor.whiskerLeft L τ) n X
    rw [← cancel_epi (F.map ((L.commShiftIso n).hom.app X))]
    simpa [Functor.commShiftIso_comp_hom_app] using h

end

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [HasShift E' ℤ]
  {G : Cᵒᵖ ⥤ E} [G.CommShift ℤ] {G' : Dᵒᵖ ⥤ E'} [G'.CommShift ℤ]
  {F : C ⥤ D} [F.CommShift ℤ] {F' : E ⥤ E'} [F'.CommShift ℤ]

/-- A transformation of contravariant functors commutes with a shift if it does so for isomorphisms
`G(K)[n] ≅ G(K[-n])` which give those of the functors. -/
theorem shift_comm_of_op (τ : G ⋙ F' ⟶ F.op ⋙ G') (n m : ℤ) (h : n + m = 0)
    (σ : ∀ K : C, (G.obj (op K))⟦n⟧ ≅ G.obj (op (K⟦m⟧)))
    (hσ : ∀ K : Cᵒᵖ, (G.commShiftIso n).hom.app K =
      G.map ((shiftFunctorOpIso C n m h).hom.app K) ≫ (σ K.unop).inv)
    (σ' : ∀ K : D, (G'.obj (op K))⟦n⟧ ≅ G'.obj (op (K⟦m⟧)))
    (hσ' : ∀ K : Dᵒᵖ, (G'.commShiftIso n).hom.app K =
      G'.map ((shiftFunctorOpIso D n m h).hom.app K) ≫ (σ' K.unop).inv)
    (hτ : ∀ K : C, F'.map (σ K).hom ≫ τ.app (op (K⟦m⟧)) ≫
        G'.map ((F.commShiftIso m).inv.app K).op =
      (F'.commShiftIso n).hom.app (G.obj (op K)) ≫ (τ.app (op K))⟦n⟧' ≫ (σ' (F.obj K)).hom) :
    ((G ⋙ F').commShiftIso n).hom ≫ Functor.whiskerRight τ _ =
      Functor.whiskerLeft _ τ ≫ ((F.op ⋙ G').commShiftIso n).hom := by
  ext K
  have e₁ := τ.naturality ((shiftFunctorOpIso C n m h).hom.app K)
  have e₂ : F'.map (σ K.unop).inv ≫ (F'.commShiftIso n).hom.app (G.obj K) ≫ (τ.app K)⟦n⟧' =
      (τ.app (op (K.unop⟦m⟧)) ≫ G'.map ((F.commShiftIso m).inv.app K.unop).op) ≫
        (σ' (F.obj K.unop)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc]
    exact (F'.mapIso (σ K.unop)).inv_comp_eq.2 (hτ K.unop).symm
  have e₃ : G'.map ((shiftFunctorOpIso D n m h).inv.app (op (F.obj K.unop))) ≫
      G'.map ((shiftFunctorOpIso D n m h).hom.app (op (F.obj K.unop))) = 𝟙 _ := by
    rw [← G'.map_comp, Iso.inv_hom_id_app, G'.map_id]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, hσ, hσ', Functor.map_comp, Category.assoc,
    Functor.op_commShiftIso_hom_app _ K n m h]
  refine (congrArg (F'.map (G.map ((shiftFunctorOpIso C n m h).hom.app K)) ≫ ·) e₂).trans ?_
  refine Eq.trans ?_ (congrArg (fun a => τ.app _ ≫
    G'.map (F.map ((shiftFunctorOpIso C n m h).hom.app K).unop).op ≫
      G'.map ((F.commShiftIso m).inv.app K.unop).op ≫ a ≫ (σ' (F.obj K.unop)).inv) e₃).symm
        |>.trans ?_
  · erw [Category.id_comp, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G'.map ((F.commShiftIso m).inv.app
      K.unop).op ≫ (σ' (F.obj K.unop)).inv) e₁).trans (Category.assoc _ _ _))
  · rw [Category.assoc]
    rfl

end CategoryTheory

end
