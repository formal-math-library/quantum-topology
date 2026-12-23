import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Comparing functors between localised categories

Two functors of complexes with a natural map between them, one of which passes to a localisation and
the other to a localisation of some of the complexes.  Then there is a natural map between the
functors of localised categories, invertible where the first one is.

## Main results

* `SatakeTheory.nonempty_localisedIso`.
-/

open CategoryTheory

namespace SatakeTheory

variable {KY KX EY EX DY DX CY CX : Type*} [Category* KY] [Category* KX] [Category* EY]
  [Category* EX] [Category* DY] [Category* DX] [Category* CY] [Category* CX]
  {LY : KY ⥤ EY} {LX : KX ⥤ EX} {jY : KY ⥤ CY} {jX : KX ⥤ CX} {QY : CY ⥤ DY} {QX : CX ⥤ DX}
  {IY : EY ⥤ DY} {IX : EX ⥤ DX} {t : KY ⥤ KX} {T T' : CY ⥤ CX} {d : DY ⥤ DX} {L : EY ⥤ EX}

/-- Natural maps of functors of complexes pass to localised categories. -/
theorem exists_localisedTrans (W : MorphismProperty KY) [LY.IsLocalization W]
    (eY : LY ⋙ IY ≅ jY ⋙ QY) (eX : LX ⋙ IX ≅ jX ⋙ QX) (et : t ⋙ jX ≅ jY ⋙ T) (α : T' ⟶ T)
    (ed : QY ⋙ d ≅ T' ⋙ QX) (eL : LY ⋙ L ≅ t ⋙ LX) :
    ∃ β : IY ⋙ d ⟶ L ⋙ IX, ∀ K, IsIso (QX.map (α.app (jY.obj K))) → IsIso (β.app (LY.obj K)) := by
  let i₁ : LY ⋙ IY ⋙ d ≅ jY ⋙ T' ⋙ QX :=
    Functor.isoWhiskerRight eY d ≪≫ Functor.isoWhiskerLeft jY ed
  let i₂ : LY ⋙ L ⋙ IX ≅ jY ⋙ T ⋙ QX :=
    Functor.isoWhiskerRight eL IX ≪≫ Functor.isoWhiskerLeft t eX ≪≫ Functor.isoWhiskerRight et QX
  let γ := i₁.hom ≫ Functor.whiskerLeft jY (Functor.whiskerRight α QX) ≫ i₂.inv
  let _ : Localization.Lifting LY W (LY ⋙ IY ⋙ d) (IY ⋙ d) := ⟨Iso.refl _⟩
  let _ : Localization.Lifting LY W (LY ⋙ L ⋙ IX) (L ⋙ IX) := ⟨Iso.refl _⟩
  refine ⟨Localization.liftNatTrans LY W _ _ (IY ⋙ d) (L ⋙ IX) γ, fun K hK => ?_⟩
  rw [Localization.liftNatTrans_app]
  have : IsIso ((Functor.whiskerLeft jY (Functor.whiskerRight α QX)).app K) := hK
  have : IsIso (γ.app K) := by
    dsimp only [γ]
    rw [NatTrans.comp_app, NatTrans.comp_app]
    infer_instance
  infer_instance

/-- **Functors of localised categories agree** on the values of a functor `S` where the functors of
complexes do. -/
theorem nonempty_localisedIso (W : MorphismProperty KY) [LY.IsLocalization W]
    (eY : LY ⋙ IY ≅ jY ⋙ QY) (eX : LX ⋙ IX ≅ jX ⋙ QX) (et : t ⋙ jX ≅ jY ⋙ T) (α : T' ⟶ T)
    (ed : QY ⋙ d ≅ T' ⋙ QX) (eL : LY ⋙ L ≅ t ⋙ LX) {C : Type*} [Category* C] (S : C ⥤ EY)
    (h : ∀ c K, (LY.obj K ≅ S.obj c) → ∃ M, jY.obj K = M ∧ IsIso (QX.map (α.app M))) :
    Nonempty (S ⋙ IY ⋙ d ≅ S ⋙ L ⋙ IX) := by
  obtain ⟨β, hβ⟩ := exists_localisedTrans W eY eX et α ed eL
  have := Localization.essSurj LY W
  have (c : C) : IsIso ((Functor.whiskerLeft S β).app c) := by
    let i := LY.objObjPreimageIso (S.obj c)
    obtain ⟨_, rfl, hM⟩ := h c _ i
    exact (NatTrans.isIso_app_iff_of_iso β i).1 (hβ _ hM)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft S β)
  exact ⟨asIso (Functor.whiskerLeft S β)⟩

end SatakeTheory
