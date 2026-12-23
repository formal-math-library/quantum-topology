import Canon.Lemmas.MainEquivalence.Deformations.GysinMaps

/-!
# Squares of monoidal functors, next to each other

## Main definitions and results

* `SatakeTheory.MainEquivalence.pastedSquare`: two squares next to each other.
* `SatakeTheory.MainEquivalence.transportedOperator_pastedSquare`: maps with coefficients along them.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- The inverse of the identification of two functors. -/
theorem inv_app_eq_eqToHom {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {M : C} {h : F.obj M = G.obj M} (he : e.hom.app M = eqToHom h) :
    e.inv.app M = eqToHom h.symm := by
  rw [← cancel_epi (e.hom.app M), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]

variable {S S' D E D' E' : Type*} [Category* S] [Category* S'] [Category* D] [Category* E]
  [Category* D'] [Category* E'] {P : S ⥤ S'} {Q : S ⥤ D} {K : S' ⥤ E} {R : D ⥤ E} {Q' : D ⥤ D'}
  {K' : E ⥤ E'} {R' : D' ⥤ E'} (e : P ⋙ K ≅ Q ⋙ R) (e' : R ⋙ K' ≅ Q' ⋙ R')

/-- **Two squares** next to each other. -/
def pastedSquare : P ⋙ K ⋙ K' ≅ (Q ⋙ Q') ⋙ R' :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e K' ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Q e' ≪≫ (Functor.associator _ _ _).symm

@[simp]
theorem pastedSquare_hom_app (M : S) :
    (pastedSquare e e').hom.app M = K'.map (e.hom.app M) ≫ e'.hom.app (Q.obj M) := by
  simp [pastedSquare]

@[simp]
theorem pastedSquare_inv_app (M : S) :
    (pastedSquare e e').inv.app M = e'.inv.app (Q.obj M) ≫ K'.map (e.inv.app M) := by
  simp [pastedSquare]

variable {e e'} in
/-- Strict squares next to each other. -/
theorem exists_pastedSquare_hom_app (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (he' : ∀ M, ∃ h, e'.hom.app M = eqToHom h) (M : S) :
    ∃ h, (pastedSquare e e').hom.app M = eqToHom h := by
  obtain ⟨h, hM⟩ := he M
  obtain ⟨h', hM'⟩ := he' (Q.obj M)
  refine ⟨(congrArg K'.obj h).trans h', ?_⟩
  rw [pastedSquare_hom_app, hM, hM', eqToHom_map]
  exact eqToHom_trans _ _

variable [MonoidalCategory S'] [MonoidalCategory E] [MonoidalCategory E']

instance [MonoidalCategory S] [MonoidalCategory D] [MonoidalCategory D'] [P.Monoidal] [Q.Monoidal]
    [K.Monoidal] [R.Monoidal] [Q'.Monoidal] [K'.Monoidal] [R'.Monoidal]
    [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal e'.hom] :
    NatTrans.IsMonoidal (pastedSquare e e').hom := by
  simp only [pastedSquare, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

/-- Maps with coefficients along two squares. -/
theorem transportedOperator_pastedSquare [K.Monoidal] [K'.Monoidal] {C : S'} {L : E} {L' : E'}
    (l : K.obj C ⟶ L) (l' : K'.obj L ⟶ L') {B B' : S} (d : P.obj B ⟶ P.obj B' ⊗ C) :
    transportedOperator (pastedSquare e e') (K'.map l ≫ l') d =
      transportedOperator e' l' (transportedOperator e l d) := by
  simp only [transportedOperator, pastedSquare_inv_app, pastedSquare_hom_app, Functor.comp_map,
    Functor.map_comp, assoc, comp_δ, Functor.comp_obj, ← δ_natural_assoc, tensorHom_comp_tensorHom]

end SatakeTheory.MainEquivalence
