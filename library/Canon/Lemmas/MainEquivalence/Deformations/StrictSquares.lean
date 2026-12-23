import Canon.Lemmas.MainEquivalence.Deformations.FibreIntegrals
import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.PastedSquares

/-!
# Integrals over the fibres along strict squares

Integrals over the fibres change base along squares of monoidal functors.  If the squares commute on
objects, then the maps that take part are equalities of objects.

## Main results

* `SatakeTheory.MainEquivalence.coefficients_baseChange`: the maps of coefficients.
* `SatakeTheory.MainEquivalence.IntegratesTo.baseChange_of_eqToHom`: the integrals.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {S₀ S S' D₀ D₁ D E : Type*} [Category* S₀] [Category* S] [Category* S'] [Category* D₀]
  [Category* D₁] [Category* D] [Category* E] [MonoidalCategory S₀] [MonoidalCategory S]
  [MonoidalCategory S'] [MonoidalCategory D₀] [MonoidalCategory D₁] [MonoidalCategory D]
  [MonoidalCategory E] {P : S₀ ⥤ D₁} [P.Monoidal] {U : D₁ ⥤ E} [U.Monoidal] {F : S₀ ⥤ S'}
  [F.Monoidal] {K : S' ⥤ E} [K.Monoidal] {R₁ : S ⥤ D₁} [R₁.Monoidal] {Q : S ⥤ D} [Q.Monoidal]
  {R : D ⥤ E} [R.Monoidal] {G₀ : D₀ ⥤ D₁} [G₀.Monoidal] {G₁ : D₀ ⥤ E} [G₁.Monoidal]
  (v : F ⋙ K ≅ P ⋙ U) [NatTrans.IsMonoidal v.hom] (e : Q ⋙ R ≅ R₁ ⋙ U) [NatTrans.IsMonoidal e.hom]
  (w : G₀ ⋙ U ≅ G₁) [NatTrans.IsMonoidal w.hom]

/-- Maps of coefficients change base. -/
theorem coefficients_baseChange (hv : ∀ M, ∃ h, v.hom.app M = eqToHom h)
    (he : ∀ M, ∃ h, e.hom.app M = eqToHom h) {N ℓ : S₀} {T ℓ₀ : S} (t : P.obj N ⟶ R₁.obj T)
    (h₁ : P.obj ℓ = R₁.obj ℓ₀) (h₂ : K.obj (F.obj N) = U.obj (P.obj N))
    (h₃ : U.obj (R₁.obj T) = R.obj (Q.obj T)) (h₄ : K.obj (F.obj ℓ) = R.obj (Q.obj ℓ₀)) :
    v.inv.app (N ⊗ ℓ) ≫ K.map (δ F N ℓ) ≫ δ K _ _ ≫
        ((eqToHom h₂ ≫ U.map t ≫ eqToHom h₃) ⊗ₘ eqToHom h₄) ≫ μ R _ _ =
      U.map (δ P N ℓ ≫ (t ⊗ₘ eqToHom h₁) ≫ μ R₁ T ℓ₀) ≫ e.inv.app (T ⊗ ℓ₀) ≫
        R.map (δ Q T ℓ₀) := by
  have h₅ : v.inv.app (N ⊗ ℓ) ≫ K.map (δ F N ℓ) ≫ δ K _ _ =
      U.map (δ P N ℓ) ≫ δ U _ _ ≫ (v.inv.app N ⊗ₘ v.inv.app ℓ) := by
    have h := NatTrans.IsMonoidal.tensor (τ := v.inv) N ℓ
    simp only [Functor.comp_obj, comp_μ, assoc] at h
    rw [← cancel_epi (U.map (μ P N ℓ)), ← cancel_epi (μ U _ _), reassoc_of% h]
    simp
  have h₆ : U.map (μ R₁ T ℓ₀) ≫ e.inv.app (T ⊗ ℓ₀) ≫ R.map (δ Q T ℓ₀) =
      δ U _ _ ≫ (e.inv.app T ⊗ₘ e.inv.app ℓ₀) ≫ μ R _ _ := by
    have h := NatTrans.IsMonoidal.tensor (τ := e.inv) T ℓ₀
    simp only [Functor.comp_obj, comp_μ, assoc] at h
    rw [← cancel_epi (μ U _ _), reassoc_of% h, Functor.Monoidal.map_μ_δ, comp_id,
      Functor.Monoidal.μ_δ_assoc]
  obtain ⟨_, h₇⟩ := hv N
  obtain ⟨_, h₈⟩ := hv ℓ
  obtain ⟨_, h₉⟩ := he T
  obtain ⟨_, h₀⟩ := he ℓ₀
  rw [reassoc_of% h₅, U.map_comp, U.map_comp, assoc, assoc, h₆, ← δ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, inv_app_eq_eqToHom v h₇,
    inv_app_eq_eqToHom v h₈, inv_app_eq_eqToHom e h₉, inv_app_eq_eqToHom e h₀]
  simp only [eqToHom_map, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, id_comp]

/-- **Integrals over the fibres change base along strict squares.** -/
theorem IntegratesTo.baseChange_of_eqToHom (hv : ∀ M, ∃ h, v.hom.app M = eqToHom h)
    (he : ∀ M, ∃ h, e.hom.app M = eqToHom h) (hw : ∀ M, ∃ h, w.hom.app M = eqToHom h) {H₀ : D₀}
    {h : 𝟙_ D₀ ⟶ H₀} {N ℓ : S₀} {H ℓ₀ T : S} {c : ℓ₀ ⟶ H} (t : P.obj N ⟶ R₁.obj T)
    (h₁ : P.obj ℓ = R₁.obj ℓ₀) (h₂ : K.obj (F.obj N) = U.obj (P.obj N))
    (h₃ : U.obj (R₁.obj T) = R.obj (Q.obj T)) (h₄ : K.obj (F.obj ℓ) = R.obj (Q.obj ℓ₀))
    (h₅ : G₀.obj H₀ = R₁.obj H) (h₆ : G₁.obj H₀ = R.obj (Q.obj H)) {Y : S}
    {β : R₁.obj Y ⟶ R₁.obj Y ⊗ P.obj (N ⊗ ℓ)} {b : Y ⟶ Y ⊗ T}
    (hβ : IntegratesTo R₁ (ε G₀ ≫ G₀.map h ≫ eqToHom h₅) c
      (δ P N ℓ ≫ (t ⊗ₘ eqToHom h₁) ≫ μ R₁ T ℓ₀) β b) {B : E} (g : U.obj (R₁.obj Y) = B)
    (i : B = R.obj (Q.obj Y)) (l : U.obj (P.obj (N ⊗ ℓ)) = K.obj (F.obj (N ⊗ ℓ))) :
    IntegratesTo R (ε G₁ ≫ G₁.map h ≫ eqToHom h₆) (Q.map c)
      (K.map (δ F N ℓ) ≫ δ K _ _ ≫ ((eqToHom h₂ ≫ U.map t ≫ eqToHom h₃) ⊗ₘ eqToHom h₄) ≫ μ R _ _)
      (eqToHom i.symm ≫ (eqToHom g.symm ≫ withCoefficients U β (eqToHom l) ≫ eqToHom g ▷ _) ≫
        eqToHom i ▷ _) (Q.map b ≫ δ Q Y T) := by
  obtain ⟨_, h₇⟩ := hv (N ⊗ ℓ)
  obtain ⟨_, h₈⟩ := he H
  obtain ⟨_, h₉⟩ := hw H₀
  obtain ⟨_, h₀⟩ := he Y
  have hh : (ε G₁ ≫ G₁.map h ≫ eqToHom h₆) ≫ e.hom.app H =
      ε U ≫ U.map (ε G₀ ≫ G₀.map h ≫ eqToHom h₅) := by
    have h' : ε U ≫ U.map (ε G₀ ≫ G₀.map h) = ε G₁ ≫ G₁.map h ≫ w.inv.app H₀ := by
      rw [← NatTrans.IsMonoidal.unit (τ := w.hom), assoc, ← w.hom.naturality_assoc]
      simp
    rw [← assoc (ε G₀), U.map_comp, reassoc_of% h', inv_app_eq_eqToHom w h₉, h₈]
    simp only [assoc, eqToHom_map, eqToHom_trans]
  have h' : eqToHom i.symm ≫ (eqToHom g.symm ≫ withCoefficients U β (eqToHom l) ≫
      eqToHom g ▷ _) ≫ eqToHom i ▷ _ = e.hom.app Y ≫ U.map β ≫ δ U _ _ ≫
        (e.inv.app Y ⊗ₘ v.inv.app (N ⊗ ℓ)) := by
    subst g
    rw [h₀, inv_app_eq_eqToHom e h₀, inv_app_eq_eqToHom v h₇, tensorHom_def']
    simp [withCoefficients]
  rw [h']
  exact hβ.baseChange e hh (coefficients_baseChange v e hv he t h₁ h₂ h₃ h₄)

end SatakeTheory.MainEquivalence
