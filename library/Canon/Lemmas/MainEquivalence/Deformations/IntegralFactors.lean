import Canon.Lemmas.MainEquivalence.Deformations.IntegratedOperators
import Canon.Lemmas.MainEquivalence.Deformations.TransportedIntegrals

/-!
# Operators on integrals, from integrals of transported maps

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_of_integratesTo`
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_whiskerLeft_unit`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- The other factor of a universal arrow from the unit. -/
theorem isUniversalArrowTo_whiskerLeft_unit {D E : Type*} [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory D] [BraidedCategory E] {R : D ⥤ E}
    [R.Braided] {H M : D} {Y : E} (i : 𝟙_ E ⟶ Y) [IsIso i] {h : Y ⟶ R.obj H}
    (hh : R.IsUniversalArrowTo (h ▷ R.obj M ≫ μ R H M)) :
    R.IsUniversalArrowTo ((ρ_ (R.obj M)).inv ≫ R.obj M ◁ (i ≫ h) ≫ μ R M H) := by
  have h₁ : (ρ_ (R.obj M)).inv ≫ R.obj M ◁ (i ≫ h) ≫ μ R M H =
      ((ρ_ (R.obj M)).inv ≫ R.obj M ◁ i ≫ (β_ _ _).hom) ≫ (h ▷ R.obj M ≫ μ R H M) ≫
        R.map (β_ M H).inv := by
    simp only [assoc]
    rw [braided_map_braiding_inv, Functor.Monoidal.μ_δ_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc]
    simp
  rw [h₁]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hh)

variable {A S S' D E : Type*} [Category* A] [Category* S] [Category* S'] [Category* D] [Category* E]
  [MonoidalCategory A] [MonoidalCategory S'] [MonoidalCategory D] [MonoidalCategory E] {P : S ⥤ S'}
  {Q₀ : S ⥤ D} {K : S' ⥤ E} [K.Monoidal] {R : D ⥤ E} [R.Monoidal] {e : P ⋙ K ≅ Q₀ ⋙ R}
  {Q : A ⥤ D} [Q.Monoidal] {G : A ⥤ E} (f : Q ⋙ R ≅ G) {H : D} {ℓ T : A}
  {h : 𝟙_ E ⟶ R.obj H} {c : Q.obj ℓ ⟶ H} {C : S'} {u : K.obj C ⟶ R.obj (Q.obj T ⊗ Q.obj ℓ)}

include f in
/-- **An operator on an integral factors through the integral of the transported map.** -/
theorem exists_comp_of_integratesTo
    (hR : ∀ M, R.IsUniversalArrowTo ((ρ_ (R.obj M)).inv ≫ R.obj M ◁ h ≫ μ R M H)) {B : S}
    {d : P.obj B ⟶ P.obj B ⊗ C} {M : D} {b : M ⟶ M ⊗ Q.obj T}
    (hb : ∃ j : Q₀.obj B ≅ M, IntegratesTo R h c u (transportedOperator e (𝟙 _) d)
      (j.hom ≫ b ≫ j.inv ▷ _)) {N F Z : A} {η : M ⟶ Q.obj N}
    (hη : Q.IsUniversalArrowTo (η ▷ Q.obj ℓ ≫ μ Q N ℓ)) {g : N ⟶ N ⊗ T}
    (hg : η ≫ withCoefficients Q g (𝟙 _) = b ≫ η ▷ _) {ζ : K.obj (P.obj B) ⟶ G.obj F}
    {ζ' : K.obj (P.obj B ⊗ C) ⟶ G.obj Z} (hζ' : G.IsUniversalArrowTo ζ') {φ : F ⟶ Z}
    (hφ : ζ ≫ G.map φ = K.map d ≫ ζ') :
    ∃ (p : N ⊗ ℓ ⟶ F) (p' : Z ⟶ N ⊗ T ⊗ ℓ), p ≫ φ ≫ p' = g ▷ ℓ ≫ (α_ _ _ _).hom := by
  obtain ⟨j, hj⟩ := hb
  have h₁ := hj.comp j.inv j.hom
  have h₂ : j.inv ≫ (j.hom ≫ b ≫ j.inv ▷ _) ≫ j.hom ▷ Q.obj T = b := by
    simp only [assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      comp_id]
  rw [h₂] at h₁
  refine h₁.exists_comp hR hη hg (ζ := R.map j.inv ≫ e.inv.app B ≫ ζ ≫ f.inv.app F)
    (ζ' := (R.map j.inv ≫ e.inv.app B) ▷ _ ≫ μ K _ _ ≫ ζ' ≫ f.inv.app Z) ?_ (φ := φ) ?_
  · have h₃ := (Functor.IsUniversalArrowTo.comp_iso_iff f.symm ζ').2 hζ'
    exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 h₃)
  · have h₃ := f.inv.naturality φ
    simp only [Functor.comp_map] at h₃
    simp only [assoc, ← h₃, transportedOperator]
    rw [reassoc_of% hφ]
    have h₄ : (e.hom.app B ⊗ₘ 𝟙 (K.obj C)) ≫ R.map j.hom ▷ K.obj C ≫
        (R.map j.inv ≫ e.inv.app B) ▷ K.obj C = 𝟙 _ := by
      rw [tensorHom_id, ← comp_whiskerRight, ← comp_whiskerRight, ← R.map_comp_assoc]
      simp
    rw [reassoc_of% h₄, Functor.Monoidal.δ_μ_assoc]

end SatakeTheory.MainEquivalence
