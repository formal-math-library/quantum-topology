import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.Deformations.FibreIntegrals
import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients

/-!
# Operators on integrals, from integrals over the fibres

Let a map `a : R M ⟶ R M ⊗ L` with coefficients have the operator `b : M ⟶ M ⊗ T` as its integral
over the fibres of a projection, and let `N` be the integral of `M` over the base. Then the operator
that `b` gives on `N` factors through the integral of `a`.

## Main results

* `SatakeTheory.MainEquivalence.IntegratesTo.exists_comp`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {A D E : Type*} [Category* A] [Category* D] [Category* E] [MonoidalCategory A]
  [MonoidalCategory D] [MonoidalCategory E] {R : D ⥤ E} [R.Monoidal] {Q : A ⥤ D} [Q.Monoidal]
  {H : D} {ℓ T : A} {h : 𝟙_ E ⟶ R.obj H} {c : Q.obj ℓ ⟶ H} {L : E}
  {u : L ⟶ R.obj (Q.obj T ⊗ Q.obj ℓ)}

/-- **An operator on an integral factors through the integral of the map over the total space**: `F`
and `Z` are the integrals of the source and of the target of `a`. -/
theorem IntegratesTo.exists_comp
    (hR : ∀ M, R.IsUniversalArrowTo ((ρ_ (R.obj M)).inv ≫ R.obj M ◁ h ≫ μ R M H))
    {M : D} {N F Z : A} {a : R.obj M ⟶ R.obj M ⊗ L} {b : M ⟶ M ⊗ Q.obj T}
    (hab : IntegratesTo R h c u a b) {η : M ⟶ Q.obj N}
    (hη : Q.IsUniversalArrowTo (η ▷ Q.obj ℓ ≫ μ Q N ℓ)) {g : N ⟶ N ⊗ T}
    (hg : η ≫ withCoefficients Q g (𝟙 _) = b ≫ η ▷ _) {ζ : R.obj M ⟶ R.obj (Q.obj F)}
    {ζ' : R.obj M ⊗ L ⟶ R.obj (Q.obj Z)} (hζ' : (Q ⋙ R).IsUniversalArrowTo ζ') {φ : F ⟶ Z}
    (hφ : ζ ≫ R.map (Q.map φ) = a ≫ ζ') :
    ∃ (p : N ⊗ ℓ ⟶ F) (p' : Z ⟶ N ⊗ T ⊗ ℓ), p ≫ φ ≫ p' = g ▷ ℓ ≫ (α_ _ _ _).hom := by
  obtain ⟨x, hx⟩ := (hR M (Q.obj F)).2 ζ
  obtain ⟨p, hp⟩ := (hη F).2 (M ◁ c ≫ x)
  obtain ⟨p', hp'⟩ := (hζ' (N ⊗ T ⊗ ℓ)).2 (R.map η ▷ L ≫ R.obj (Q.obj N) ◁ u ≫
    μ R _ _ ≫ R.map (Q.obj N ◁ μ Q T ℓ ≫ μ Q N (T ⊗ ℓ)))
  obtain ⟨y, hy, hy'⟩ := hab
  refine ⟨p, p', (hη _).1 ?_⟩
  have h₁ : x ≫ Q.map (φ ≫ p') = y ≫ η ▷ _ ≫ Q.obj N ◁ μ Q T ℓ ≫ μ Q N (T ⊗ ℓ) := by
    refine (hR M _).1 ?_
    simp only [Functor.comp_map, assoc, R.map_comp, Q.map_comp] at hx hp' ⊢
    rw [reassoc_of% hx, reassoc_of% hφ, hp', reassoc_of% hy, ← μ_natural_left_assoc,
      whisker_exchange_assoc]
  have h₂ : η ≫ Q.map g = b ≫ η ▷ _ ≫ μ Q N T := by
    rw [← assoc b, ← hg]
    simp [withCoefficients]
  simp only [assoc, Q.map_comp p] at hp ⊢
  rw [reassoc_of% hp, h₁, reassoc_of% hy', Q.map_comp, ← μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, h₂]
  simp

end SatakeTheory.MainEquivalence
