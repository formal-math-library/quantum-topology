import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions

/-!
# Actions along strongly cocartesian arrows

A group acts on an object over an operator.  If a map of operators respects actions of the group,
then the action moves along a strongly cocartesian arrow over this map, and maps out of the object
that respect the actions factor through maps that do.

See more: Grothendieck, *Revêtements étales et groupe fondamental*, Exposé VI.

## Main results

* `SatakeTheory.MainEquivalence.Deck.exists_carriedAction`: the action on the target.
* `SatakeTheory.MainEquivalence.Deck.exists_carriedMap`: maps from the target.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence.Deck

variable {G : Type} [Group G] {𝒴 O : Type*} [Category* 𝒴] [Category* O] {Q : 𝒴 ⥤ O} {a b c : O}
  {ρ : G → (a ⟶ a)} {ρ' : G → (b ⟶ b)} {ρ'' : G → (c ⟶ c)} {f : a ⟶ b} {g : b ⟶ c}

/-- **Actions move along strongly cocartesian arrows.** -/
theorem exists_carriedAction (X : ActedOver Q ρ) {y : 𝒴} {φ : X.obj ⟶ y}
    (hφ : Q.IsStronglyCocartesian f φ) (h₁ : ρ' 1 = 𝟙 b) (hρ : ∀ σ τ, ρ' (σ * τ) = ρ' σ ≫ ρ' τ)
    (hf : ∀ σ, ρ σ ≫ f = f ≫ ρ' σ) :
    ∃ (Y : ActedOver Q ρ') (e : Y.obj = y),
      ∀ σ, (X.move σ).hom ≫ φ ≫ eqToHom e.symm = (φ ≫ eqToHom e.symm) ≫ (Y.move σ).hom := by
  have hm (σ) : ∃ m : y ⟶ y, Q.IsHomLift (ρ' σ) m ∧ φ ≫ m = (X.move σ).hom ≫ φ := by
    have := X.isHomLift_move σ
    exact (Functor.IsStronglyCocartesian.universal_property Q f φ (ρ' σ) _ (hf σ) _).exists
  choose m hm hm' using hm
  have h₂ : (X.move 1).hom = 𝟙 _ := (cancel_epi (X.move 1).hom).1 (by
    rw [← X.move_mul, one_mul, Category.comp_id])
  have h₃ : m 1 = 𝟙 y := by
    have := hm 1
    have : Q.IsHomLift (ρ' 1) (𝟙 y) := h₁ ▸ IsHomLift.id (IsHomLift.codomain_eq Q f φ)
    exact Functor.IsStronglyCocartesian.ext Q f φ (ρ' 1) (by
      rw [hm', h₂, Category.id_comp, Category.comp_id])
  have h₄ (σ τ) : m (σ * τ) = m σ ≫ m τ := by
    have := hm (σ * τ)
    have := hm σ
    have := hm τ
    have : Q.IsHomLift (ρ' (σ * τ)) (m σ ≫ m τ) := hρ σ τ ▸ inferInstance
    exact Functor.IsStronglyCocartesian.ext Q f φ (ρ' (σ * τ)) (by
      rw [hm', X.move_mul, Category.assoc, ← hm' τ, ← Category.assoc, ← hm' σ, Category.assoc])
  refine ⟨⟨y, IsHomLift.codomain_eq Q f φ, fun σ => ⟨m σ, m σ⁻¹, ?_, ?_⟩, hm, h₄⟩, rfl, fun σ => ?_⟩
  · rw [← h₄, mul_inv_cancel, h₃]
  · rw [← h₄, inv_mul_cancel, h₃]
  · simp [hm']

/-- **Maps from an object with a carried action** respect the actions. -/
theorem exists_carriedMap {X : ActedOver Q ρ} {Y : ActedOver Q ρ'} {Z : ActedOver Q ρ''}
    {φ : X.obj ⟶ Y.obj} (hφ : Q.IsStronglyCocartesian f φ)
    (hφ' : ∀ σ, (X.move σ).hom ≫ φ = φ ≫ (Y.move σ).hom) (hg : ∀ σ, ρ' σ ≫ g = g ≫ ρ'' σ)
    {ψ : X.obj ⟶ Z.obj} (hψ : Q.IsStronglyCocartesian (f ≫ g) ψ)
    (hψ' : ∀ σ, (X.move σ).hom ≫ ψ = ψ ≫ (Z.move σ).hom) :
    ∃ χ : Y.obj ⟶ Z.obj, φ ≫ χ = ψ ∧ Q.IsStronglyCocartesian g χ ∧
      ∀ σ, (Y.move σ).hom ≫ χ = χ ≫ (Z.move σ).hom := by
  obtain ⟨χ, ⟨hχ, rfl⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property Q f φ g _ rfl ψ
  refine ⟨χ, rfl, Functor.IsStronglyCocartesian.of_comp Q (f := f) (φ := φ), fun σ => ?_⟩
  have := Y.isHomLift_move σ
  have := Z.isHomLift_move σ
  have : Q.IsHomLift (ρ' σ ≫ g) (χ ≫ (Z.move σ).hom) := hg σ ▸ inferInstance
  exact Functor.IsStronglyCocartesian.ext Q f φ (ρ' σ ≫ g) (by
    rw [← Category.assoc, ← hφ', Category.assoc, hψ', Category.assoc])

end SatakeTheory.MainEquivalence.Deck
