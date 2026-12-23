import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPastingWords

/-!
# Powers of a state

For a 2-morphism from the identity of the unit to an endomorphism of the unit, its powers are
fixed by shuffles and are carried to powers by every 2-morphism generated in closed form from
2-morphisms that do so.

## Main definitions

* `SymmetricMonoidalBicategory.statePow`: the powers of a state.

## Main results

* `SymmetricMonoidalBicategory.IsShuffle.statePow_comp`.
* `SymmetricMonoidalPresentation.Free.IsClosedPasting.statePow_comp`.
-/

universe w v u

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory MonoidalCategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {C : (unit : B) ⟶ unit} (x : 𝟙_ ((unit : B) ⟶ unit) ⟶ C)

/-- The powers of a state. -/
noncomputable def statePow : ∀ n : ℕ, 𝟙_ ((unit : B) ⟶ unit) ⟶ endoPow C n
  | 0 => 𝟙 _
  | n + 1 => (λ_ _).inv ≫ (statePow n ⊗ₘ x)

/-- Powers of a state one after the other are a power. -/
theorem statePow_add (j : ℕ) : ∀ n : ℕ,
    (λ_ _).inv ≫ (statePow x j ⊗ₘ statePow x n) ≫ (endoPowAdd C j n).hom = statePow x (j + n)
  | 0 => by
    change (λ_ _).inv ≫ (statePow x j ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = _
    simp [MonoidalCategory.tensorHom_id, unitors_equal]
  | n + 1 => by
    change (λ_ _).inv ≫ (statePow x j ⊗ₘ ((λ_ _).inv ≫ (statePow x n ⊗ₘ x))) ≫
      ((α_ _ _ _).inv ≫ (endoPowAdd C j n).hom ▷ C) = (λ_ _).inv ≫ (statePow x (j + n) ⊗ₘ x)
    rw [← statePow_add j n]
    simp [MonoidalCategory.tensorHom_def', MonoidalCategory.whisker_exchange_assoc,
      unitors_inv_equal]

/-- Exchanging two equal states does nothing. -/
theorem pow_braiding {P : (unit : B) ⟶ unit} (p : 𝟙_ _ ⟶ P) :
    ((λ_ _).inv ≫ (((λ_ _).inv ≫ (p ⊗ₘ x)) ⊗ₘ x)) ≫
        (α_ P C C).hom ≫ P ◁ (β_ C C).hom ≫ (α_ P C C).inv =
      (λ_ _).inv ≫ (((λ_ _).inv ≫ (p ⊗ₘ x)) ⊗ₘ x) := by
  have e : ((λ_ (𝟙_ ((unit : B) ⟶ unit))).inv ≫ (x ⊗ₘ x)) ≫ (β_ C C).hom =
      (λ_ _).inv ≫ (x ⊗ₘ x) := by
    rw [Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
    simp [unitors_equal]
  have r : (((λ_ _).inv ≫ (p ⊗ₘ x)) ⊗ₘ x) ≫ (α_ P C C).hom =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (p ⊗ₘ ((λ_ _).inv ≫ (x ⊗ₘ x))) := by
    simp [MonoidalCategory.tensorHom_def', MonoidalCategory.whisker_exchange_assoc,
      unitors_inv_equal, unitors_equal]
  rw [Category.assoc, reassoc_of% r, tensorHom_comp_whiskerLeft_assoc, e, ← reassoc_of% r,
    Iso.hom_inv_id, Category.comp_id]

/-- Shuffles fix the powers of a state. -/
theorem IsShuffle.statePow_comp {n : ℕ} {σ : endoPow C n ≅ endoPow C n} (h : IsShuffle C σ) :
    statePow x n ≫ σ.hom = statePow x n := by
  induction h with
  | refl n => exact Category.comp_id _
  | braid n => exact pow_braiding x (statePow x n)
  | @symm n θ _ ih => exact (Iso.comp_inv_eq θ).2 ih.symm
  | trans _ _ ih ih' => rw [Iso.trans_hom, reassoc_of% ih, ih']
  | @succ n θ _ ih =>
    change ((λ_ _).inv ≫ (statePow x n ⊗ₘ x)) ≫ θ.hom ▷ C = (λ_ _).inv ≫ (statePow x n ⊗ₘ x)
    rw [Category.assoc, tensorHom_comp_whiskerRight, ih]

end Canon.SymmetricMonoidalBicategory

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory MonoidalCategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalBicategory

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P}
  {Q : ∀ ⦃f g : (unit : Free P) ⟶ unit⦄, (f ⟶ g) → Prop}
  {C : (unit : Free P) ⟶ unit}

/-- What is generated in closed form from cells carrying powers of a state to powers does so. -/
theorem IsClosedPasting.statePow_comp (x : 𝟙_ ((unit : Free P) ⟶ unit) ⟶ C)
    (hpow : ∀ f : (unit : Free P) ⟶ unit, ∃ (n : ℕ) (φ : f ≅ endoPow C n), IsPastingIso p φ)
    (hcoh : ∀ {a b : ℕ} (θ : endoPow C a ⟶ endoPow C b), IsPastingOf p θ →
      statePow x a ≫ θ = statePow x b)
    (hQ : ∀ {f g : (unit : Free P) ⟶ unit} (η : f ⟶ g), Q η →
      ∃ (a b : ℕ) (φ : f ≅ endoPow C a) (ψ : g ≅ endoPow C b),
        IsPastingIso p φ ∧ IsPastingIso p ψ ∧ statePow x a ≫ φ.inv ≫ η ≫ ψ.hom = statePow x b)
    {f g : (unit : Free P) ⟶ unit} {η : f ⟶ g} (hη : IsClosedPasting p Q η) {a b : ℕ}
    {φ : f ≅ endoPow C a} {ψ : g ≅ endoPow C b} (hφ : IsPastingIso p φ)
    (hψ : IsPastingIso p ψ) : statePow x a ≫ φ.inv ≫ η ≫ ψ.hom = statePow x b := by
  refine hη.induction_powers (W := fun {a b} θ => statePow x a ≫ θ = statePow x b) ?_ ?_ ?_
    hpow hcoh hQ hφ hψ
  · intro a b c η θ hη hθ
    rw [reassoc_of% hη, hθ]
  · intro j a b η hη
    rw [← statePow_add x j a, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_whiskerLeft_assoc, hη, statePow_add]
  · intro a b η hη j
    rw [← statePow_add x a j, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_whiskerRight_assoc, hη, statePow_add]

end Canon.SymmetricMonoidalPresentation.Free
