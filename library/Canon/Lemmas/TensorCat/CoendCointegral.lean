/-
A natural endomorphism through the unit gives a two-sided cointegral of the coend.
-/
import Canon.Lemmas.TensorCat.DualCoend
import Canon.TensorCat.CoendAntipode
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Cointegrals of the coend from endomorphisms through the unit

Let `F` with `i_X : X ⊗ X∨ ⟶ F` be the coend and `η` an endomorphism of the identity functor
each component of which is a sum of morphisms through the unit object.  The morphism
`ν : F ⟶ 𝟙` with `ν ∘ i_X = ev_X ∘ (η_X ⊗ X∨)` is then a cointegral on both sides:
`(ν ⊗ F) ∘ Δ = u ∘ ν = (F ⊗ ν) ∘ Δ`, for the coproduct `Δ` given by `i_X ⊗ i_X` after the
coevaluation and the unit `u = i_𝟙`.

* `TensorCat.coendComulLeg_evaluate_left`, `TensorCat.coendComulLeg_evaluate_right`: the two
  contractions of the coproduct by an evaluation after an endomorphism.
* `TensorCat.exists_cointegral_of_natEndo`: the cointegral.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The evaluation of the unit object, followed by `i_𝟙` after its coevaluation, is `i_𝟙`. -/
theorem ev_unit_comp {Z : C} :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    ∀ g : 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) ⟶ Z,
    ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
        (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫ g = g := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  intro g
  have key : ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
      (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) = 𝟙 _ := by
    let A : C := (ᘁ(𝟙_ C) : C)
    let e : A ⟶ 𝟙_ C := (λ_ A).inv ≫ ε_ A (𝟙_ C)
    let c : 𝟙_ C ⟶ A := η_ A (𝟙_ C) ≫ (ρ_ A).hom
    have hz : η_ A (𝟙_ C) ▷ A ≫ (α_ A (𝟙_ C) A).hom ≫ A ◁ ε_ A (𝟙_ C) =
        (λ_ A).hom ≫ (ρ_ A).inv := ExactPairing.evaluation_coevaluation A (𝟙_ C)
    have h1 : η_ A (𝟙_ C) ▷ A ≫ (α_ A (𝟙_ C) A).hom ≫ A ◁ ε_ A (𝟙_ C) = c ▷ A ≫ A ◁ e := by
      simp only [c, e, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
        ← triangle A A, whiskerLeft_hom_inv_assoc]
    have h2 : (λ_ A).hom = (λ_ A).hom ≫ e ≫ c := by
      calc (λ_ A).hom = (η_ A (𝟙_ C) ▷ A ≫ (α_ A (𝟙_ C) A).hom ≫ A ◁ ε_ A (𝟙_ C)) ≫
            (ρ_ A).hom := by rw [hz, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (𝟙_ C) ◁ e ≫ c ▷ (𝟙_ C) ≫ (ρ_ A).hom := by
            rw [h1, ← whisker_exchange, Category.assoc]
        _ = (λ_ A).hom ≫ e ≫ c := by
            rw [rightUnitor_naturality, id_whiskerLeft, ← unitors_equal]
            simp
    have h3 : e ≫ c = 𝟙 A := by rw [← cancel_epi (λ_ A).hom, Category.comp_id, ← h2]
    calc _ = (λ_ A).hom ≫ (e ≫ c) ≫ (λ_ A).inv := by simp [e, c]; rfl
      _ = _ := by rw [h3, Category.id_comp, Iso.hom_inv_id]
  rw [← Category.assoc, key, Category.id_comp]

/-- The contraction of the coproduct on its first pair by `ev ∘ (m ⊗ X∨)` is `m ⊗ X∨`. -/
theorem coendComulLeg_evaluate_left {X : C} (m : X ⟶ X) :
    coendComulLeg X ≫ (m ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ (X ⊗ (ᘁX : C)) ≫ (λ_ _).hom =
      m ▷ (ᘁX : C) := by
  calc coendComulLeg X ≫ (m ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ▷ (X ⊗ (ᘁX : C)) ≫ (λ_ _).hom
      = ((ρ_ X).inv ≫ (X ◁ η_ (ᘁX : C) X ≫ m ▷ ((ᘁX : C) ⊗ X)) ⊗≫
          ε_ (ᘁX : C) X ▷ X ≫ (λ_ X).hom) ▷ (ᘁX : C) := by
        simp only [coendComulLeg]; monoidal
    _ = (m ≫ (ρ_ X).inv ≫ (X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX : C) X ▷ X) ≫
          (λ_ X).hom) ▷ (ᘁX : C) := by
        rw [whisker_exchange]; monoidal
    _ = m ▷ (ᘁX : C) := by
        rw [ExactPairing.coevaluation_evaluation]; simp

/-- The contraction of the coproduct on its second pair by `ev ∘ (m ⊗ X∨)` is the transpose
`X ⊗ m∨`. -/
theorem coendComulLeg_evaluate_right {X : C} (m : X ⟶ X) :
    coendComulLeg X ≫ (X ⊗ (ᘁX : C)) ◁ (m ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ≫ (ρ_ _).hom =
      X ◁ (ᘁm) := by
  simp only [coendComulLeg, leftAdjointMate]
  monoidal

/-- An endomorphism of the identity through the unit gives a morphism `ν : F ⟶ 𝟙` from the coend
with `ν ∘ i_X = ev_X ∘ (η_X ⊗ X∨)`, and this is a cointegral on both sides. -/
theorem exists_cointegral_of_natEndo [Preadditive C] [MonoidalPreadditive C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (η : 𝟭 C ⟶ 𝟭 C)
    (hη : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      η.app X = ∑ s, a s ≫ b s) :
    ∃ ν : F ⟶ 𝟙_ C, (∀ X : C, i X ≫ ν = η.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) ∧
      Δ ≫ ν ▷ F ≫ (λ_ F).hom = ν ≫ coendUnit (𝟭 C) i ∧
      Δ ≫ F ◁ ν ≫ (ρ_ F).hom = ν ≫ coendUnit (𝟭 C) i := by
  have hdin : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun A B f => hF.1 f
  obtain ⟨e, he⟩ : ∃ e : ∀ X : C, X ⟶ X, e = fun X => η.app X := ⟨_, rfl⟩
  have henat : ∀ ⦃A B : C⦄ (f : A ⟶ B), f ≫ e B = e A ≫ f := fun A B f => by
    subst he; exact η.naturality f
  have hgdin : IsDinaturalDual (𝟭 C)
      (fun X : C => e X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) := by
    intro A B f
    change f ▷ (ᘁB : C) ≫ e B ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B =
      A ◁ (ᘁf) ≫ e A ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A
    rw [← comp_whiskerRight_assoc, henat f, comp_whiskerRight_assoc,
      ← leftAdjointMate_comp_evaluation, whisker_exchange_assoc]
  obtain ⟨ν, hν, -⟩ := hF.2 _ hgdin
  have hν' : ∀ X : C, i X ≫ ν = e X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X := hν
  -- the leg of a morphism through the unit is the unit of the coend after an evaluation
  have hleg : ∀ X : C, e X ▷ (ᘁX : C) ≫ i X = i X ≫ ν ≫ coendUnit (𝟭 C) i := by
    intro X
    let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    obtain ⟨n, a, b, hab⟩ := hη X
    have hab' : e X = ∑ s, a s ≫ b s := by subst he; exact hab
    have hu : ∀ {Y : C} (g : Y ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C)),
        g ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ coendUnit (𝟭 C) i = g ≫ i (𝟙_ C) := by
      intro Y g
      refine congrArg (g ≫ ·) ?_
      calc ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ coendUnit (𝟭 C) i
          = ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
              (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫ i (𝟙_ C) := by
            simp [coendUnit]
        _ = _ := ev_unit_comp _
    rw [← Category.assoc (i X), hν', hab']
    simp only [sum_whiskerRight, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [comp_whiskerRight, Category.assoc]
    rw [hdin (b s), ← leftAdjointMate_comp_evaluation_assoc, hu]
  refine ⟨ν, fun X => by subst he; exact hν' X, ?_, ?_⟩
  · refine hF.hom_ext fun X => ?_
    change i X ≫ _ = i X ≫ _
    rw [reassoc_of% hΔ X, ← hleg, tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, hν',
      whisker_exchange_assoc, id_whiskerLeft]
    conv_rhs => rw [← coendComulLeg_evaluate_left (e X)]
    simp
  · refine hF.hom_ext fun X => ?_
    change i X ≫ _ = i X ≫ _
    rw [reassoc_of% hΔ X, ← hleg, hdin (e X), MonoidalCategory.tensorHom_def, Category.assoc,
      ← whiskerLeft_comp_assoc, hν', ← whisker_exchange_assoc, whiskerRight_id]
    conv_rhs => rw [← coendComulLeg_evaluate_right (e X)]
    simp

end TensorCat
