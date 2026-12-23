import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.Deformations.Leibniz

/-!
# Maps with coefficients between the images of a functor

Let `W` be a monoidal functor from a category whose objects have duals.  Every map
`W V ⟶ W M ⊗ L` comes from a map `V ⟶ M ⊗ E` and a map `W E ⟶ L`.  So natural additive maps from the
spaces `W Y ⟶ L` to the spaces `Y ⟶ S` carry maps with coefficients in `L` to maps with coefficients
in `S`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.withCoefficients`: the map with coefficients in `L` of a map with
  coefficients in `E` and a map `W E ⟶ L`.
* `SatakeTheory.MainEquivalence.exists_eq_withCoefficients`: all maps are of this kind.
* `SatakeTheory.MainEquivalence.exists_transfer`: the transfer to maps with coefficients in `S`.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  (W : A ⥤ C)

section

variable [W.Monoidal]

/-- Monoidal functors are compatible with moving an object with a dual to the other side. -/
theorem map_tensorLeftHomEquiv {V M M' E : A} [ExactPairing M M'] (f : M' ⊗ V ⟶ E) :
    letI := Functor.Monoidal.mapExactPairing W M M'
    W.map (tensorLeftHomEquiv V M M' E f) ≫ δ W M E =
      tensorLeftHomEquiv (W.obj V) (W.obj M) (W.obj M') (W.obj E) (μ W M' V ≫ W.map f) := by
  let := Functor.Monoidal.mapExactPairing W M M'
  have h : η_ (W.obj M) (W.obj M') = ε W ≫ W.map (η_ M M') ≫ δ W M M' := rfl
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, h, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_leftUnitor_inv, assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, comp_id]

/-- A map with coefficients in `E` and a map `W E ⟶ L` give a map with coefficients in `L`. -/
def withCoefficients {V M E : A} {L : C} (h : V ⟶ M ⊗ E) (a : W.obj E ⟶ L) :
    W.obj V ⟶ W.obj M ⊗ L :=
  W.map h ≫ δ W M E ≫ W.obj M ◁ a

/-- Precomposition. -/
theorem map_comp_withCoefficients {V V' M E : A} {L : C} (f : V' ⟶ V) (h : V ⟶ M ⊗ E)
    (a : W.obj E ⟶ L) : W.map f ≫ withCoefficients W h a = withCoefficients W (f ≫ h) a := by
  simp only [withCoefficients, Functor.map_comp, assoc]

/-- Composition with a map without coefficients. -/
theorem withCoefficients_comp_whiskerRight {V M M' E : A} {L : C} (h : V ⟶ M ⊗ E)
    (a : W.obj E ⟶ L) (f : M ⟶ M') :
    withCoefficients W h a ≫ W.map f ▷ L = withCoefficients W (h ≫ f ▷ E) a := by
  simp only [withCoefficients, Functor.map_comp, assoc]
  rw [whisker_exchange, δ_natural_left_assoc]

/-- The maps with coefficients in terms of duals. -/
theorem withCoefficients_tensorLeftHomEquiv {V M M' E : A} {L : C} [ExactPairing M M']
    (f : M' ⊗ V ⟶ E) (a : W.obj E ⟶ L) :
    letI := Functor.Monoidal.mapExactPairing W M M'
    withCoefficients W (tensorLeftHomEquiv V M M' E f) a =
      tensorLeftHomEquiv (W.obj V) (W.obj M) (W.obj M') L (μ W M' V ≫ W.map f ≫ a) := by
  let := Functor.Monoidal.mapExactPairing W M M'
  rw [withCoefficients, ← assoc, map_tensorLeftHomEquiv, ← tensorLeftHomEquiv_naturality, assoc]

/-- All maps with coefficients come from maps of the source with coefficients. -/
theorem exists_eq_withCoefficients {V M M' : A} {L : C} [ExactPairing M M']
    (x : W.obj V ⟶ W.obj M ⊗ L) :
    ∃ a : W.obj (M' ⊗ V) ⟶ L, x = withCoefficients W (tensorLeftHomEquiv V M M' _ (𝟙 _)) a := by
  let := Functor.Monoidal.mapExactPairing W M M'
  refine ⟨δ W M' V ≫ (tensorLeftHomEquiv (W.obj V) (W.obj M) (W.obj M') L).symm x, ?_⟩
  rw [withCoefficients_tensorLeftHomEquiv, W.map_id, id_comp, Functor.Monoidal.μ_δ_assoc,
    Equiv.apply_symm_apply]

variable [Preadditive A] [Preadditive C] [MonoidalPreadditive A] [MonoidalPreadditive C]

/-- Moving an object with a dual to the other side is additive. -/
theorem tensorLeftHomEquiv_add {X Y Y' Z : A} [ExactPairing Y Y'] (f g : Y' ⊗ X ⟶ Z) :
    tensorLeftHomEquiv X Y Y' Z (f + g) =
      tensorLeftHomEquiv X Y Y' Z f + tensorLeftHomEquiv X Y Y' Z g := by
  simp [tensorLeftHomEquiv]

/-- **Transfer of coefficients.**  Natural additive maps from the spaces `W Y ⟶ L` to the spaces
`Y ⟶ S` carry maps with coefficients in `L` to maps with coefficients in `S`. -/
theorem exists_transfer {S : A} {L : C} (Λ : ∀ Y : A, (W.obj Y ⟶ L) →+ (Y ⟶ S))
    (hΛ : ∀ {Y Z : A} (f : Y ⟶ Z) (ψ : W.obj Z ⟶ L), Λ Y (W.map f ≫ ψ) = f ≫ Λ Z ψ)
    (V : A) {M M' : A} [ExactPairing M M'] :
    ∃ Ψ : (W.obj V ⟶ W.obj M ⊗ L) →+ (V ⟶ M ⊗ S), ∀ {E : A} (h : V ⟶ M ⊗ E) (a : W.obj E ⟶ L),
      Ψ (withCoefficients W h a) = h ≫ M ◁ Λ E a := by
  let := Functor.Monoidal.mapExactPairing W M M'
  let e : (W.obj M' ⊗ W.obj V ⟶ L) ≃+ (W.obj V ⟶ W.obj M ⊗ L) :=
    { tensorLeftHomEquiv (W.obj V) (W.obj M) (W.obj M') L with
      map_add' := tensorLeftHomEquiv_add }
  let d : (M' ⊗ V ⟶ S) ≃+ (V ⟶ M ⊗ S) :=
    { tensorLeftHomEquiv V M M' S with map_add' := tensorLeftHomEquiv_add }
  refine ⟨d.toAddMonoidHom.comp ((Λ (M' ⊗ V)).comp ((Preadditive.leftComp L (δ W M' V)).comp
    e.symm.toAddMonoidHom)), fun {E} h a => ?_⟩
  obtain ⟨f, rfl⟩ := (tensorLeftHomEquiv V M M' E).surjective h
  have h₁ : e.symm (withCoefficients W (tensorLeftHomEquiv V M M' E f) a) =
      μ W M' V ≫ W.map f ≫ a := e.symm_apply_eq.2 (withCoefficients_tensorLeftHomEquiv W f a)
  change tensorLeftHomEquiv V M M' S (Λ _ (δ W M' V ≫ e.symm _)) = _
  rw [h₁, Functor.Monoidal.δ_μ_assoc, hΛ, tensorLeftHomEquiv_naturality]

end

variable [BraidedCategory A] [BraidedCategory C] [W.Braided]

/-- Maps with coefficients on the first factor of a tensor product. -/
theorem withCoefficients_leibnizLeft {V V₁ M M₁ E : A} {L : C} (h : V ⟶ V₁ ⊗ E) (g : M ⟶ M₁)
    (a : W.obj E ⟶ L) : withCoefficients W (leibnizLeft h g) a =
      δ W V M ≫ leibnizLeft (withCoefficients W h a) (W.map g) ≫ μ W V₁ M₁ ▷ L := by
  rw [withCoefficients, ← assoc, map_leibnizLeft, assoc, assoc, ← whisker_exchange,
    ← assoc _ _ (μ W V₁ M₁ ▷ L), leibnizLeft_comp_whiskerLeft, withCoefficients, assoc]

/-- Maps with coefficients on the second factor of a tensor product. -/
theorem withCoefficients_leibnizRight {V V₁ M M₁ E : A} {L : C} (f : V ⟶ V₁) (h : M ⟶ M₁ ⊗ E)
    (a : W.obj E ⟶ L) : withCoefficients W (leibnizRight f h) a =
      δ W V M ≫ leibnizRight (W.map f) (withCoefficients W h a) ≫ μ W V₁ M₁ ▷ L := by
  rw [withCoefficients, ← assoc, map_leibnizRight, assoc, assoc, ← whisker_exchange,
    ← assoc _ _ (μ W V₁ M₁ ▷ L), leibnizRight_comp_whiskerLeft, withCoefficients, assoc]

end SatakeTheory.MainEquivalence
