import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ContinuedDerivations

/-!
# Sums of operators on integrals of products

Let the maps with coefficients on the values at one point be sums of such maps, with changes of
coefficients.  Then the same holds for the operators that the Leibniz rule gives on products and on
their integrals.  Sums of operators continue sums of operators.

## Main results

* `SatakeTheory.MainEquivalence.ContinuesOperators.add`
* `SatakeTheory.MainEquivalence.IsOperatorOn.exists_add`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry DerivedGeometry.Prestack Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] {L L₁ L₂ M M' N N' : C} (a₁ : L₁ ⟶ L) (a₂ : L₂ ⟶ L)

/-- The Leibniz rule for sums, with changes of coefficients. -/
theorem leibniz_add (f : M ⟶ M') (x₁ : M ⟶ M' ⊗ L₁) (x₂ : M ⟶ M' ⊗ L₂) (g : N ⟶ N')
    (y₁ : N ⟶ N' ⊗ L₁) (y₂ : N ⟶ N' ⊗ L₂) :
    leibniz f (x₁ ≫ M' ◁ a₁ + x₂ ≫ M' ◁ a₂) g (y₁ ≫ N' ◁ a₁ + y₂ ≫ N' ◁ a₂) =
      leibniz f x₁ g y₁ ≫ (M' ⊗ N') ◁ a₁ + leibniz f x₂ g y₂ ≫ (M' ⊗ N') ◁ a₂ := by
  have hl (x x' : M ⟶ M' ⊗ L) : leibnizLeft (x + x') g = leibnizLeft x g + leibnizLeft x' g := by
    simp [leibnizLeft, MonoidalPreadditive.add_tensor]
  have hr (y y' : N ⟶ N' ⊗ L) : leibnizRight f (y + y') = leibnizRight f y + leibnizRight f y' := by
    simp [leibnizRight, MonoidalPreadditive.tensor_add]
  rw [leibniz, hl, hr, leibniz, leibniz, Preadditive.add_comp, Preadditive.add_comp,
    leibnizLeft_comp_whiskerLeft, leibnizLeft_comp_whiskerLeft, leibnizRight_comp_whiskerLeft,
    leibnizRight_comp_whiskerLeft]
  abel

variable {T T₁ T₂ : C} {𝒰 : Set C} {𝒩 : ∀ N : C, (N ⟶ N ⊗ T) → Prop}
  {𝒩₁ : ∀ N : C, (N ⟶ N ⊗ T₁) → Prop} {𝒩₂ : ∀ N : C, (N ⟶ N ⊗ T₂) → Prop}

/-- Sums of operators continue sums of operators. -/
theorem ContinuesOperators.add {b₁ : M ⟶ M ⊗ T₁} (h₁ : ContinuesOperators 𝒰 𝒩₁ b₁)
    {b₂ : M ⟶ M ⊗ T₂} (h₂ : ContinuesOperators 𝒰 𝒩₂ b₂) {a₁ : T₁ ⟶ T} {a₂ : T₂ ⟶ T}
    (h : ∀ {N : C} {g : N ⟶ N ⊗ T}, 𝒩 N g → ∃ g₁ g₂, 𝒩₁ N g₁ ∧ 𝒩₂ N g₂ ∧
      g = g₁ ≫ N ◁ a₁ + g₂ ≫ N ◁ a₂) :
    ContinuesOperators 𝒰 𝒩 (b₁ ≫ M ◁ a₁ + b₂ ≫ M ◁ a₂) := fun {N} g hg _ hU x => by
  obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := h hg
  rw [leibniz_add, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h₁ hg₁ hU,
    h₂ hg₂ hU, Limits.zero_comp, Limits.zero_comp, add_zero]

end

section

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  [Preadditive A] [Preadditive C] (W : A ⥤ C) [W.Monoidal] [W.Additive]

/-- A sum of maps with coefficients. -/
theorem withCoefficients_add [MonoidalPreadditive C] {V M E E₁ E₂ : A} {L L₁ L₂ : C}
    (h₁ : V ⟶ M ⊗ E₁) (h₂ : V ⟶ M ⊗ E₂) {r₁ : E₁ ⟶ E} {r₂ : E₂ ⟶ E} {a : W.obj E ⟶ L}
    {b₁ : W.obj E₁ ⟶ L₁} {b₂ : W.obj E₂ ⟶ L₂} {c₁ : L₁ ⟶ L} {c₂ : L₂ ⟶ L}
    (e₁ : W.map r₁ ≫ a = b₁ ≫ c₁) (e₂ : W.map r₂ ≫ a = b₂ ≫ c₂) :
    withCoefficients W (h₁ ≫ M ◁ r₁ + h₂ ≫ M ◁ r₂) a =
      withCoefficients W h₁ b₁ ≫ W.obj M ◁ c₁ + withCoefficients W h₂ b₂ ≫ W.obj M ◁ c₂ := by
  have key {E' L' : _} (h : V ⟶ M ⊗ E') {r : E' ⟶ E} {b : W.obj E' ⟶ L'} {c : L' ⟶ L}
      (e : W.map r ≫ a = b ≫ c) :
      withCoefficients W (h ≫ M ◁ r) a = withCoefficients W h b ≫ W.obj M ◁ c := by
    simp only [withCoefficients, Functor.map_comp, Category.assoc]
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, e]
  rw [← key h₁ e₁, ← key h₂ e₂, withCoefficients, W.map_add, Preadditive.add_comp]
  rfl

end

section

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

variable {k : Type u} [Field k] [CharZero k] {A : Type*} [Category* A]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {ι : Type u} {V : A ⥤ sheafColours W}
  {T T₁ T₂ : sheafColours (localSystems X W)}
  {θ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T}
  {θ₁ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T₁}
  {θ₂ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T₂}
  {a₁ : T₁ ⟶ T} {a₂ : T₂ ⟶ T}

/-- Operators on products are additive and natural in the coefficients. -/
theorem ColourProduct.operator_add (h : ∀ U, θ U =
      θ₁ U ≫ _ ◁ (colourPullback (forgetTuple X W PUnit)).map a₁ +
        θ₂ U ≫ _ ◁ (colourPullback (forgetTuple X W PUnit)).map a₂) (M : ColourProduct A X ι) :
    M.operator θ = M.operator θ₁ ≫ _ ◁ (colourPullback (forgetTuple X W ι)).map a₁ +
      M.operator θ₂ ≫ _ ◁ (colourPullback (forgetTuple X W ι)).map a₂ := by
  induction M with
  | crystal P => simp [operator]
  | value i U =>
    have key {Y Y' : Prestack k} {p : Y' ⟶ Y} {q : Y ⟶ localSystems X W} {r : Y' ⟶ _}
        (w : p ≫ q = r) {T' : sheafColours (localSystems X W)} (a : T' ⟶ T) :
        (colourPullback p).map ((colourPullback q).map a) ≫ eqToHom (colourPullback_obj_comp w T) =
          eqToHom (colourPullback_obj_comp w T') ≫ (colourPullback r).map a := by
      subst w
      rw [Functor.congr_hom (colourPullback_comp (rfl : p ≫ q = _)) a]
      simp
    rw [operator, h U]
    have w := tupleChange_forgetTuple X W fun _ : PUnit => i
    exact withCoefficients_add _ _ _ (key w a₁) (key w a₂)
  | tensor M N hM hN =>
    rw [operator, hM, hN, leibniz_add]
    rfl

/-- Operators on integrals of products are additive and natural in the coefficients. -/
theorem IsOperatorOn.exists_add (h : ∀ U, θ U =
      θ₁ U ≫ _ ◁ (colourPullback (forgetTuple X W PUnit)).map a₁ +
        θ₂ U ≫ _ ◁ (colourPullback (forgetTuple X W PUnit)).map a₂)
    {N : sheafColours (localSystems X W)} {g : N ⟶ N ⊗ T} (hg : IsOperatorOn θ g) :
    ∃ g₁ g₂, IsOperatorOn θ₁ g₁ ∧ IsOperatorOn θ₂ g₂ ∧ g = g₁ ≫ N ◁ a₁ + g₂ ≫ N ◁ a₂ := by
  obtain ⟨m, M, η, hη, h'⟩ := hg
  obtain ⟨g₁, h₁, -⟩ := M.existsUnique_operator θ₁ hη
  obtain ⟨g₂, h₂, -⟩ := M.existsUnique_operator θ₂ hη
  refine ⟨g₁, g₂, ⟨m, M, η, hη, h₁⟩, ⟨m, M, η, hη, h₂⟩,
    (M.existsUnique_operator θ hη).unique h' ?_⟩
  have key (T' : sheafColours (localSystems X W)) (a : T' ⟶ T) :
      (colourPullback (forgetTuple X W (Labels.{u} m))).map a ≫ 𝟙 _ =
        𝟙 _ ≫ (colourPullback (forgetTuple X W (Labels.{u} m))).map a := by simp
  rw [withCoefficients_add _ _ _ (key _ a₁) (key _ a₂), Preadditive.comp_add, reassoc_of% h₁,
    reassoc_of% h₂, M.operator_add h, Preadditive.add_comp, Category.assoc, Category.assoc,
    whisker_exchange, whisker_exchange]

end

end SatakeTheory.MainEquivalence
