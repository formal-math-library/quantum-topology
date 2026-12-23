/-
Two-sided integrals and cointegrals of the end of a unimodular finite ribbon category.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Unimodular
import Canon.Lemmas.TensorCat.BraidedHopfIntegral
import Canon.Lemmas.TensorCat.LyubashenkoEndAction
import Canon.Lemmas.TensorCat.UnimodularCointegral

/-!
# Integrals and cointegrals of the Lyubashenko end

An endomorphism of the identity functor through the unit is a two-sided cointegral of the end,
as both the action before it and the action after it factor through the action on the unit.  So
in a unimodular finite ribbon category the end has a nonzero one, hence a right integral, and
the coproduct commutes with a half-braiding, so every right integral is two-sided.

## Main results

* `LyubashenkoEnd.isTwoSidedIntegral_of_right`: right integrals are two-sided.
* `LyubashenkoEnd.exists_integral_cointegral`: a normalised pair, each spanning a line.
-/

universe w v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- An integral on the second factor is one on the first. -/
theorem isTwoSidedIntegral_of_right {l : E.obj ⟶ 𝟙_ C}
    (hl : E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one) : E.IsTwoSidedIntegral l := by
  refine ⟨hl, (E.hom_ext_action fun X => ?_).trans hl⟩
  have h := congrArg (· ≫ (β_ X E.obj).hom ≫ l ▷ X ≫ (λ_ X).hom) (E.comul_action_swap X)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  calc (E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom) ▷ X ≫ E.action X
      = E.comul ▷ X ≫ (α_ _ _ _).hom ≫ (l ▷ (E.obj ⊗ X) ≫ 𝟙_ C ◁ E.action X) ≫
          (λ_ X).hom := by
        monoidal
    _ = E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ E.obj X).hom ≫ (α_ _ _ _).inv ≫
          E.action X ▷ E.obj ≫ (β_ X E.obj).hom ≫ l ▷ X ≫ (λ_ X).hom := by
        rw [← whisker_exchange, ← h]; simp
    _ = E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ ((β_ E.obj X).hom ≫ X ◁ l) ≫ (α_ _ _ _).inv ≫
          E.action X ▷ 𝟙_ C ≫ (ρ_ X).hom := by
        rw [← braiding_naturality_right_assoc, ← whisker_exchange_assoc, braiding_tensorUnit_right]
        simp
    _ = _ := by
        rw [← braiding_naturality_left, braiding_tensorUnit_left]; monoidal

variable [Preadditive C] [MonoidalPreadditive C]

/-- An element that acts on every object through sums of morphisms through the unit is a
two-sided cointegral. -/
theorem isTwoSidedCointegral_of_action {L : 𝟙_ C ⟶ E.obj}
    (hL : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      L ▷ X ≫ E.action X = (λ_ X).hom ≫ ∑ s, a s ≫ b s) :
    E.IsTwoSidedCointegral L := by
  have key : ∀ X, E.action X ≫ (λ_ X).inv ≫ L ▷ X ≫ E.action X =
        E.counit ▷ X ≫ L ▷ X ≫ E.action X ∧
      E.obj ◁ ((λ_ X).inv ≫ L ▷ X ≫ E.action X) ≫ E.action X =
        E.counit ▷ X ≫ L ▷ X ≫ E.action X := by
    intro X
    obtain ⟨n, a, b, hab⟩ := hL X
    have h1 : ∀ s, E.action X ≫ a s = E.counit ▷ X ≫ (λ_ X).hom ≫ a s := fun s => by
      rw [← E.action_naturality, E.counit_action, ← leftUnitor_naturality,
        ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality]
    have h2 : ∀ s, E.obj ◁ (a s ≫ b s) ≫ E.action X =
        E.counit ▷ X ≫ (λ_ X).hom ≫ a s ≫ b s := fun s => by
      rw [whiskerLeft_comp_assoc, E.action_naturality, ← reassoc_of% (h1 s),
        ← E.action_naturality_assoc]
    rw [hab, Iso.inv_hom_id_assoc]
    simp only [Preadditive.comp_sum, whiskerLeft_sum, Preadditive.sum_comp]
    exact ⟨Finset.sum_congr rfl fun s _ => (reassoc_of% (h1 s)) (b s),
      Finset.sum_congr rfl fun s _ => h2 s⟩
  refine ⟨E.hom_ext_action fun X => ?_, E.hom_ext_action fun X => ?_⟩
  · simp only [comp_whiskerRight, Category.assoc, E.mul_action]
    rw [← (key X).1, associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp
  · simp only [comp_whiskerRight, Category.assoc, E.mul_action]
    rw [← (key X).2, whisker_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    monoidal

/-- An endomorphism of the identity functor through the unit gives a two-sided cointegral. -/
theorem exists_cointegral_of_natEndo (η : 𝟭 C ⟶ 𝟭 C)
    (hη : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      η.app X = ∑ s, a s ≫ b s) :
    ∃ L : 𝟙_ C ⟶ E.obj, E.IsTwoSidedCointegral L ∧ (L = 0 → η = 0) := by
  obtain ⟨L, hL⟩ := E.exists_action_eq (M := 𝟙_ C) (fun X => (λ_ X).hom ≫ η.app X) fun {X Y} f => by
    rw [leftUnitor_naturality_assoc, Category.assoc]
    exact congrArg ((λ_ X).hom ≫ ·) (η.naturality f)
  refine ⟨L, E.isTwoSidedCointegral_of_action fun X => ?_, fun h0 => ?_⟩
  · obtain ⟨n, a, b, hab⟩ := hη X
    exact ⟨n, a, b, (hL X).trans (congrArg ((λ_ X).hom ≫ ·) hab)⟩
  · ext X
    have h := hL X
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h
    rw [← cancel_epi (λ_ X).hom, ← h]
    simp

end CategoryTheory.RibbonCategory.LyubashenkoEnd

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory Limits

/-- In a unimodular finite ribbon category the end has a two-sided integral and a two-sided
cointegral with `l(L) = 1`, and each spans the line of all of them. -/
theorem exists_integral_cointegral (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C]
    [RightRigidCategory C] [RibbonCategory C] (hC : IsUnimodularCategory k C)
    (E : LyubashenkoEnd C) :
    ∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
      E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
        (∀ l', E.IsTwoSidedIntegral l' → ∃ c : k, l' = c • l) ∧
        (∀ L', E.IsTwoSidedCointegral L' → ∃ c : k, L' = c • L) := by
  obtain ⟨η, hη0, hη⟩ :=
      TensorCat.exists_natEndo_of_isDistinguishedInvertible_unit k hC.distinguished
  obtain ⟨L, hL, hL0⟩ := E.exists_cointegral_of_natEndo η hη
  obtain ⟨S, hS⟩ := E.exists_antipode
  obtain ⟨l, hl, hLl, hu, hu'⟩ := TensorCat.exists_rightIntegral k E.mul_assoc' E.one_mul'
    E.mul_one' E.comul_assoc E.counit_comul E.comul_counit hS E.mul_comul E.one_comul
    E.one_counit hL.2 fun h => hη0 (hL0 h)
  exact ⟨l, L, E.isTwoSidedIntegral_of_right hl, hL, hLl, fun l' h => hu l' h.1,
    fun L' h => hu' L' h.2⟩

end CategoryTheory.RibbonCategory.LyubashenkoEnd
