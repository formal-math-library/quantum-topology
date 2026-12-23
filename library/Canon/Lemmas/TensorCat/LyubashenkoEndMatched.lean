/-
A form matched by the copairing with a cointegral is an integral.
-/
import Canon.Lemmas.TensorCat.LyubashenkoEndFactorizing

/-!
# Forms matched with cointegrals

Let the copairing `w` of the end of a ribbon category send a form `l` to an element `L` that
absorbs on one side and has `l(L) = 1`.  Elements and the natural endomorphisms by which they act
commute, so `L` absorbs on both sides, and the images of its action have trivial coaction.
So `l` and `ε` differ from an integral only by a morphism that `w` does not see; and `w` sees
everything, as `Δ L` factors through it on the side that determines a morphism.

## Main results

* `LyubashenkoEnd.isTwoSidedCointegral_of_left`: absorbing on one side is enough.
* `LyubashenkoEnd.comul_integral_of_matched`: the form is an integral.
-/

universe v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- An element that absorbs on one side absorbs on both, as its action is natural. -/
theorem isTwoSidedCointegral_of_left {L : 𝟙_ C ⟶ E.obj}
    (hmul : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L) :
    E.IsTwoSidedCointegral L := by
  refine ⟨hmul, E.hom_ext_action fun X => ?_⟩
  calc ((ρ_ E.obj).inv ≫ E.obj ◁ L ≫ E.mul) ▷ X ≫ E.action X
      = 𝟙 _ ⊗≫ E.obj ◁ L ▷ X ⊗≫ ((α_ _ _ _).inv ≫ (E.mul ▷ X ≫ E.action X)) := by monoidal
    _ = E.obj ◁ E.elementAction L X ≫ E.action X := by
        rw [E.mul_action]; simp only [elementAction]; monoidal
    _ = E.action X ≫ E.elementAction L X := E.action_naturality _
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ E.action X ≫ L ▷ X) ≫ E.action X := by
        simp only [elementAction]; monoidal
    _ = 𝟙 _ ⊗≫ L ▷ (E.obj ⊗ X) ⊗≫ ((α_ _ _ _).hom ≫ E.obj ◁ E.action X ≫ E.action X) := by
        rw [whisker_exchange]; monoidal
    _ = ((λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul) ▷ X ≫ E.action X := by
        rw [← E.mul_action]; monoidal
    _ = _ := by rw [hmul]

variable {E} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}
  (hmul : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L)
  (hf : E.copairing ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = L)

include hmul in
/-- The images of the action of an absorbing element have trivial coaction. -/
theorem elementAction_comp_coaction (X : C) :
    E.elementAction L X ≫ E.coaction X = E.elementAction L X ≫ (λ_ X).inv ≫ E.one ▷ X := by
  have hL := E.isTwoSidedCointegral_of_left hmul
  obtain ⟨ξ, hξ⟩ : ∃ ξ : X ⟶ X, ξ = E.elementAction L X := ⟨_, rfl⟩
  have h1 : E.obj ◁ ξ ≫ E.action X = E.counit ▷ X ≫ (λ_ X).hom ≫ ξ := by
    rw [E.action_naturality, hξ, action_comp_elementAction hL]
  have hw : E.copairing ≫ E.obj ◁ E.counit ≫ (ρ_ E.obj).hom = E.one := by
    have h := E.coaction_unit
    simp only [coaction, E.counit_action] at h
    calc _ = ((λ_ (𝟙_ C)).inv ≫ E.copairing ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
          E.obj ◁ ((ρ_ E.obj).hom ≫ E.counit)) ≫ (ρ_ E.obj).hom := by monoidal
      _ = _ := by rw [h]; monoidal
  rw [← hξ]
  calc ξ ≫ E.coaction X
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ ξ ≫ E.copairing ▷ X) ⊗≫ E.obj ◁ E.action X := by
        simp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ E.copairing ▷ X ⊗≫ E.obj ◁ (E.obj ◁ ξ ≫ E.action X) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((E.copairing ≫ E.obj ◁ E.counit ≫ (ρ_ E.obj).hom) ▷ X ≫ E.obj ◁ ξ) := by
        rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ (E.one ▷ X ≫ E.obj ◁ ξ) := by rw [hw]
    _ = _ := by rw [← whisker_exchange]; monoidal

include hf in
/-- The element matched with a form acts by the coaction followed by the form. -/
theorem elementAction_eq_of_matched (X : C) :
    E.elementAction L X = E.coaction X ≫ l ▷ X ≫ (λ_ X).hom := by
  rw [elementAction, ← hf, E.copairing_form_action, Iso.inv_hom_id_assoc]

variable (E) in
/-- The coaction is natural. -/
theorem coaction_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ E.coaction Y = E.coaction X ≫ E.obj ◁ f := by
  simp only [coaction, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [← E.action_naturality]
  rw [MonoidalCategory.whiskerLeft_comp, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

include hmul hf in
/-- On the coaction the form behaves as an integral. -/
theorem coaction_comp_comul_integral (X : C) :
    E.coaction X ≫ (E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom) ▷ X =
      E.coaction X ≫ (l ≫ E.one) ▷ X := by
  calc _ = (E.coaction X ≫ E.comul ▷ X) ≫ (E.obj ◁ l ≫ (ρ_ E.obj).hom) ▷ X := by
        simp
    _ = E.coaction X ≫ E.obj ◁ (E.coaction X ≫ l ▷ X ≫ (λ_ X).hom) := by
        rw [← E.coaction_assoc]; monoidal
    _ = E.elementAction L X ≫ E.coaction X := by
        rw [← elementAction_eq_of_matched hf, E.coaction_naturality]
    _ = _ := by
        rw [elementAction_comp_coaction hmul, elementAction_eq_of_matched hf]
        simp

variable (E) in
/-- The coaction is the coaction of the copairing read on the other side, crossed. -/
theorem elementCoaction_copairing (X : C) :
    E.elementCoaction E.copairing X ≫ (β_ X E.obj).hom = E.coaction X := by
  refine hom_ext_crossed E.action (fun hh => E.hom_ext_action hh) fun Y => ?_
  rw [E.coaction_cross]
  calc _ = 𝟙 _ ⊗≫ E.elementCoaction E.copairing X ▷ Y ⊗≫
        ((β_ X E.obj).hom ▷ Y ⊗≫ E.obj ◁ (β_ X Y).hom) ⊗≫ E.action Y ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ E.elementCoaction E.copairing X ▷ Y ⊗≫ X ◁ E.action Y ⊗≫ (β_ X Y).hom := by
        have hb : X ◁ E.action Y ≫ (β_ X Y).hom =
            (α_ _ _ _).inv ≫ ((β_ X E.obj).hom ▷ Y ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Y).hom ≫
              (α_ _ _ _).inv) ≫ E.action Y ▷ X := by
          rw [braiding_naturality_right, braiding_tensor_right_hom]; simp
        calc _ = 𝟙 _ ⊗≫ E.elementCoaction E.copairing X ▷ Y ⊗≫
              ((α_ _ _ _).inv ≫ ((β_ X E.obj).hom ▷ Y ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Y).hom ≫
                (α_ _ _ _).inv) ≫ E.action Y ▷ X) := by monoidal
          _ = _ := by rw [← hb]; monoidal
    _ = 𝟙 _ ⊗≫ (E.copairing ▷ (X ⊗ Y) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ E.action Y)) ⊗≫
          (β_ X Y).hom := by
        simp only [elementCoaction, tensorμ, MonoidalCategory.tensorHom_def, comp_whiskerRight]
        monoidal
    _ = _ := by rw [E.copairing_action]; simp [monoidalComp]

/-- Morphisms agreeing on the first factor of the copairing under the coaction agree on its
second factor. -/
theorem copairing_whiskerLeft_eq {Z : C} {g g' : E.obj ⟶ Z}
    (h : ∀ X, E.coaction X ≫ g ▷ X = E.coaction X ≫ g' ▷ X) :
    E.copairing ≫ E.obj ◁ g = E.copairing ≫ E.obj ◁ g' := by
  refine E.elementCoaction_injective fun X => ?_
  rw [← E.elementCoaction_comp, ← E.elementCoaction_comp, ← cancel_mono (β_ X Z).hom,
    Category.assoc, Category.assoc, braiding_naturality_right, braiding_naturality_right,
    ← Category.assoc, ← Category.assoc, E.elementCoaction_copairing]
  exact h X

include hf in
/-- `Δ L` is the copairing with its first factor changed, so a morphism on the second factor of
`Δ L` sees no more than the copairing. -/
theorem cointegral_comul_whiskerLeft_eq {Z : C} {g g' : E.obj ⟶ Z}
    (h : E.copairing ≫ E.obj ◁ g = E.copairing ≫ E.obj ◁ g') :
    (L ≫ E.comul) ≫ E.obj ◁ g = (L ≫ E.comul) ≫ E.obj ◁ g' := by
  have hν : ∀ X, E.elementCoaction (L ≫ E.comul) X =
      (ρ_ X).inv ≫ X ◁ E.copairing ≫ (α_ _ _ _).inv ≫
        (E.coaction X ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X E.obj).hom ≫ (α_ _ _ _).inv ≫
          (E.mul ≫ l) ▷ X ≫ (λ_ X).hom) ▷ E.obj := fun X => by
    refine hom_ext_whiskerLeft E.action (fun hh => E.hom_ext_action hh) fun Y => ?_
    rw [E.elementCoaction_comul_action, elementAction_eq_of_matched hf, E.coaction_tensor]
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ E.copairing ▷ Y ⊗≫
          ((E.coaction X ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X E.obj).hom ≫ (α_ _ _ _).inv ≫
            (E.mul ≫ l) ▷ X ≫ (λ_ X).hom) ▷ (E.obj ⊗ Y) ≫ X ◁ E.action Y) := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (E.coaction Y) ⊗≫
          (E.coaction X ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X E.obj).hom ≫ (α_ _ _ _).inv ≫
            (E.mul ≫ l) ▷ X ≫ (λ_ X).hom) ▷ Y ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [coaction]; monoidal
      _ = _ := by monoidal
  refine E.elementCoaction_injective fun X => ?_
  rw [← E.elementCoaction_comp, ← E.elementCoaction_comp, hν]
  have key : ∀ g : E.obj ⟶ Z, ∀ Φ : X ⊗ E.obj ⟶ X,
      ((ρ_ X).inv ≫ X ◁ E.copairing ≫ (α_ _ _ _).inv ≫ Φ ▷ E.obj) ≫ X ◁ g =
        (ρ_ X).inv ≫ X ◁ (E.copairing ≫ E.obj ◁ g) ≫ (α_ _ _ _).inv ≫ Φ ▷ Z := fun g Φ => by
    simp only [Category.assoc, ← whisker_exchange]; monoidal
  rw [key, key, h]

include hmul hf in
/-- A form matched with an absorbing element on which it takes the value one is an integral. -/
theorem comul_integral_of_matched (hLl : L ≫ l = 𝟙 (𝟙_ C)) :
    E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one :=
  TensorCat.eq_of_comul_integral E.mul_assoc' E.one_mul' E.mul_one' E.comul_assoc E.counit_comul
    E.comul_counit E.antipode_left E.mul_comul (E.isTwoSidedCointegral_of_left hmul).2 hLl
    (cointegral_comul_whiskerLeft_eq hf
      (copairing_whiskerLeft_eq (coaction_comp_comul_integral hmul hf)))

end CategoryTheory.RibbonCategory.LyubashenkoEnd
