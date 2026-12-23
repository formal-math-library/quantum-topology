/-
The action of the Lyubashenko end on every object and the Hopf algebra laws it gives.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.Lemmas.StringNet.LoopCompose
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The action of the end `∫_X X ⊗ X*`

The end `E` acts on every object `X` by `E ⊗ X ⟶ X ⊗ X* ⊗ X ⟶ X`, naturally in `X`, and is
universal for this: a morphism into `E` is a natural action of its source.  The product and the
coproduct are those of this action on composites and on tensor products, so the laws of a Hopf
algebra follow from naturality.

## Main results

* `LyubashenkoEnd.hom_ext_action`, `LyubashenkoEnd.exists_action_eq`: the universal property.
* `LyubashenkoEnd.mul_assoc'`, `LyubashenkoEnd.comul_assoc`, `LyubashenkoEnd.mul_comul`,
  `LyubashenkoEnd.exists_antipode`: the laws.
* `LyubashenkoEnd.exists_antipode_evaluation`: the antipode as a transposed action.
* `LyubashenkoEnd.comul_action_swap`: the coproduct commutes with a half-braiding.
-/

universe v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- The action of the end on an object. -/
def action (X : C) : E.obj ⊗ X ⟶ X :=
  E.π X ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom

/-- A projection is the action transposed. -/
theorem π_eq (X : C) :
    E.π X = (ρ_ E.obj).inv ≫ E.obj ◁ η_ X Xᘁ ≫ (α_ _ _ _).inv ≫ E.action X ▷ Xᘁ := by
  symm
  calc _ = 𝟙 _ ⊗≫ (E.obj ◁ η_ X Xᘁ ≫ E.π X ▷ (X ⊗ Xᘁ)) ⊗≫ X ◁ (ε_ X Xᘁ ▷ Xᘁ) ⊗≫ 𝟙 _ := by
        simp only [action]; monoidal
    _ = E.π X ⊗≫ X ◁ (Xᘁ ◁ η_ X Xᘁ ⊗≫ ε_ X Xᘁ ▷ Xᘁ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The action is natural. -/
@[reassoc]
theorem action_naturality {X Y : C} (f : X ⟶ Y) :
    E.obj ◁ f ≫ E.action Y = E.action X ≫ f := by
  symm
  calc E.action X ≫ f = (E.π X ≫ f ▷ Xᘁ) ▷ X ≫ (α_ _ _ _).hom ≫ Y ◁ ε_ X Xᘁ ≫ (ρ_ Y).hom := by
        simp only [action, Category.assoc, comp_whiskerRight]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← rightUnitor_naturality]
    _ = E.π Y ▷ X ≫ (α_ _ _ _).hom ≫ Y ◁ (fᘁ ▷ X ≫ ε_ X Xᘁ) ≫ (ρ_ Y).hom := by
        rw [E.dinatural f]; simp
    _ = _ := by
        rw [rightAdjointMate_comp_evaluation, whiskerLeft_comp_assoc, action,
          ← associator_naturality_right_assoc, ← whisker_exchange_assoc]

/-- Morphisms into the end are determined by their actions. -/
theorem hom_ext_action {M : C} {f g : M ⟶ E.obj}
    (h : ∀ X, f ▷ X ≫ E.action X = g ▷ X ≫ E.action X) : f = g := by
  obtain ⟨_, _, hu⟩ := E.universal M (fun X => f ≫ E.π X) fun {X Y} φ => by
    rw [Category.assoc, Category.assoc, E.dinatural φ]
  refine (hu f fun _ => rfl).trans (hu g fun X => ?_).symm
  have key : ∀ f : M ⟶ E.obj, f ≫ E.π X =
      (ρ_ M).inv ≫ M ◁ η_ X Xᘁ ≫ (α_ _ _ _).inv ≫ (f ▷ X ≫ E.action X) ▷ Xᘁ := fun f => by
    rw [E.π_eq X, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, comp_whiskerRight]
  rw [key f, key g, h X]

/-- A natural family of actions comes from a morphism into the end. -/
theorem exists_action_eq {M : C} (g : ∀ X : C, M ⊗ X ⟶ X)
    (hg : ∀ {X Y : C} (f : X ⟶ Y), M ◁ f ≫ g Y = g X ≫ f) :
    ∃ h : M ⟶ E.obj, ∀ X, h ▷ X ≫ E.action X = g X := by
  obtain ⟨h, hh, -⟩ := E.universal M
    (fun X => (ρ_ M).inv ≫ M ◁ η_ X Xᘁ ≫ (α_ _ _ _).inv ≫ g X ▷ Xᘁ) fun {X Y} f => by
      calc _ = (ρ_ M).inv ≫ M ◁ η_ X Xᘁ ≫ (α_ _ _ _).inv ≫ (M ◁ f ≫ g Y) ▷ Xᘁ := by
            rw [hg f]; simp
        _ = (ρ_ M).inv ≫ M ◁ (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ (α_ _ _ _).inv ≫ g Y ▷ Xᘁ := by
            monoidal
        _ = _ := by
            rw [← coevaluation_comp_rightAdjointMate f]
            simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
              whisker_exchange]
  refine ⟨h, fun X => ?_⟩
  calc h ▷ X ≫ E.action X
      = (h ≫ E.π X) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by
        simp [action]
    _ = 𝟙 _ ⊗≫ M ◁ (η_ X Xᘁ ▷ X) ⊗≫ (g X ▷ (Xᘁ ⊗ X) ≫ X ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by
        rw [hh X]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η_ X Xᘁ ▷ X ⊗≫ X ◁ ε_ X Xᘁ) ⊗≫ g X := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-! ### The structure morphisms as actions -/

/-- The product acts by the composite. -/
theorem mul_action (X : C) :
    E.mul ▷ X ≫ E.action X = (α_ _ _ _).hom ≫ E.obj ◁ E.action X ≫ E.action X := by
  calc E.mul ▷ X ≫ E.action X
      = (E.mul ≫ E.π X) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by simp [action]
    _ = 𝟙 _ ⊗≫ (E.π X ▷ E.obj) ▷ X ⊗≫ (X ⊗ Xᘁ) ◁ (E.π X ▷ X) ⊗≫
          X ◁ (ε_ X Xᘁ ▷ (Xᘁ ⊗ X) ≫ 𝟙_ C ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by
        rw [E.mul_π, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (E.π X ▷ (E.obj ⊗ X) ≫ (X ⊗ Xᘁ) ◁ E.action X) ⊗≫ X ◁ ε_ X Xᘁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [action]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [action]; monoidal

/-- The unit acts trivially. -/
theorem one_action (X : C) : E.one ▷ X ≫ E.action X = (λ_ X).hom := by
  calc E.one ▷ X ≫ E.action X
      = (E.one ≫ E.π X) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by simp [action]
    _ = 𝟙 _ ⊗≫ (η_ X Xᘁ ▷ X ⊗≫ X ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by rw [E.one_π]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The counit is the action on the unit object. -/
theorem counit_action : E.action (𝟙_ C) = (ρ_ E.obj).hom ≫ E.counit := by
  have h : ∀ (U A : C) (p : ExactPairing U A),
      (E.counit ≫ p.coevaluation') ▷ U ≫ (α_ _ _ _).hom ≫ U ◁ p.evaluation' ≫
        (ρ_ U).hom = E.counit ▷ U ≫ (λ_ U).hom := by
    intro U A p
    let : ExactPairing U A := p
    calc _ = E.counit ▷ U ≫ (η_ U A ▷ U ⊗≫ U ◁ ε_ U A) ⊗≫ 𝟙 _ := by
          change (E.counit ≫ η_ U A) ▷ U ≫ (α_ _ _ _).hom ≫ U ◁ ε_ U A ≫ _ = _
          monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [action, E.counit_π]
  refine (h _ _ (RightRigidCategory.rightDual (𝟙_ C)).exact).trans ?_
  rw [unitors_equal, rightUnitor_naturality]

/-- The coproduct acts on tensor products. -/
theorem comul_action (X Y : C) :
    E.action (X ⊗ Y) =
      E.comul ▷ (X ⊗ Y) ≫ tensorμ E.obj E.obj X Y ≫ (E.action X ⊗ₘ E.action Y) := by
  symm
  have hev := StringNet.rightDualTensorIso_comp_nestEval X Y
  have h1 : tensorμ E.obj E.obj X Y ≫ (E.action X ⊗ₘ E.action Y) =
      (E.π X ⊗ₘ E.π Y) ▷ (X ⊗ Y) ≫ tensorμ (X ⊗ Xᘁ) (Y ⊗ Yᘁ) X Y ≫
        (((α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom) ⊗ₘ
          ((α_ Y Yᘁ Y).hom ≫ Y ◁ ε_ Y Yᘁ ≫ (ρ_ Y).hom)) := by
    rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]
    rfl
  rw [h1, ← comp_whiskerRight_assoc, E.comul_π]
  calc _ = 𝟙 _ ⊗≫ E.π (X ⊗ Y) ▷ (X ⊗ Y) ⊗≫
          (X ⊗ Y) ◁ ((rightDualTensorIso X Y).hom ▷ (X ⊗ Y)) ⊗≫
          X ◁ ((β_ (Y ⊗ Yᘁ) Xᘁ).hom ▷ X ⊗≫ Xᘁ ◁ (β_ (Y ⊗ Yᘁ) X).hom) ▷ Y ⊗≫
          (X ◁ ε_ X Xᘁ ▷ (Y ⊗ Yᘁ)) ▷ Y ⊗≫ (X ⊗ Y) ◁ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by
        simp only [tensorμ, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ E.π (X ⊗ Y) ▷ (X ⊗ Y) ⊗≫
          (X ⊗ Y) ◁ ((rightDualTensorIso X Y).hom ▷ (X ⊗ Y)) ⊗≫
          X ◁ ((β_ (Y ⊗ Yᘁ) (Xᘁ ⊗ X)).hom ≫ ε_ X Xᘁ ▷ (Y ⊗ Yᘁ)) ▷ Y ⊗≫
          (X ⊗ Y) ◁ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_right_hom (Y ⊗ Yᘁ) Xᘁ X]; monoidal
    _ = 𝟙 _ ⊗≫ E.π (X ⊗ Y) ▷ (X ⊗ Y) ⊗≫ (X ⊗ Y) ◁ ((rightDualTensorIso X Y).hom ▷ (X ⊗ Y)) ⊗≫
          (X ⊗ Y ⊗ Yᘁ) ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ (X ⊗ Y) ◁ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = 𝟙 _ ⊗≫ E.π (X ⊗ Y) ▷ (X ⊗ Y) ⊗≫ (X ⊗ Y) ◁ ((rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
          StringNet.nestEval (ε_ Y Yᘁ) (ε_ X Xᘁ)) ⊗≫ 𝟙 _ := by
        dsimp only [StringNet.nestEval]; monoidal
    _ = _ := by rw [hev]; simp only [action]; monoidal

/-! ### Detection -/

omit [BraidedCategory C] [RibbonCategory C] in
/-- Morphisms into `Z ⊗ W` are detected by a family of actions of `W` when morphisms into `W`
are. -/
theorem hom_ext_whiskerLeft {W : C} {ι : Type*} {V : ι → C} (a : ∀ j, W ⊗ V j ⟶ V j)
    (ha : ∀ {M : C} {f g : M ⟶ W}, (∀ j, f ▷ V j ≫ a j = g ▷ V j ≫ a j) → f = g)
    {M Z : C} {f g : M ⟶ Z ⊗ W}
    (h : ∀ j, f ▷ V j ≫ (α_ _ _ _).hom ≫ Z ◁ a j = g ▷ V j ≫ (α_ _ _ _).hom ≫ Z ◁ a j) :
    f = g := by
  refine (tensorLeftHomEquiv M Z Zᘁ W).symm.injective
    (ha (f := (tensorLeftHomEquiv M Z Zᘁ W).symm f)
      (g := (tensorLeftHomEquiv M Z Zᘁ W).symm g) fun j => ?_)
  have key : ∀ f : M ⟶ Z ⊗ W, (tensorLeftHomEquiv M Z Zᘁ W).symm f ▷ V j ≫ a j =
      (α_ _ _ _).hom ≫ (Zᘁ : C) ◁ (f ▷ V j ≫ (α_ _ _ _).hom ≫ Z ◁ a j) ≫ (α_ _ _ _).inv ≫
        ε_ Z Zᘁ ▷ V j ≫ (λ_ (V j)).hom := fun f => by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
    calc _ = 𝟙 _ ⊗≫ (Zᘁ : C) ◁ (f ▷ V j) ⊗≫ (ε_ Z (Zᘁ : C) ▷ (W ⊗ V j) ≫ 𝟙_ C ◁ a j) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [key f, key g, h j]

omit [RibbonCategory C] in
/-- Morphisms into `D ⊗ Z` are detected by a family of actions of `D`, crossed over `Z`, when
morphisms into `D` are. -/
theorem hom_ext_crossed {D : C} {ι : Type*} {V : ι → C} (a : ∀ j, D ⊗ V j ⟶ V j)
    (ha : ∀ {M : C} {f g : M ⟶ D}, (∀ j, f ▷ V j ≫ a j = g ▷ V j ≫ a j) → f = g)
    {M Z : C} {f g : M ⟶ D ⊗ Z}
    (h : ∀ j, f ▷ V j ≫ (α_ _ _ _).hom ≫ D ◁ (β_ Z (V j)).hom ≫ (α_ _ _ _).inv ≫ a j ▷ Z =
      g ▷ V j ≫ (α_ _ _ _).hom ≫ D ◁ (β_ Z (V j)).hom ≫ (α_ _ _ _).inv ≫ a j ▷ Z) : f = g := by
  rw [← cancel_mono (β_ Z D).inv]
  refine hom_ext_whiskerLeft a ha fun j => ?_
  have key : ∀ f : M ⟶ D ⊗ Z, (f ≫ (β_ Z D).inv) ▷ V j ≫ (α_ _ _ _).hom ≫ Z ◁ a j =
      (f ▷ V j ≫ (α_ _ _ _).hom ≫ D ◁ (β_ Z (V j)).hom ≫ (α_ _ _ _).inv ≫ a j ▷ Z) ≫
        (β_ Z (V j)).inv := fun f => by
    simp only [Category.assoc, braiding_inv_naturality_left, braiding_tensor_right_inv,
      Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]
    simp
  rw [key f, key g, h j]

/-- Detection of `E ⊗ W` by the actions on tensor products. -/
theorem hom_ext_tensor {W : C} {ι : Type*} {V : ι → C} (a : ∀ j, W ⊗ V j ⟶ V j)
    (ha : ∀ {M : C} {f g : M ⟶ W}, (∀ j, f ▷ V j ≫ a j = g ▷ V j ≫ a j) → f = g)
    {M : C} {f g : M ⟶ E.obj ⊗ W}
    (h : ∀ X j, f ▷ (X ⊗ V j) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ a j) =
      g ▷ (X ⊗ V j) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ a j)) : f = g := by
  refine hom_ext_crossed E.action (fun hh => E.hom_ext_action hh) fun X =>
    hom_ext_whiskerLeft a ha fun j => ?_
  have key : ∀ f : M ⟶ E.obj ⊗ W, (f ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ W X).hom ≫
      (α_ _ _ _).inv ≫ E.action X ▷ W) ▷ V j ≫ (α_ _ _ _).hom ≫ X ◁ a j =
      (α_ M X (V j)).hom ≫ f ▷ (X ⊗ V j) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ a j) := fun f => by
    rw [MonoidalCategory.tensorHom_def]
    simp only [tensorμ]
    monoidal
  rw [key f, key g, h X j]

/-- Morphisms into `E ⊗ E` are detected by the actions on tensor products. -/
theorem hom_ext_action₂ {M : C} {f g : M ⟶ E.obj ⊗ E.obj}
    (h : ∀ X Y, f ▷ (X ⊗ Y) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ E.action Y) =
      g ▷ (X ⊗ Y) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ E.action Y)) : f = g :=
  E.hom_ext_tensor E.action (fun hh => E.hom_ext_action hh) h

/-- Morphisms into `E ⊗ E ⊗ E` are detected by the actions on tensor products. -/
theorem hom_ext_action₃ {M : C} {f g : M ⟶ E.obj ⊗ (E.obj ⊗ E.obj)}
    (h : ∀ X Y Z, f ▷ (X ⊗ (Y ⊗ Z)) ≫ tensorμ _ _ _ _ ≫
        (E.action X ⊗ₘ (tensorμ _ _ _ _ ≫ (E.action Y ⊗ₘ E.action Z))) =
      g ▷ (X ⊗ (Y ⊗ Z)) ≫ tensorμ _ _ _ _ ≫
        (E.action X ⊗ₘ (tensorμ _ _ _ _ ≫ (E.action Y ⊗ₘ E.action Z)))) : f = g :=
  E.hom_ext_tensor (V := fun j : C × C => j.1 ⊗ j.2)
    (fun j => tensorμ _ _ _ _ ≫ (E.action j.1 ⊗ₘ E.action j.2))
    (fun hh => E.hom_ext_action₂ fun X Y => hh (X, Y)) fun X j => h X j.1 j.2

/-! ### The laws -/

/-- The product is associative. -/
theorem mul_assoc' :
    E.mul ▷ E.obj ≫ E.mul = (α_ _ _ _).hom ≫ E.obj ◁ E.mul ≫ E.mul := by
  refine E.hom_ext_action fun X => ?_
  simp only [comp_whiskerRight, Category.assoc, E.mul_action]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, E.mul_action]
  simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    E.mul_action]
  monoidal

/-- The unit is a left unit. -/
theorem one_mul' : E.one ▷ E.obj ≫ E.mul = (λ_ E.obj).hom := by
  refine E.hom_ext_action fun X => ?_
  rw [comp_whiskerRight, Category.assoc, E.mul_action, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, E.one_action]
  simp

/-- The unit is a right unit. -/
theorem mul_one' : E.obj ◁ E.one ≫ E.mul = (ρ_ E.obj).hom := by
  refine E.hom_ext_action fun X => ?_
  rw [comp_whiskerRight, Category.assoc, E.mul_action, whisker_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, E.one_action]
  monoidal

/-- The coproduct is coassociative. -/
theorem comul_assoc :
    E.comul ≫ E.comul ▷ E.obj ≫ (α_ _ _ _).hom = E.comul ≫ E.obj ◁ E.comul := by
  refine E.hom_ext_action₃ fun X Y Z => ?_
  have hr : (E.comul ≫ E.obj ◁ E.comul) ▷ (X ⊗ (Y ⊗ Z)) ≫ tensorμ _ _ _ _ ≫
      (E.action X ⊗ₘ (tensorμ _ _ _ _ ≫ (E.action Y ⊗ₘ E.action Z))) =
      E.action (X ⊗ (Y ⊗ Z)) := by
    rw [comp_whiskerRight, Category.assoc, ← id_tensorHom E.obj E.comul,
      tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, id_whiskerRight, Category.id_comp,
      ← E.comul_action Y Z, ← E.comul_action]
  rw [hr, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  have hn := E.action_naturality (α_ X Y Z).hom
  rw [E.comul_action (X ⊗ Y) Z, E.comul_action X Y] at hn
  have e1 : (E.action X ⊗ₘ (tensorμ E.obj E.obj Y Z ≫ (E.action Y ⊗ₘ E.action Z))) =
      (E.obj ⊗ X) ◁ tensorμ E.obj E.obj Y Z ≫ (E.action X ⊗ₘ (E.action Y ⊗ₘ E.action Z)) := by
    rw [whiskerLeft_comp_tensorHom]
  rw [e1, ← cancel_epi (E.obj ◁ (α_ X Y Z).hom), hn, whisker_exchange_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc]
  have e2 : (α_ E.obj E.obj E.obj).hom ▷ ((X ⊗ Y) ⊗ Z) ≫
      ((E.obj ⊗ E.obj ⊗ E.obj) ◁ (α_ X Y Z).hom) ≫ tensorμ E.obj (E.obj ⊗ E.obj) X (Y ⊗ Z) ≫
      (E.obj ⊗ X) ◁ tensorμ E.obj E.obj Y Z =
    tensorμ (E.obj ⊗ E.obj) E.obj (X ⊗ Y) Z ≫ tensorμ E.obj E.obj X Y ▷ (E.obj ⊗ Z) ≫
      (α_ _ _ _).hom := by
    rw [← MonoidalCategory.tensorHom_def_assoc]
    exact (associator_monoidal _ _ _ _ _ _).symm
  rw [reassoc_of% e2, ← associator_naturality, ← tensorHom_id E.comul E.obj,
    tensorμ_natural_left_assoc, id_whiskerRight, whiskerRight_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]
  simp only [Category.assoc]

/-- The counit is a left counit. -/
theorem counit_comul : E.comul ≫ E.counit ▷ E.obj ≫ (λ_ E.obj).hom = 𝟙 E.obj := by
  refine E.hom_ext_action fun X => ?_
  have hn := E.action_naturality (λ_ X).hom
  rw [E.comul_action, E.counit_action] at hn
  rw [id_whiskerRight, Category.id_comp, ← cancel_epi (E.obj ◁ (λ_ X).hom), hn]
  simp only [tensorμ, MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
    braiding_tensorUnit_right]
  rw [whisker_exchange_assoc]
  monoidal

/-- The counit is a right counit. -/
theorem comul_counit : E.comul ≫ E.obj ◁ E.counit ≫ (ρ_ E.obj).hom = 𝟙 E.obj := by
  refine E.hom_ext_action fun X => ?_
  have hn := E.action_naturality (ρ_ X).hom
  rw [E.comul_action, E.counit_action] at hn
  rw [id_whiskerRight, Category.id_comp, ← cancel_epi (E.obj ◁ (ρ_ X).hom), hn]
  have hb : (β_ E.obj X).hom ≫ X ◁ E.counit = E.counit ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← braiding_naturality_left, braiding_tensorUnit_left]
  symm
  calc _ = E.comul ▷ (X ⊗ 𝟙_ C) ⊗≫
        (E.obj ◁ (β_ E.obj X).hom ⊗≫ (E.action X ▷ E.obj ≫ X ◁ E.counit)) ⊗≫ 𝟙 _ := by
        simp only [tensorμ, MonoidalCategory.tensorHom_def]; monoidal
    _ = E.comul ▷ (X ⊗ 𝟙_ C) ⊗≫
        E.obj ◁ ((β_ E.obj X).hom ≫ X ◁ E.counit) ⊗≫ E.action X ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hb]; monoidal

/-- The coproduct of the unit. -/
theorem one_comul : E.one ≫ E.comul = (λ_ _).inv ≫ (E.one ⊗ₘ E.one) := by
  refine E.hom_ext_action₂ fun X Y => ?_
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, ← E.comul_action, E.one_action,
    Category.assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, E.one_action,
    E.one_action, ← tensor_left_unitality]

/-- The counit of the unit. -/
theorem one_counit : E.one ≫ E.counit = 𝟙 _ := by
  have h := E.one_action (𝟙_ C)
  rw [E.counit_action, rightUnitor_naturality_assoc, unitors_equal] at h
  exact (cancel_epi (ρ_ (𝟙_ C)).hom).1 (by rw [h, Category.comp_id])

/-- The coproduct is multiplicative. -/
theorem mul_comul :
    E.mul ≫ E.comul = (E.comul ⊗ₘ E.comul) ≫ tensorμ _ _ _ _ ≫ (E.mul ⊗ₘ E.mul) := by
  refine E.hom_ext_action₂ fun X Y => ?_
  simp only [comp_whiskerRight, Category.assoc]
  rw [← E.comul_action, E.mul_action, tensorμ_natural_left_assoc (f₁ := E.mul) (f₂ := E.mul),
    tensorHom_comp_tensorHom, E.mul_action, E.mul_action,
    ← tensorHom_comp_tensorHom, tensor_associativity_assoc, ← tensorHom_comp_tensorHom,
    ← tensorμ_natural_right_assoc, ← whiskerLeft_comp_assoc, E.comul_action,
    whiskerLeft_comp_assoc, whisker_exchange_assoc, MonoidalCategory.tensorHom_def' E.comul E.comul,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, whisker_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- There is an antipode that, followed by the action on an object, is the transpose of the
action on the dual. -/
theorem exists_antipode_evaluation :
    ∃ S : E.obj ⟶ E.obj, E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one ∧
      ∀ X : C, Xᘁ ◁ (S ▷ X ≫ E.action X) ≫ ε_ X Xᘁ =
        (α_ _ _ _).inv ≫ ((β_ E.obj Xᘁ).inv ≫ E.action Xᘁ) ▷ X ≫ ε_ X Xᘁ := by
  let P : ∀ X : C, Xᘁ ⊗ E.obj ⊗ X ⟶ 𝟙_ C := fun X =>
    (α_ _ _ _).inv ≫ ((β_ E.obj Xᘁ).inv ≫ E.action Xᘁ) ▷ X ≫ ε_ X Xᘁ
  have hP : ∀ {X Y : C} (f : X ⟶ Y),
      fᘁ ▷ (E.obj ⊗ X) ≫ P X = Yᘁ ◁ (E.obj ◁ f) ≫ P Y := fun {X Y} f => by
    simp only [P]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      braiding_inv_naturality_left_assoc, E.action_naturality]
    simp only [comp_whiskerRight, Category.assoc]
    rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc]
  let σ : ∀ X : C, E.obj ⊗ X ⟶ X := fun X =>
    (λ_ _).inv ≫ η_ X Xᘁ ▷ (E.obj ⊗ X) ≫ (α_ _ _ _).hom ≫ X ◁ P X ≫ (ρ_ X).hom
  have hσ : ∀ {X Y : C} (f : X ⟶ Y), E.obj ◁ f ≫ σ Y = σ X ≫ f := fun {X Y} f => by
    calc E.obj ◁ f ≫ σ Y
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ (E.obj ◁ f) ≫ η_ Y Yᘁ ▷ (E.obj ⊗ Y)) ⊗≫ Y ◁ P Y ⊗≫ 𝟙 _ := by
          simp only [σ]; monoidal
      _ = 𝟙 _ ⊗≫ η_ Y Yᘁ ▷ (E.obj ⊗ X) ⊗≫ Y ◁ (Yᘁ ◁ (E.obj ◁ f) ≫ P Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ Y Yᘁ ≫ Y ◁ rightAdjointMate f) ▷ (E.obj ⊗ X) ⊗≫ Y ◁ P X ⊗≫ 𝟙 _ := by
          rw [← hP f]; monoidal
      _ = 𝟙 _ ⊗≫ η_ X Xᘁ ▷ (E.obj ⊗ X) ⊗≫ (f ▷ (Xᘁ ⊗ E.obj ⊗ X) ≫ Y ◁ P X) ⊗≫ 𝟙 _ := by
          rw [coevaluation_comp_rightAdjointMate]; monoidal
      _ = _ := by
          rw [← whisker_exchange]; simp only [σ]; monoidal
  obtain ⟨S, hS⟩ := E.exists_action_eq σ fun f => hσ f
  have hσP : ∀ X, (Xᘁ : C) ◁ σ X ≫ ε_ X Xᘁ = P X := fun X => by
    calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (η_ X Xᘁ ▷ (E.obj ⊗ X)) ⊗≫
          ((Xᘁ ⊗ X) ◁ P X ≫ ε_ X Xᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by simp only [σ]; monoidal
      _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ▷ (E.obj ⊗ X) ⊗≫ P X := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  refine ⟨S, E.hom_ext_action fun X => ?_, fun X => by rw [hS]; exact hσP X⟩
  simp only [comp_whiskerRight, Category.assoc, E.mul_action, E.one_action]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, hS]
  have hz : ∀ {M : C} (g : M ⟶ X), g = (λ_ M).inv ≫ η_ X Xᘁ ▷ M ≫ (α_ _ _ _).hom ≫
      X ◁ (Xᘁ ◁ g ≫ ε_ X Xᘁ) ≫ (ρ_ X).hom := fun {M} g => by
    symm
    calc _ = 𝟙 _ ⊗≫ (η_ X Xᘁ ▷ M ≫ (X ⊗ Xᘁ) ◁ g) ⊗≫ X ◁ ε_ X Xᘁ ⊗≫ 𝟙 _ := by monoidal
      _ = g ⊗≫ (η_ X Xᘁ ▷ X ⊗≫ X ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = g := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [hz (E.comul ▷ X ≫ _), hz (E.counit ▷ X ≫ _)]
  congr 5
  have hn := E.action_naturality (ε_ X Xᘁ)
  rw [E.counit_action, E.comul_action, MonoidalCategory.tensorHom_def'] at hn
  simp only [Category.assoc] at hn
  calc (Xᘁ : C) ◁ (E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ E.action X ≫ σ X) ≫ ε_ X (Xᘁ : C)
      = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ E.comul ▷ X ⊗≫
          ((Xᘁ ⊗ E.obj) ◁ E.action X ≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X) ⊗≫
            ε_ X (Xᘁ : C) := by
        simp only [whiskerLeft_comp, Category.assoc, hσP]; simp only [P]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ E.comul ▷ X ⊗≫
          ((β_ E.obj (Xᘁ : C)).inv ▷ (E.obj ⊗ X) ≫ (E.obj ⊗ (Xᘁ : C)) ◁ E.action X) ⊗≫
            E.action (Xᘁ : C) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ E.comul ▷ X ⊗≫ (β_ E.obj (Xᘁ : C)).inv ▷ E.obj ▷ X ⊗≫
          E.obj ◁ ((β_ E.obj (Xᘁ : C)).inv ≫ (β_ E.obj (Xᘁ : C)).hom) ▷ X ⊗≫
          (E.obj ⊗ (Xᘁ : C)) ◁ E.action X ⊗≫ E.action (Xᘁ : C) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ E.comul ≫ (β_ (E.obj ⊗ E.obj) (Xᘁ : C)).inv) ▷ X ⊗≫
          E.obj ◁ (β_ E.obj (Xᘁ : C)).hom ▷ X ⊗≫
          ((E.obj ⊗ (Xᘁ : C)) ◁ E.action X ≫ E.action (Xᘁ : C) ▷ X) ⊗≫ ε_ X (Xᘁ : C) := by
        rw [braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ E.obj (Xᘁ : C)).inv ▷ X ⊗≫ (E.comul ▷ ((Xᘁ : C) ⊗ X) ≫ tensorμ _ _ _ _ ≫
          (E.obj ⊗ (Xᘁ : C)) ◁ E.action X ≫ E.action (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C)) := by
        rw [braiding_inv_naturality_right]; simp only [tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.counit ▷ (Xᘁ : C)) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
        rw [← hn, ← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal]
        monoidal
    _ = _ := by
        rw [← braiding_inv_naturality_right, braiding_inv_tensorUnit_left]; monoidal

/-- There is an antipode. -/
theorem exists_antipode :
    ∃ S : E.obj ⟶ E.obj, E.comul ≫ S ▷ E.obj ≫ E.mul = E.counit ≫ E.one :=
  let ⟨S, hS, _⟩ := E.exists_antipode_evaluation
  ⟨S, hS⟩

/-- The coproduct commutes with a half-braiding: acting by the second factor and crossing is
crossing and acting by the first. -/
theorem comul_action_swap (X : C) :
    E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ E.action X ≫ (β_ X E.obj).inv =
      E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ E.obj X).hom ≫ (α_ _ _ _).inv ≫
        E.action X ▷ E.obj := by
  refine hom_ext_whiskerLeft E.action (fun hh => E.hom_ext_action hh) fun Y => ?_
  have hr : (E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ E.obj X).hom ≫ (α_ _ _ _).inv ≫
      E.action X ▷ E.obj) ▷ Y ≫ (α_ _ _ _).hom ≫ X ◁ E.action Y =
      (α_ _ _ _).hom ≫ E.action (X ⊗ Y) := by
    rw [E.comul_action, MonoidalCategory.tensorHom_def]
    simp only [tensorμ]
    monoidal
  have hn := E.action_naturality (β_ X Y).hom
  rw [hr, ← cancel_mono (β_ X Y).hom]
  simp only [Category.assoc]
  rw [← hn]
  calc _ = (E.comul ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ E.action X ≫ (β_ X E.obj).inv) ▷ Y ≫
        (α_ _ _ _).hom ≫ (β_ X (E.obj ⊗ Y)).hom ≫ E.action Y ▷ X := by
        rw [← braiding_naturality_right]
    _ = 𝟙 _ ⊗≫ E.comul ▷ (X ⊗ Y) ⊗≫ E.obj ◁ (E.action X ▷ Y ≫ (β_ X Y).hom) ⊗≫
          E.action Y ▷ X := by
        rw [braiding_tensor_right_hom]
        calc _ = 𝟙 _ ⊗≫ E.comul ▷ (X ⊗ Y) ⊗≫ E.obj ◁ E.action X ▷ Y ⊗≫
              ((β_ X E.obj).inv ≫ (β_ X E.obj).hom) ▷ Y ⊗≫ E.obj ◁ (β_ X Y).hom ⊗≫
              E.action Y ▷ X := by monoidal
          _ = _ := by rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (E.comul ▷ (X ⊗ Y) ≫ (E.obj ⊗ E.obj) ◁ (β_ X Y).hom) ⊗≫
          E.obj ◁ (β_ E.obj Y).hom ▷ X ⊗≫ ((E.obj ⊗ Y) ◁ E.action X ≫ E.action Y ▷ X) := by
        rw [braiding_naturality_left, braiding_tensor_left_hom]; monoidal
    _ = _ := by
        rw [← whisker_exchange, E.comul_action, MonoidalCategory.tensorHom_def']
        simp only [tensorμ]
        monoidal

end CategoryTheory.RibbonCategory.LyubashenkoEnd
