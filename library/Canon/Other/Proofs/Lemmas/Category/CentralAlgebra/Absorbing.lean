import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided

/-!
# The ideal of maps absorbing the double braiding

A map of free modules absorbs the double braiding with `A` exactly when, followed by it, the
braiding is natural for the action `A ⊗ A ⟶ A`. So these maps form a two-sided ideal closed under
tensor products and under bending, and before one of them the braiding is natural in both
arguments.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon

universe v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

namespace FreeModule

open CentralAlgebra

omit [IsCommMonObj A] in
/-- The inverse associator of free modules, in `Q`. -/
theorem associator_inv_map (X Y Z : FreeModule (centralOf A)) :
    (α_ X Y Z).inv.map = (α_ X.of Y.of Z.of).inv ▷ A :=
  rfl

omit [IsCommMonObj A] in
/-- The inverse left unitor of free modules, in `Q`. -/
theorem leftUnitor_inv_map (X : FreeModule (centralOf A)) : (λ_ X).inv.map = (λ_ X.of).inv ▷ A :=
  rfl

omit [IsCommMonObj A] in
/-- The braiding with a product of free modules. -/
theorem braid_tensor_right (X Y Z : FreeModule (centralOf A)) :
    (braid X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (braid X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (braid X Z).hom ≫ (α_ Y Z X).inv := by
  refine hom_ext ?_
  simp only [comp_map, whiskerLeft_map, whiskerRight_map, braid_hom_map, associator_hom_map,
    associator_inv_map, tensor_of, BraidedCategory.braiding_tensor_right_hom, comp_whiskerRight,
    swap, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv, Category.assoc]
  have e := whisker_exchange ((β_ X.of Y.of).hom) ((β_ Z.of A).hom)
  symm
  calc _ = (α_ X.of Y.of Z.of).inv ▷ A ⊗≫ ((X.of ⊗ Y.of) ◁ (β_ Z.of A).hom ≫
        (β_ X.of Y.of).hom ▷ (A ⊗ Z.of)) ⊗≫ (Y.of ⊗ X.of) ◁ (β_ Z.of A).inv ⊗≫
          Y.of ◁ (β_ X.of Z.of).hom ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = (α_ X.of Y.of Z.of).inv ▷ A ⊗≫ (β_ X.of Y.of).hom ▷ (Z.of ⊗ A) ⊗≫
          (Y.of ⊗ X.of) ◁ ((β_ Z.of A).hom ≫ (β_ Z.of A).inv) ⊗≫
          Y.of ◁ (β_ X.of Z.of).hom ▷ A ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The multiplication of `A`, as a map from the free module on `A` to the unit. -/
def actionHom : (⟨A⟩ : FreeModule (centralOf A)) ⟶ 𝟙_ (FreeModule (centralOf A)) :=
  extend (λ_ A).inv

omit [IsCommMonObj A] in
/-- A map absorbs the double braiding if and only if the braiding before it is natural for the
action. -/
theorem absorbsMonodromy_iff {Z W : FreeModule (centralOf A)} (f : Z ⟶ W) :
    AbsorbsMonodromy f ↔
      actionHom ▷ Z ≫ (λ_ Z).hom ≫ f = (braid ⟨A⟩ Z).hom ≫ Z ◁ actionHom ≫ (ρ_ Z).hom ≫ f := by
  have el : actionHom ▷ Z ≫ (λ_ Z).hom ≫ f =
      extend (X := ⟨A⟩ ⊗ Z) ((β_ Z.of A).inv ≫ f.map) := by
    change whiskerRightHom (extend (λ_ A).inv) Z.of ≫ (λ_ Z).hom ≫ f = _
    rw [whiskerRightHom_extend, extend_comp]
    congr 1
    simp [swap]
  have er : (braid ⟨A⟩ Z).hom ≫ Z ◁ actionHom ≫ (ρ_ Z).hom ≫ f =
      extend (X := ⟨A⟩ ⊗ Z) ((β_ A Z.of).hom ≫ f.map) := by
    have hρ : Z ◁ actionHom ≫ (ρ_ Z).hom = extend (X := Z ⊗ ⟨A⟩) (Y := Z) (𝟙 (Z.of ⊗ A)) := by
      change whiskerLeftHom Z.of (extend (λ_ A).inv) ≫ (ρ_ Z).hom = _
      rw [whiskerLeftHom_extend, extend_comp]
      congr 1
      simp
    rw [reassoc_of% hρ, extend_comp]
    refine hom_ext ?_
    simp
  rw [el, er, AbsorbsMonodromy]
  constructor
  · intro h
    congr 1
    conv_lhs => rw [← h]
    simp
  · intro h
    have h' := congrArg restrict h
    rw [restrict_extend, restrict_extend] at h'
    rw [Category.assoc, ← h', Iso.hom_inv_id_assoc]

/-- Absorbing maps stay so after precomposition. -/
theorem AbsorbsMonodromy.comp_left {Z Z' W : FreeModule (centralOf A)} {f : Z' ⟶ W}
    (hf : AbsorbsMonodromy f) (i : Z ⟶ Z') : AbsorbsMonodromy (i ≫ f) := by
  rw [absorbsMonodromy_iff] at hf ⊢
  rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc, hf,
    braid_naturality_right_assoc, ← rightUnitor_naturality_assoc,
    ← whisker_exchange_assoc]

/-- The tensor product of two absorbing maps is absorbing. -/
theorem AbsorbsMonodromy.tensor {Z W Z' W' : FreeModule (centralOf A)} {f : Z ⟶ W} {g : Z' ⟶ W'}
    (hf : AbsorbsMonodromy f) (hg : AbsorbsMonodromy g) : AbsorbsMonodromy (f ⊗ₘ g) := by
  rw [absorbsMonodromy_iff] at hf hg ⊢
  rw [braid_tensor_right, tensorHom_def f g]
  have hex : f ▷ Z' ≫ W ◁ g = Z ◁ g ≫ f ▷ W' := (whisker_exchange f g).symm
  calc _ = (α_ ⟨A⟩ Z Z').inv ≫ (actionHom ▷ Z ≫ (λ_ Z).hom ≫ f) ▷ Z' ≫ W ◁ g := by monoidal
    _ = (α_ ⟨A⟩ Z Z').inv ≫ (braid ⟨A⟩ Z).hom ▷ Z' ≫ (α_ Z ⟨A⟩ Z').hom ≫
          Z ◁ (actionHom ▷ Z' ≫ (λ_ Z').hom) ≫ (f ▷ Z' ≫ W ◁ g) := by
        rw [hf]; monoidal
    _ = (α_ ⟨A⟩ Z Z').inv ≫ (braid ⟨A⟩ Z).hom ▷ Z' ≫ (α_ Z ⟨A⟩ Z').hom ≫
          Z ◁ (actionHom ▷ Z' ≫ (λ_ Z').hom ≫ g) ≫ f ▷ W' := by
        rw [hex]; monoidal
    _ = (α_ ⟨A⟩ Z Z').inv ≫ (braid ⟨A⟩ Z).hom ▷ Z' ≫ (α_ Z ⟨A⟩ Z').hom ≫
          Z ◁ ((braid ⟨A⟩ Z').hom ≫ Z' ◁ actionHom ≫ (ρ_ Z').hom) ≫ (Z ◁ g ≫ f ▷ W') := by
        rw [hg]; monoidal
    _ = _ := by rw [← hex]; monoidal

/-- An absorbing map bent around a pairing is absorbing. -/
theorem AbsorbsMonodromy.bend {Z Z' W W' : FreeModule (centralOf A)} {f : Z ⟶ Z'}
    (hf : AbsorbsMonodromy f) (e : W ⊗ Z' ⟶ 𝟙_ _) (d : 𝟙_ _ ⟶ Z ⊗ W') :
    AbsorbsMonodromy
      ((ρ_ W).inv ≫ W ◁ d ≫ (α_ W Z W').inv ≫ (W ◁ f ≫ e) ▷ W' ≫ (λ_ W').hom) := by
  rw [absorbsMonodromy_iff] at hf ⊢
  have hb : (braid (⟨A⟩ : FreeModule (centralOf A)) W).hom ▷ Z ≫ (α_ W ⟨A⟩ Z).hom ≫
      W ◁ (braid ⟨A⟩ Z).hom = (α_ ⟨A⟩ W Z).hom ≫ (braid ⟨A⟩ (W ⊗ Z)).hom ≫ (α_ W Z ⟨A⟩).hom := by
    simp [braid_tensor_right]
  have hn := braid_naturality_right (⟨A⟩ : FreeModule (centralOf A)) (W ◁ f ≫ e)
  have h1 : (braid (⟨A⟩ : FreeModule (centralOf A)) (𝟙_ _)).hom =
      (ρ_ _).hom ≫ (λ_ _).inv := by
    refine hom_ext ?_
    simp [braiding_tensorUnit_right, leftUnitor_inv_map]
  rw [h1] at hn
  -- the two sides after evaluating against `Z`
  have key : (α_ ⟨A⟩ W Z).hom ≫ ⟨A⟩ ◁ (W ◁ f ≫ e) ≫ (ρ_ _).hom ≫ actionHom =
      ((braid ⟨A⟩ W).hom ≫ W ◁ actionHom ≫ (ρ_ W).hom) ▷ Z ≫ W ◁ f ≫ e := by
    symm
    calc _ = (braid ⟨A⟩ W).hom ▷ Z ≫ (α_ W ⟨A⟩ Z).hom ≫
          W ◁ (actionHom ▷ Z ≫ (λ_ Z).hom ≫ f) ≫ e := by monoidal
      _ = ((braid ⟨A⟩ W).hom ▷ Z ≫ (α_ W ⟨A⟩ Z).hom ≫ W ◁ (braid ⟨A⟩ Z).hom) ≫
          W ◁ (Z ◁ actionHom ≫ (ρ_ Z).hom ≫ f) ≫ e := by rw [hf]; monoidal
      _ = (α_ ⟨A⟩ W Z).hom ≫ (braid ⟨A⟩ (W ⊗ Z)).hom ≫
          ((W ⊗ Z) ◁ actionHom ≫ (W ◁ f ≫ e) ▷ _) ≫ (ρ_ _).hom := by
        rw [hb]; monoidal
      _ = (α_ ⟨A⟩ W Z).hom ≫ ((braid ⟨A⟩ (W ⊗ Z)).hom ≫ (W ◁ f ≫ e) ▷ ⟨A⟩) ≫
          𝟙_ _ ◁ actionHom ≫ (ρ_ _).hom := by rw [whisker_exchange]; simp
      _ = _ := by rw [← hn]; simp [← unitors_equal]
  calc _ = (ρ_ _).inv ≫ (⟨A⟩ ⊗ W) ◁ d ≫ (α_ _ Z W').inv ≫
        ((α_ ⟨A⟩ W Z).hom ≫ (⟨A⟩ ◁ (W ◁ f ≫ e) ≫ actionHom ▷ 𝟙_ _) ≫ (λ_ _).hom) ▷ W' ≫
          (λ_ W').hom := by
        rw [whisker_exchange]
        calc _ = (ρ_ _).inv ≫ (actionHom ▷ W ▷ 𝟙_ _ ≫ (𝟙_ _ ⊗ W) ◁ d) ≫ (α_ _ Z W').inv ≫
              ((λ_ W).hom ▷ Z ≫ W ◁ f ≫ e) ▷ W' ≫ (λ_ W').hom := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      have : (⟨A⟩ ◁ (W ◁ f ≫ e) ≫ actionHom ▷ 𝟙_ _) ≫ (λ_ _).hom =
          ⟨A⟩ ◁ (W ◁ f ≫ e) ≫ (ρ_ _).hom ≫ actionHom := by simp [unitors_equal]
      rw [this, key]
      calc _ = (ρ_ _).inv ≫ ((⟨A⟩ ⊗ W) ◁ d ≫
            ((braid ⟨A⟩ W).hom ≫ W ◁ actionHom ≫ (ρ_ W).hom) ▷ (Z ⊗ W')) ≫ (α_ _ Z W').inv ≫
            (W ◁ f ≫ e) ▷ W' ≫ (λ_ W').hom := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal

/-- Before an absorbing map the braiding is natural in both arguments. -/
theorem AbsorbsMonodromy.tensorHom_comp_braid {X X' Y Y' : FreeModule (centralOf A)} (f : X ⟶ X')
    {g : Y ⟶ Y'} (hg : AbsorbsMonodromy g) :
    (f ⊗ₘ g) ≫ (braid X' Y').hom = (braid X Y).hom ≫ (g ⊗ₘ f) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def', Category.assoc,
    braid_naturality_right, braid_naturality_left f hg]

end FreeModule

end Canon
