import Canon.CategoryTheory.Monoidal.Center
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The duals of a symmetric monoidal category

In a symmetric monoidal category the tensor product of two duals is the dual of the tensor product.
So the duals form a functor from the opposite category that keeps tensor products and braidings, and
sums of maps.

## Main results

* `SatakeTheory.dualMonoidal`, `SatakeTheory.dualBraided`: the duals keep tensor products and braidings.
* `SatakeTheory.dualAdditive`: the duals keep sums of maps.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite Functor RibbonCategory

noncomputable section

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Pairing

variable [RightRigidCategory C]

/-- The pairing of an object with its dual. -/
@[instance_reducible]
def dualPairing (X : Cᵒᵖ) : ExactPairing X.unop ((opRightDualFunctor C).obj X) :=
  (RightRigidCategory.rightDual X.unop).exact

attribute [local instance] dualPairing

/-- The pairing given by a map to a dual. -/
def pairBy {X : Cᵒᵖ} {Z : C} (f : Z ⟶ (opRightDualFunctor C).obj X) : Z ⊗ X.unop ⟶ 𝟙_ C :=
  f ▷ X.unop ≫ ε_ X.unop _

/-- Maps to a dual are equal when their pairings are. -/
theorem dual_hom_ext {X : Cᵒᵖ} {Z : C} {f g : Z ⟶ (opRightDualFunctor C).obj X}
    (h : pairBy f = pairBy g) : f = g :=
  whiskerRight_evaluation_injective h

theorem pairBy_comp {X : Cᵒᵖ} {Y Z : C} (g : Y ⟶ Z) (f : Z ⟶ (opRightDualFunctor C).obj X) :
    pairBy (g ≫ f) = g ▷ X.unop ≫ pairBy f := by
  simp [pairBy]

theorem pairBy_comp_map {X Y : Cᵒᵖ} {Z : C} (f : Z ⟶ (opRightDualFunctor C).obj X) (h : X ⟶ Y) :
    pairBy (f ≫ (opRightDualFunctor C).map h) = Z ◁ h.unop ≫ pairBy f := by
  rw [pairBy_comp, pairBy, pairBy, whisker_exchange_assoc]
  exact congrArg (f ▷ Y.unop ≫ ·) (rightAdjointMate_comp_evaluation h.unop)

theorem pairBy_map {X Y : Cᵒᵖ} (h : X ⟶ Y) :
    pairBy ((opRightDualFunctor C).map h) = _ ◁ h.unop ≫ pairBy (𝟙 _) := by
  rw [← pairBy_comp_map, Category.id_comp]

/-- The duals keep sums of maps. -/
instance dualAdditive [Preadditive C] [MonoidalPreadditive C] :
    (opRightDualFunctor C).Additive where
  map_add {X Y f g} := dual_hom_ext <| by
    have h {Z : C} (a b : Z ⟶ (opRightDualFunctor C).obj Y) :
        pairBy (a + b) = pairBy a + pairBy b := by
      simp [pairBy]
    rw [h, pairBy_map, pairBy_map, pairBy_map, unop_add]
    simp

variable (C) in
/-- The unit is its own dual. -/
def dualUnitIso : 𝟙_ C ≅ (opRightDualFunctor C).obj (𝟙_ Cᵒᵖ) :=
  rightDualIso exactPairingUnit (dualPairing (𝟙_ Cᵒᵖ))

theorem pairBy_dualUnitIso : pairBy (dualUnitIso C).hom = (ρ_ (𝟙_ C)).hom :=
  rightDualIso_hom_whiskerRight_evaluation _ _

end Pairing

variable [SymmetricCategory C]

/-- The pairing of a tensor product with the tensor product of duals. -/
@[instance_reducible]
def tensorPairing (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    ExactPairing (X ⊗ Y) (X' ⊗ Y') :=
  let _ : ExactPairing (C := C × C) (X, Y) (X', Y') :=
    { coevaluation' := (η_ X X', η_ Y Y')
      evaluation' := (ε_ X X', ε_ Y Y')
      coevaluation_evaluation' := Prod.ext (by simp) (by simp)
      evaluation_coevaluation' := Prod.ext (by simp) (by simp) }
  Functor.Monoidal.mapExactPairing (tensor C) (X, Y) (X', Y')

variable [RightRigidCategory C]

attribute [local instance] dualPairing

/-- The tensor product of duals is the dual of the tensor product. -/
def dualTensorIso (X Y : Cᵒᵖ) : (opRightDualFunctor C).obj X ⊗ (opRightDualFunctor C).obj Y ≅
    (opRightDualFunctor C).obj (X ⊗ Y) :=
  rightDualIso (tensorPairing X.unop _ Y.unop _) (dualPairing (X ⊗ Y))

theorem pairBy_dualTensorIso {X Y : Cᵒᵖ} {Z W : C} (f : Z ⟶ (opRightDualFunctor C).obj X)
    (g : W ⟶ (opRightDualFunctor C).obj Y) : pairBy ((f ⊗ₘ g) ≫ (dualTensorIso X Y).hom) =
      tensorμ Z W X.unop Y.unop ≫ (pairBy f ⊗ₘ pairBy g) ≫ (λ_ (𝟙_ C)).hom := by
  have h : pairBy (dualTensorIso X Y).hom = tensorμ _ _ X.unop Y.unop ≫
    (ε_ X.unop _ ⊗ₘ ε_ Y.unop _) ≫ (λ_ (𝟙_ C)).hom := rightDualIso_hom_whiskerRight_evaluation _ _
  rw [pairBy_comp, h, pairBy, pairBy, ← tensorHom_comp_tensorHom, Category.assoc]
  exact tensorμ_natural_left_assoc f g X.unop Y.unop _

theorem pairBy_dualTensorIso_hom (X Y : Cᵒᵖ) : pairBy (dualTensorIso X Y).hom =
    tensorμ _ _ X.unop Y.unop ≫ (pairBy (𝟙 _) ⊗ₘ pairBy (𝟙 _)) ≫ (λ_ (𝟙_ C)).hom := by
  simpa using pairBy_dualTensorIso (𝟙 ((opRightDualFunctor C).obj X))
    (𝟙 ((opRightDualFunctor C).obj Y))

/-- **The duals keep tensor products.** -/
instance dualMonoidal : (opRightDualFunctor C).Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := dualUnitIso C
      μIso := dualTensorIso
      μIso_hom_natural_left {X Y} f Z := dual_hom_ext <| by
        rw [pairBy_comp_map, ← tensorHom_id, pairBy_dualTensorIso, pairBy_map,
          pairBy_dualTensorIso_hom, unop_whiskerRight, ← tensorHom_id, tensorμ_natural_right_assoc,
          tensorHom_comp_tensorHom_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      μIso_hom_natural_right Z f := dual_hom_ext <| by
        rw [pairBy_comp_map, ← id_tensorHom, pairBy_dualTensorIso, pairBy_map,
          pairBy_dualTensorIso_hom, unop_whiskerLeft, ← id_tensorHom Z.unop,
          tensorμ_natural_right_assoc, tensorHom_comp_tensorHom_assoc,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      associativity X Y Z := dual_hom_ext <| by
        have k {a b c d : C} (t : d ⟶ a ⊗ b) (u : a ⟶ 𝟙_ C) (v : b ⟶ 𝟙_ C) (w : c ⟶ 𝟙_ C) :
            (t ≫ (u ⊗ₘ v) ≫ (λ_ _).hom ⊗ₘ w) ≫ (λ_ _).hom =
              t ▷ c ≫ (α_ _ _ _).hom ≫ (u ⊗ₘ (v ⊗ₘ w) ≫ (λ_ _).hom) ≫ (λ_ _).hom := by
          simp [tensorHom_def]
        rw [← Category.assoc, pairBy_comp_map, ← tensorHom_id, pairBy_dualTensorIso,
          pairBy_dualTensorIso_hom, pairBy_comp, ← id_tensorHom _ (dualTensorIso Y Z).hom,
          pairBy_dualTensorIso, pairBy_dualTensorIso_hom, k]
        refine (congrArg (_ ≫ ·) (associator_monoidal_assoc _ _ _ X.unop Y.unop Z.unop _)).trans ?_
        simp [tensorHom_def']
      left_unitality X := dual_hom_ext <| by
        have k {a : C} (u : a ⟶ 𝟙_ C) : ((ρ_ (𝟙_ C)).hom ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom =
            (λ_ (𝟙_ C)).hom ▷ a ≫ (λ_ a).hom ≫ u := by
          monoidal
        rw [← Category.assoc, pairBy_comp_map, ← tensorHom_id, pairBy_dualTensorIso,
          pairBy_dualUnitIso, k]
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (leftUnitor_monoidal_assoc _ X.unop _))
        simp [pairBy, tensorHom_def']
      right_unitality X := dual_hom_ext <| by
        have k {a : C} (u : a ⟶ 𝟙_ C) : (u ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom =
            a ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ a).hom ≫ u := by
          monoidal
        rw [← Category.assoc, pairBy_comp_map, ← id_tensorHom _ (dualUnitIso C).hom,
          pairBy_dualTensorIso, pairBy_dualUnitIso, k]
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (rightUnitor_monoidal_assoc _ X.unop _))
        simp [pairBy, tensorHom_def'] }

/-- **The duals keep braidings.** -/
instance dualBraided : (opRightDualFunctor C).Braided where
  braided X Y := dual_hom_ext <| by
    have h (a b c d : C) : tensorμ a b c d ≫ (β_ (a ⊗ c) (b ⊗ d)).hom =
        ((β_ a b).hom ⊗ₘ (β_ c d).hom) ≫ tensorμ b a d c := by
      simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding b c, tensorHom_def]
    have k {a b : C} (u : a ⟶ 𝟙_ C) (v : b ⟶ 𝟙_ C) :
        (u ⊗ₘ v) ≫ (λ_ _).hom = (β_ a b).hom ≫ (v ⊗ₘ u) ≫ (λ_ _).hom := by
      rw [← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor, unitors_equal]
    change pairBy ((dualTensorIso X Y).hom ≫ _) = pairBy (_ ≫ (dualTensorIso Y X).hom)
    rw [pairBy_comp_map, pairBy_comp, pairBy_dualTensorIso_hom, pairBy_dualTensorIso_hom, k,
      reassoc_of% h, unop_hom_braiding, tensorHom_def', Category.assoc]
    exact MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _ |>.symm.trans (by simp)

end SatakeTheory
