/-
Functors linear over monoidal functors for right actions, transported along isomorphisms.
-/
import Canon.Lemmas.TensorCat.Dual.DenseBimoduleFunctor
import Canon.Lemmas.TensorCat.Dual.LinearOverNatIso

/-!
# Functors linear over monoidal functors, up to isomorphism: right actions and bimodules
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section Left

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]
  [MonoidalLeftAction X Y] [MonoidalLeftAction W M] {U : X ⥤ W} [U.Monoidal] {G G' : Y ⥤ M}

/-- The isomorphism of functors carries the transported comparison to the given one. -/
theorem LeftLinearOver.ofNatIso_iso_hom_comp (g : LeftLinearOver U G) (ι : G' ≅ G) (x : X) (y : Y) :
    ((g.ofNatIso ι).iso x y).hom ≫ U.obj x ⊴ₗ ι.hom.app y =
      ι.hom.app (x ⊙ₗ y) ≫ (g.iso x y).hom := by
  simp [ofNatIso, ← MonoidalLeftAction.actionHomRight_comp]

end Left

section Right

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]
  [MonoidalRightAction X Y] [MonoidalRightAction W M] {U : X ⥤ W} [U.Monoidal] {G G' : Y ⥤ M}

/-- A functor isomorphic to a functor that commutes with right actions through `U` commutes
with right actions through `U`. -/
def RightLinearOver.ofNatIso (g : RightLinearOver U G) (ι : G' ≅ G) : RightLinearOver U G' where
  iso y x := ι.app (y ⊙ᵣ x) ≪≫ g.iso y x ≪≫
    { hom := ι.inv.app y ⊵ᵣ U.obj x
      inv := ι.hom.app y ⊵ᵣ U.obj x
      hom_inv_id := by
        rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id_app,
          MonoidalRightAction.id_actionHomLeft]
      inv_hom_id := by
        rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_app,
          MonoidalRightAction.id_actionHomLeft] }
  naturality_left h x := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [ι.hom.naturality_assoc, reassoc_of% (g.naturality_left h x),
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      ι.inv.naturality]
  naturality_right y _ _ f := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [ι.hom.naturality_assoc, reassoc_of% (g.naturality_right y f),
      ← MonoidalRightAction.action_exchange]
  associativity y x x' := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← MonoidalRightAction.action_exchange_assoc, rightActionAssoc_naturality₃,
      reassoc_of% (g.associativity y x x'), ι.hom.naturality_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc (ι.inv.app (y ⊙ᵣ x)),
      Iso.inv_hom_id_app, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  unitality y := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [← MonoidalRightAction.action_exchange_assoc, rightActionUnit_naturality,
      reassoc_of% (g.unitality y), ← ι.hom.naturality_assoc, Iso.hom_inv_id_app,
      Category.comp_id]

/-- The isomorphism of functors carries the transported comparison to the given one. -/
theorem RightLinearOver.ofNatIso_iso_hom_comp (g : RightLinearOver U G) (ι : G' ≅ G) (y : Y)
    (x : X) : ((g.ofNatIso ι).iso y x).hom ≫ ι.hom.app y ⊵ᵣ U.obj x =
      ι.hom.app (y ⊙ᵣ x) ≫ (g.iso y x).hom := by
  simp [ofNatIso, ← MonoidalRightAction.comp_actionHomLeft]

end Right

section Bimodule

variable {A A' X W Z P : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Category.{v₁} A']
  [MonoidalCategory A'] [Category.{v₁} X] [MonoidalCategory X] [Category.{v₁} W]
  [MonoidalCategory W] [Category.{v₁} Z] [Category.{v₁} P] [MonoidalLeftAction A Z]
  [MonoidalRightAction X Z] [BimoduleCategory A X Z] [MonoidalLeftAction A' P]
  [MonoidalRightAction W P] [BimoduleCategory A' W P] {U₁ : A ⥤ A'} [U₁.Monoidal]
  {U₂ : X ⥤ W} [U₂.Monoidal] {F F' : Z ⥤ P} {l : LeftLinearOver U₁ F} {r : RightLinearOver U₂ F}

/-- The structures on an isomorphic functor are compatible when the given ones are. -/
theorem IsBilinearOver.ofNatIso (h : IsBilinearOver l r) (ι : F' ≅ F) :
    IsBilinearOver (l.ofNatIso ι) (r.ofNatIso ι) := fun a z x => by
  simp only [LeftLinearOver.ofNatIso, RightLinearOver.ofNatIso, Iso.trans_hom, Iso.app_hom,
    Category.assoc, MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  rw [middleAssoc_naturality₂, ← MonoidalRightAction.comp_actionHomLeft_assoc (ι.inv.app _),
    ← MonoidalLeftAction.actionHomRight_comp_assoc (U₁.obj a) (ι.inv.app _), ι.inv_hom_id_app,
    ι.inv_hom_id_app, MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
    Category.id_comp, Category.id_comp, ι.hom.naturality_assoc, reassoc_of% (h a z x)]

end Bimodule

end TensorCat
