/-
Functors linear over a monoidal functor: transport along natural isomorphisms, and composites
of module functors into the acting category with monoidal functors.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.DenseBimodule

/-!
# Functors linear over a monoidal functor, up to isomorphism

A functor `V : Y ⥤ M` between categories acted on by monoidal categories `X` and `W` is
linear over a monoidal functor `U : X ⥤ W` when it commutes with the actions through `U`
(`TensorCat.LeftLinearOver`). This file gives two sources of such structures:

* `TensorCat.LeftLinearOver.ofNatIso`: a functor isomorphic to a functor linear over `U` is
  linear over `U`;
* `TensorCat.LeftLinearOver.ofLeftLinear`: a functor `G : Y ⥤ X` to the acting category that
  commutes with the actions of `X`, followed by a monoidal functor `U : X ⥤ W`, is linear
  over `U`, the monoidal categories acting on themselves by their tensor products.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section NatIso

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]
  [MonoidalLeftAction X Y] [MonoidalLeftAction W M] {U : X ⥤ W} [U.Monoidal] {G G' : Y ⥤ M}

/-- A functor isomorphic to a functor that commutes with left actions through `U` commutes
with left actions through `U`. -/
def LeftLinearOver.ofNatIso (g : LeftLinearOver U G) (ι : G' ≅ G) : LeftLinearOver U G' where
  iso x y := ι.app (x ⊙ₗ y) ≪≫ g.iso x y ≪≫
    { hom := U.obj x ⊴ₗ ι.inv.app y
      inv := U.obj x ⊴ₗ ι.hom.app y
      hom_inv_id := by
        rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id_app,
          MonoidalLeftAction.actionHomRight_id]
      inv_hom_id := by
        rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_app,
          MonoidalLeftAction.actionHomRight_id] }
  naturality_left f y := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [ι.hom.naturality_assoc, reassoc_of% (g.naturality_left f y),
      MonoidalLeftAction.action_exchange]
  naturality_right x _ _ h := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [ι.hom.naturality_assoc, reassoc_of% (g.naturality_right x h),
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      ι.inv.naturality]
  associativity x x' y := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [MonoidalLeftAction.action_exchange_assoc, leftActionAssoc_naturality₃,
      reassoc_of% (g.associativity x x' y), ι.hom.naturality_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc (U.obj x) (ι.inv.app (x' ⊙ₗ y)),
      Iso.inv_hom_id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  unitality y := by
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
    rw [MonoidalLeftAction.action_exchange_assoc, leftActionUnit_naturality,
      reassoc_of% (g.unitality y), ← ι.hom.naturality_assoc, Iso.hom_inv_id_app,
      Category.comp_id]

end NatIso

section LeftLinear

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction X Y]

/-- A functor `G : Y ⥤ X` to the acting monoidal category that commutes with the actions of
`X`, followed by a monoidal functor `U : X ⥤ W`, commutes with the actions through `U`, the
monoidal categories `X` and `W` acting on themselves by their tensor products:
`U (G (x ⊙ₗ y)) ≅ U (x ⊗ G y) ≅ U x ⊗ U (G y)`. -/
def LeftLinearOver.ofLeftLinear (U : X ⥤ W) [U.Monoidal] (G : Y ⥤ X) [G.LeftLinear X] :
    LeftLinearOver U (G ⋙ U) where
  iso x y := U.mapIso (Functor.LeftLinear.μₗIso G x y).symm ≪≫
    (Functor.Monoidal.μIso U x (G.obj y)).symm
  naturality_left {x x'} f y := by
    change U.map (G.map (f ⊵ₗ y)) ≫ U.map (δₗ G x' y) ≫ δ U x' (G.obj y) =
      (U.map (δₗ G x y) ≫ δ U x (G.obj y)) ≫ U.map f ▷ U.obj (G.obj y)
    rw [← U.map_comp_assoc, δₗ_naturality_left, U.map_comp_assoc, Category.assoc,
      δ_natural_left]
    rfl
  naturality_right x {y y'} h := by
    change U.map (G.map (x ⊴ₗ h)) ≫ U.map (δₗ G x y') ≫ δ U x (G.obj y') =
      (U.map (δₗ G x y) ≫ δ U x (G.obj y)) ≫ U.obj x ◁ U.map (G.map h)
    rw [← U.map_comp_assoc, δₗ_naturality_right, U.map_comp_assoc, Category.assoc,
      δ_natural_right]
    rfl
  associativity x x' y := by
    have h₁ : δₗ G (x ⊗ x') y ≫ (α_ x x' (G.obj y)).hom =
        G.map (αₗ x x' y).hom ≫ δₗ G x (x' ⊙ₗ y) ≫ x ◁ δₗ G x' y := δₗ_associativity G x x' y
    have h₂ : U.map (x ◁ δₗ G x' y) ≫ δ U x (x' ⊗ G.obj y) =
        δ U x (G.obj (x' ⊙ₗ y)) ≫ U.obj x ◁ U.map (δₗ G x' y) :=
      (δ_natural_right U x (δₗ G x' y)).symm
    change (U.map (δₗ G (x ⊗ x') y) ≫ δ U (x ⊗ x') (G.obj y)) ≫
        δ U x x' ▷ U.obj (G.obj y) ≫ (α_ (U.obj x) (U.obj x') (U.obj (G.obj y))).hom =
      U.map (G.map (αₗ x x' y).hom) ≫ (U.map (δₗ G x (x' ⊙ₗ y)) ≫ δ U x (G.obj (x' ⊙ₗ y))) ≫
        U.obj x ◁ (U.map (δₗ G x' y) ≫ δ U x' (G.obj y))
    rw [Category.assoc, Functor.OplaxMonoidal.associativity, ← U.map_comp_assoc, h₁,
      U.map_comp_assoc, U.map_comp_assoc, reassoc_of% h₂, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  unitality y := by
    have h₁ : δₗ G (𝟙_ X) y ≫ (λ_ (G.obj y)).hom = G.map (λₗ y).hom := δₗ_unitality_hom G y
    change (U.map (δₗ G (𝟙_ X) y) ≫ δ U (𝟙_ X) (G.obj y)) ≫ η U ▷ U.obj (G.obj y) ≫
      (λ_ (U.obj (G.obj y))).hom = U.map (G.map (λₗ y).hom)
    rw [Category.assoc, Functor.OplaxMonoidal.left_unitality_hom, ← U.map_comp, h₁]

end LeftLinear

end TensorCat
