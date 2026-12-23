/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ExternalPullback

/-!
# Inverse images of external products of classes

The classes of modules on two varieties have external products on the product of the varieties.
Inverse images along products of smooth maps respect them.

## Main definitions

* `SatakeTheory.externalClass`: the external product of two classes.
* `SatakeTheory.inverseImageClass`: the inverse image of a class.

## Main results

* `SatakeTheory.inverseImageClass_externalClass`
-/

universe w₁ w₂ w₃ w₄ w₅ w₆ t v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆ u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake TopologicalSpace Opposite
open ExtExternal (pairing)

noncomputable section

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [Linear k D] [HasExt.{w₃} D]
  {C₁' : Type u₄} [Category.{v₄} C₁'] [Abelian C₁'] [Linear k C₁']
  [HasExt.{w₄} C₁'] [EnoughInjectives C₁'] {C₂' : Type u₅} [Category.{v₅} C₂'] [Abelian C₂']
  [Linear k C₂'] [EnoughInjectives C₂']
  [HasExt.{w₅} C₂'] {D' : Type u₆} [Category.{v₆} D'] [Abelian D'] [Linear k D'] [HasExt.{w₆} D']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₁' ⥤ C₂' ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  {F : D ⥤ D'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  {G₂ : C₂ ⥤ C₂'} [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  (τ : B ⋙ (Functor.whiskeringRight C₂ D D').obj F ⟶
    G₁ ⋙ B' ⋙ (Functor.whiskeringLeft C₂ C₂' D').obj G₂)

/-- **Images of external products of classes** of objects `O₁` and `O₂` are external products of
images, when the comparison respects the maps `φ` from a unit. -/
theorem comp_pairing_comparison {O₁ M : C₁} {O₂ N : C₂} {O : D} {O₁' : C₁'} {O₂' : C₂'} {O' : D'}
    {φ : O ⟶ (B.obj O₁).obj O₂} {φ' : O' ⟶ (B'.obj O₁').obj O₂'} {ε : O' ⟶ F.obj O}
    {ε₁ : O₁' ⟶ G₁.obj O₁} {ε₂ : O₂' ⟶ G₂.obj O₂}
    (hφ : ε ≫ F.map φ ≫ (τ.app O₁).app O₂ = φ' ≫ (B'.map ε₁).app O₂' ≫ (B'.obj _).map ε₂)
    {p q n : ℕ} (h : p + q = n) (x : Ext.{w₁} O₁ M p) (y : Ext.{w₂} O₂ N q) :
    ((Ext.mk₀ ε).comp (((Ext.mk₀ φ).comp (pairing (k := k) B h x y) (zero_add n)).mapExactFunctor F)
        (zero_add n)).comp (Ext.mk₀ ((τ.app M).app N)) (add_zero n) =
      (Ext.mk₀ φ').comp (pairing (k := k) B' h
        ((Ext.mk₀ ε₁).comp (x.mapExactFunctor G₁) (zero_add p))
          ((Ext.mk₀ ε₂).comp (y.mapExactFunctor G₂) (zero_add q))) (zero_add n) := by
  have h₁ := ExtAction.product_compat B B' τ h x y
  rw [← pairing_apply (k := k), ← pairing_apply (k := k)] at h₁
  have h₂ : pairing (k := k) B' (zero_add 0) (Ext.mk₀ ε₁) (Ext.mk₀ ε₂) =
      Ext.mk₀ ((B'.map ε₁).app O₂' ≫ (B'.obj _).map ε₂) := by
    rw [pairing_apply, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    rfl
  rw [pairing_comp (k := k) B' h (zero_add p) (zero_add q) (zero_add 0) h, mul_zero, pow_zero,
    one_smul, h₂, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Ext.mk₀_comp_mk₀,
    ← hφ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega),
    Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega), h₁,
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Ext.mk₀_comp_mk₀, Category.assoc]

end ExtExternal

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod
  SheafOfModules.isGrothendieckAbelian preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] {X Y X' Y' : Over (Spec (CommRingCat.of k))}
variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The external product of two classes. -/
def externalClass {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {p q n : ℕ} (h : p + q = n)
    (x : Ext.{u} (structureModule X) M p) (y : Ext.{u} (structureModule Y) N q) :
    Ext.{u} (structureModule (X ⨯ Y)) (((externalProduct X Y).obj M).obj N) n :=
  (Ext.mk₀ (structureProductIso (X := X) (Y := Y)).hom).comp
    (pairing (k := k) (externalProduct X Y) h x y) (zero_add n)

variable [Smooth X'.hom] [Smooth Y'.hom] (f : X' ⟶ X) (g : Y' ⟶ Y) {F : X' ⨯ Y' ⟶ X ⨯ Y}
  (hf : prod.fst ≫ f = F ≫ prod.fst) (hg : prod.snd ≫ g = F ≫ prod.snd)

omit [Smooth Y.hom] [Smooth Y'.hom] in
/-- The inverse image of a class along a smooth map. -/
def inverseImageClass [Smooth f.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {n : ℕ}
    (x : Ext.{u} (structureModule X) M n) :
    Ext.{u} (structureModule X') ((modulePullback f).obj M) n :=
  (Ext.mk₀ (transferPullbackEvalIso f).inv).comp (x.mapExactFunctor (modulePullback f)) (zero_add n)

/-- A comparison with isomorphic factors, from the other side. -/
theorem inv_comp_eq_of_bifunctor {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    (B : C₁ ⥤ C₂ ⥤ D) {X X' : C₁} {Y Y' : C₂} (e₁ : X ≅ X') (e₂ : Y ≅ Y') {O O' : D} {e : O ≅ O'}
    {a : O ⟶ (B.obj X).obj Y} {φ : O' ⟶ (B.obj X').obj Y'}
    (h : a ≫ (B.map e₁.hom).app Y ≫ (B.obj X').map e₂.hom = e.hom ≫ φ) :
    e.inv ≫ a = φ ≫ (B.map e₁.inv).app Y' ≫ (B.obj X).map e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, ← NatTrans.naturality]
  simp [← Functor.map_comp]

/-- **Inverse images of external products of classes** are external products of inverse images. -/
theorem inverseImageClass_externalClass [Smooth f.left] [Smooth g.left] [Smooth F.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {p q n : ℕ} (h : p + q = n)
    (x : Ext.{u} (structureModule X) M p) (y : Ext.{u} (structureModule Y) N q) :
    (inverseImageClass F (externalClass h x y)).comp
        (Ext.mk₀ (externalPullbackHom f g hf hg M N)) (add_zero n) =
      externalClass h (inverseImageClass f x) (inverseImageClass g y) := by
  refine ExtExternal.comp_pairing_comparison (externalProduct X Y) (externalProduct X' Y')
    (externalPullback f g hf hg) ?_ h x y
  have h₁ := (Category.assoc _ _ _).trans (map_structureProductIso f g hf hg)
  have h₂ := inv_comp_eq_of_bifunctor (externalProduct X' Y') (transferPullbackEvalIso f)
    (transferPullbackEvalIso g) h₁
  exact h₂

end SatakeTheory

end
