/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GysinExternal
import Canon.Lemmas.SatakeTheory.PairData.FamilyReading

/-!
# Annihilators of Gysin classes of products

A class that annihilates the external products of the Gysin classes along a closed immersion
`s : E ⟶ T` with all classes on `Y` annihilates the Gysin classes along `s × id : E × Y ⟶ T × Y` of
external products.

## Main results

* `SatakeTheory.Internal.annihilates_gysin_product`
-/

universe w t v u d

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSatake DerivedCategory ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

universe t' w' v₁ v₂ v' u₁ u₂ u'

variable (k : Type t') [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w'} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w'} C₂]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w'} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- The product of two families of classes. -/
theorem productClasses_apply (X X' : C₁) (Y Y' : C₂) (a : ∀ n, Ext.{w'} X X' n)
    (b : ∀ n, Ext.{w'} Y Y' n) : productClasses k B X X' Y Y' a b =
      gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b) := rfl

end LanglandsSatake

namespace SatakeTheory

section Source

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{d} C]
  {O M N : C} {K : DerivedCategory C} {a : ℕ} {t : (singleFunctor C 0).obj O ⟶ K}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)} {z : ∀ n, Ext.{w} O M n}

/-- A class that annihilates a family of classes annihilates it followed by a map. -/
theorem Annihilates.gradedPost (h : Annihilates t y z) (φ : M ⟶ N) :
    Annihilates t y (gradedPost z φ) := fun n => by
  have h₁ := (h n).comp (Ext.mk₀ φ).hom (l := (n : ℤ)) (n := ((n + a : ℕ) : ℤ)) (by simp) (by simp)
  rwa [ShiftedHom.zero_comp, ← Ext.comp_hom _ _ (add_zero n)] at h₁

end Source

section Product

universe t' w' v₁ v₂ v' u₁ u₂ u'

variable {k : Type t'} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w'} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w'} C₂] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]
  [HasExt.{w'} D] [HasDerivedCategory.{d} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X M : C₁} {O Q L : C₂} {A N : D} {K : DerivedCategory D} {a : ℕ}
  {t : (singleFunctor D 0).obj A ⟶ K} {y : ShiftedHom ((singleFunctor D 0).obj A) K (a : ℤ)}

/-- A class that annihilates the products with `w` annihilates the image of such a product. -/
theorem annihilates_of_eq_product (e : A ⟶ (B.obj X).obj Q) {w : ∀ n, Ext.{w'} X M n}
    (h : ∀ v : ∀ n, Ext.{w'} Q L n, Annihilates t y (gradedPre e (gradedComp
      (gradedMap (B.flip.obj Q) w) (gradedMap (B.obj M) v))))
    (f : Q ⟶ O) {v : ∀ n, Ext.{w'} O L n} {G : ∀ n, Ext.{w'} A N n}
    (hG : ∃ φ, G =
      gradedPost (gradedPre (e ≫ (B.obj X).map f) (productClasses k B X M O L w v)) φ) :
    Annihilates t y G := by
  obtain ⟨φ, rfl⟩ := hG
  have h₁ := h (gradedPre f v)
  rw [← productClasses_apply k, productClasses_gradedPre, gradedPre_gradedPre] at h₁
  exact h₁.gradedPost φ

end Product

attribute [local instance] SheafOfModules.hasExt smooth_prodVariety quasiCompact_prodVariety
  HasDerivedCategory.standard SheafOfModules.isGrothendieckAbelian

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {E T Y : Over (Spec (CommRingCat.of k))} (s : E ⟶ T) [IsClosedImmersion s.left]
  [Smooth E.hom] [Smooth T.hom] [Smooth Y.hom] [Smooth (E ⨯ Y).hom] [Smooth (T ⨯ Y).hom]
  [PreservesFiniteLimits (pushforwardDModule s)] [PreservesFiniteColimits (pushforwardDModule s)]
  [PreservesFiniteLimits (pushforwardDModule (prod.map s (𝟙 Y)))]
  [PreservesFiniteColimits (pushforwardDModule (prod.map s (𝟙 Y)))]
  {Γs : ∀ c, Ext.{u} (structureModule T) ((pushforwardDModule s).obj (structureModule E)) c}
  {Γ : ∀ c, Ext.{u} (structureModule (T ⨯ Y))
    ((pushforwardDModule (prod.map s (𝟙 Y))).obj (structureModule (E ⨯ Y))) c}
  {M : SheafOfModules.{u} (differentialOperatorSheaf E)}
  {Q B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (T ⨯ Y)))} {a : ℕ}
  {t : (singleFunctor _ 0).obj (structureModule (T ⨯ Y)) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (T ⨯ Y))) K (a : ℤ)}

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1600000 in
-- the instances of the classes on products are found again at each step
/-- **A class that annihilates the products with Gysin classes** along a closed immersion
annihilates the Gysin classes of products. -/
theorem Internal.annihilates_gysin_product (hE : smoothSeparated k E) (hT : smoothSeparated k T)
    (hY : smoothSeparated k Y) (hs : HasFibreDegrees s Γs)
    (hΓs : ∀ a : ∀ c, Ext.{u} (structureModule T)
        ((pushforwardDModule s).obj (structureModule E)) c,
      ∃ x, gradedComp Γs (gradedMap (pushforwardDModule s) x) = a)
    (hΓ : HasFibreDegrees (prod.map s (𝟙 Y)) Γ)
    (eP : structureModule (E ⨯ Y) ⟶
      ((externalProduct E Y).obj (structureModule E)).obj (structureModule Y))
    [IsIso eP] (hM : IsHolonomicDModule M) (hB : IsHolonomicDModule B)
    (eY : structureModule Y ≅ Q)
    (e : structureModule (T ⨯ Y) ≅ ((externalProduct T Y).obj (structureModule T)).obj Q)
    {x : ∀ n, Ext.{u} (structureModule E) M n}
    (h : ∀ v : ∀ n, Ext.{u} Q B n, Annihilates t y (gradedPre e.hom (gradedComp
      (gradedMap ((externalProduct T Y).flip.obj Q)
        (gradedComp Γs (gradedMap (pushforwardDModule s) x)))
      (gradedMap ((externalProduct T Y).obj ((pushforwardDModule s).obj M)) v))))
    (v : ∀ n, Ext.{u} (structureModule Y) B n) :
    Annihilates t y (gradedComp Γ (gradedMap (pushforwardDModule (prod.map s (𝟙 Y)))
      (gradedPre eP (gradedComp (gradedMap ((externalProduct E Y).flip.obj (structureModule Y)) x)
        (gradedMap ((externalProduct E Y).obj M) v))))) := by
  obtain ⟨E, rfl⟩ : ∃ E' : SmoothVariety k, E'.obj = E := ⟨⟨E, hE⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T' : SmoothVariety k, T'.obj = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : SmoothVariety k, Y'.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i : E ⟶ T, i.hom = s := ⟨ObjectProperty.homMk s, rfl⟩
  have : IsClosedImmersion (toSchemeHom i) := ‹IsClosedImmersion i.hom.left›
  have X := exists_gysin_product_eq i hs hΓs hΓ eP
    (e.hom ≫ ((externalProduct T.obj Y.obj).obj (structureModule T.obj)).map eY.inv) hM hB x v
  rw [productClasses_apply k] at X
  exact annihilates_of_eq_product (externalProduct T.obj Y.obj) e.hom h eY.inv X

end SatakeTheory

end
