/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Cup

/-!
# Annihilators of classes on a fibre

A class `y` on a closed subset annihilates a family of classes when its cup products with them are
zero. If `y` restricts to `y₀` on a fibre, then `y₀` annihilates the restrictions of the families
which `y` annihilates, and `y` annihilates the families whose restrictions `y₀` annihilates if
restriction is injective on them. The same holds for products of families with those of a second
factor.

## Main definitions

* `SatakeTheory.Annihilates`
* `SatakeTheory.derivedClass`: a class with values in a direct image, in the derived category.

## Main results

* `SatakeTheory.annihilates_of_fibreRestrict`, `SatakeTheory.Annihilates.fibreRestrict`
* `SatakeTheory.annihilates_product_of_fibre`, `SatakeTheory.annihilates_fibre_of_product`
-/

universe w t v₀ v v₂ v₀' v' u₀ u u₂ u₀' u' d₀ d

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory LanglandsSatake
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [HasExt.{w} C₀] [HasDerivedCategory.{d₀} C₀]
  {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{d} C]

section Annihilates

variable {O M : C} {K : DerivedCategory C} {a : ℕ}

/-- The class `y` on a closed subset with constant sheaf `t` annihilates a family `z` of classes:
the cup products are zero. -/
def Annihilates (t : (singleFunctor C 0).obj O ⟶ K)
    (y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)) (z : ∀ n, Ext.{w} O M n) : Prop :=
  ∀ n : ℕ, IsClassCup t y (z n).hom 0 (Nat.cast_add n a).symm

end Annihilates

section Fibre

variable (j : C₀ ⥤ C) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]

/-- A class with values in a direct image, as a map to the derived direct image. -/
def derivedClass {M : C} {N : C₀} {c : ℕ} (e : Ext.{w} M (j.obj N) c) :
    ShiftedHom ((singleFunctor C 0).obj M)
      (j.mapDerivedCategory.obj ((singleFunctor C₀ 0).obj N)) (c : ℤ) :=
  e.hom ≫ ((j.mapDerivedCategorySingleFunctor 0).inv.app N)⟦(c : ℤ)⟧'

omit [HasExt.{w} C₀] in
/-- Every map is the derived form of one class. -/
theorem bijective_derivedClass (M : C) (N : C₀) (c : ℕ) :
    Function.Bijective (derivedClass j : Ext.{w} M (j.obj N) c → _) :=
  ((shiftFunctor _ (c : ℤ)).mapIso
    ((j.mapDerivedCategorySingleFunctor 0).symm.app N)).homToEquiv.bijective.comp
      Ext.homEquiv.bijective

omit [HasExt.{w} C₀] in
/-- The derived form of a composite. -/
theorem comp_derivedClass {M' M : C} {N : C₀} {n c m : ℕ} (x : Ext.{w} M' M n)
    (e : Ext.{w} M (j.obj N) c) (h : n + c = m) :
    x.hom.comp (derivedClass j e) (by rw [← h]; push_cast; ring) = derivedClass j (x.comp e h) := by
  rw [derivedClass, derivedClass, ← ShiftedHom.comp_mk₀ e.hom 0 rfl, ← ShiftedHom.comp_mk₀ _ 0 rfl,
    Ext.comp_hom]
  exact (ShiftedHom.comp_assoc _ _ _ _ _ (by rw [← h]; push_cast; ring)).symm

/-- The derived form of a Gysin class is the composite of the class of the fibre with an image. -/
theorem derivedClass_gysinClass {O : C} {O₀ N : C₀} {c n m : ℕ} (γ : Ext.{w} O (j.obj O₀) c)
    (h : c + n = m) (y : Ext.{w} O₀ N n) :
    derivedClass j (gysinClass j γ h y) =
      (derivedClass j γ).comp (y.hom.map j.mapDerivedCategory) (by rw [← h]; push_cast; ring) := by
  subst h
  rw [derivedClass, derivedClass, gysinClass, Ext.comp_hom, Ext.mapExactFunctor_hom]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← (shiftFunctorAdd' (DerivedCategory C) (n : ℤ) c (c + n : ℕ) _).inv.naturality]
  have h : (shiftFunctor (DerivedCategory C) (n : ℤ)).map
      ((j.mapDerivedCategorySingleFunctor 0).hom.app N) ≫ (shiftFunctor (DerivedCategory C)
        (n : ℤ)).map ((j.mapDerivedCategorySingleFunctor 0).inv.app N) =
      𝟙 ((j.mapDerivedCategory.obj ((singleFunctor C₀ 0).obj N))⟦(n : ℤ)⟧) := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact CategoryTheory.Functor.map_id _ _
  simp only [Functor.comp_map, ← Functor.map_comp_assoc, h, Category.comp_id]

section

variable {j} (k : Type t) [Field k] [Linear k C₀] [Linear k C] [j.Linear k] {O M : C} {O₀ M₀ : C₀}
  {c a : ℕ} {γ : Ext.{w} O (j.obj O₀) c} {K : DerivedCategory C} {K₀ : DerivedCategory C₀}
  {t : (singleFunctor C 0).obj O ⟶ K} {t₀ : (singleFunctor C₀ 0).obj O₀ ⟶ K₀}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)}
  {y₀ : ShiftedHom ((singleFunctor C₀ 0).obj O₀) K₀ (a : ℤ)}
  (hy : IsFibreClass j.mapDerivedCategory (derivedClass j γ) t t₀ y y₀)
  (hγ : ∀ n, Function.Bijective (gysinClass j γ (N := M₀) (m := n) rfl))
  (e : Ext.{w} M (j.obj M₀) c)
  (ht : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    (j.mapDerivedCategory.obj ((singleFunctor C₀ 0).obj M₀)) i => t ≫ g)
  {z : ∀ n, Ext.{w} O M n}

include hy ht in
/-- A class whose restriction to a fibre annihilates the restriction of a family annihilates the
family, when the classes of the module restrict injectively. -/
theorem annihilates_of_fibreRestrict
    (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K ((singleFunctor C 0).obj M) i => t ≫ g)
    (he : ∀ n, Function.Injective fun x : Ext.{w} O M n => x.comp e (add_comm n c))
    (h : Annihilates t₀ y₀ (fibreRestrict k j hγ e z)) : Annihilates t y z := fun n => by
  obtain ⟨g, hg⟩ := hM n (z n).hom
  obtain ⟨x, hx⟩ := Ext.homEquiv.surjective (y.comp g (Nat.cast_add n a).symm)
  have H : IsClassCup t y (z n).hom x.hom (Nat.cast_add n a).symm := ⟨g, hg, hx.symm⟩
  have h₁ := H.comp_eq (h n) hy (l := ((c + n : ℕ) : ℤ)) (m := ((c + (n + a) : ℕ) : ℤ))
    (hl := by push_cast; ring) (x := derivedClass j e) (by push_cast; ring)
    (by rw [comp_derivedClass j (z n) e (add_comm n c), ← gysinClass_fibreRestrict k j hγ e z n,
      derivedClass_gysinClass]) (ht _)
  rw [comp_derivedClass j x e (add_comm (n + a) c), ShiftedHom.map_zero, ShiftedHom.comp_zero] at h₁
  obtain rfl : x = 0 := he (n + a) (((bijective_derivedClass j _ _ _).1 (h₁.trans (by
    rw [derivedClass, Ext.zero_hom, zero_comp]))).trans (Ext.zero_comp _ _ _ _ _).symm)
  rwa [Ext.zero_hom] at H

include hy ht in
/-- **The restriction of a class annihilates the restrictions** of the families which the class
annihilates. -/
theorem Annihilates.fibreRestrict
    (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K₀ ((singleFunctor C₀ 0).obj M₀) i =>
      t₀ ≫ g)
    (h : Annihilates t y z) : Annihilates t₀ y₀ (fibreRestrict k j hγ e z) := fun n => by
  obtain ⟨g, hg⟩ := hM n (LanglandsSatake.fibreRestrict k j hγ e z n).hom
  obtain ⟨x, hx⟩ := Ext.homEquiv.surjective (y₀.comp g (Nat.cast_add n a).symm)
  have H : IsClassCup t₀ y₀ (LanglandsSatake.fibreRestrict k j hγ e z n).hom x.hom
    (Nat.cast_add n a).symm := ⟨g, hg, hx.symm⟩
  have h₁ := (h n).comp_eq H hy (l := ((c + n : ℕ) : ℤ)) (m := ((c + (n + a) : ℕ) : ℤ))
    (hl := by push_cast; ring) (x := derivedClass j e) (by push_cast; ring)
    (by rw [comp_derivedClass j (z n) e (add_comm n c), ← gysinClass_fibreRestrict k j hγ e z n,
      derivedClass_gysinClass]) (ht _)
  rw [ShiftedHom.zero_comp, ← derivedClass_gysinClass j γ rfl x] at h₁
  obtain rfl : x = 0 := (hγ (n + a)).1 (((bijective_derivedClass j _ _ _).1 (h₁.symm.trans (by
    rw [derivedClass, Ext.zero_hom, zero_comp]))).trans (by
      rw [gysinClass, Ext.mapExactFunctor_zero, Ext.comp_zero]))
  rwa [Ext.zero_hom] at H

end

end Fibre

section Product

variable {k : Type t} [Field k] {C₁ : Type u} [Category.{v} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₀} [Category.{v₀} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] [EnoughInjectives C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D] [HasDerivedCategory.{d} D]
  {D₀ : Type u₀'} [Category.{v₀'} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  [HasDerivedCategory.{d₀} D₀]
  {B : C₁ ⥤ C₂ ⥤ D} [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  {X X' : C₁} {X₀ X₀' : C₁₀} {F : FactorFibre.{t, w} k X X' X₀ X₀'} {Y Y' : C₂}
  (P : ProductFibre.{t, w} k B B₀ F Y Y') {a : ℕ} {K : DerivedCategory D} {K₀ : DerivedCategory D₀}
  {t : (singleFunctor D 0).obj ((B.obj X).obj Y) ⟶ K}
  {t₀ : (singleFunctor D₀ 0).obj ((B₀.obj X₀).obj Y) ⟶ K₀}
  {y : ShiftedHom ((singleFunctor D 0).obj ((B.obj X).obj Y)) K (a : ℤ)}
  {y₀ : ShiftedHom ((singleFunctor D₀ 0).obj ((B₀.obj X₀).obj Y)) K₀ (a : ℤ)}

/-- The class of the fibre in a family of pairs. -/
def productFibreClass : ShiftedHom ((singleFunctor D 0).obj ((B.obj X).obj Y))
    (P.push.mapDerivedCategory.obj ((singleFunctor D₀ 0).obj ((B₀.obj X₀).obj Y))) ((1 : ℕ) : ℤ) :=
  derivedClass P.push ((F.γ.mapExactFunctor (B.flip.obj Y)).comp
    (Ext.mk₀ ((P.exchange.app X₀).app Y)) (add_zero 1))

variable (hy : IsFibreClass P.push.mapDerivedCategory (productFibreClass P) t t₀ y y₀)
  (ht : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    (P.push.mapDerivedCategory.obj ((singleFunctor D₀ 0).obj ((B₀.obj X₀').obj Y'))) i => t ≫ g)

include hy ht in
/-- A class on a family of pairs annihilates the products of a family of classes whose restriction
to the fibre has products that the restriction of the class annihilates. -/
theorem annihilates_product_of_fibre
    (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K
      ((singleFunctor D 0).obj ((B.obj X').obj Y')) i => t ≫ g)
    (he : ∀ n, Function.Injective fun x : Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n =>
      x.comp (P.cls Y') (add_comm n 1)) {ξ : ∀ n, Ext.{w} X X' n}
    (h : ∀ v, Annihilates t₀ y₀ (productClasses k B₀ X₀ X₀' Y Y' (F.restrict ξ) v))
    (v : ∀ n, Ext.{w} Y Y' n) : Annihilates t y (productClasses k B X X' Y Y' ξ v) := by
  refine annihilates_of_fibreRestrict k hy P.gysin_bijective (P.cls Y') ht hM he ?_
  have h₁ := LinearMap.congr_fun P.restrict_comp_productClasses (ξ ⊗ₜ v)
  simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul] at h₁
  exact h₁ ▸ h _

include hy ht in
/-- The restriction to a fibre of a class on a family of pairs annihilates the products of the
restriction of a family of classes when the class annihilates the products of the family. -/
theorem annihilates_fibre_of_product
    (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K₀
      ((singleFunctor D₀ 0).obj ((B₀.obj X₀').obj Y')) i => t₀ ≫ g) {ξ : ∀ n, Ext.{w} X X' n}
    (h : ∀ v, Annihilates t y (productClasses k B X X' Y Y' ξ v)) (v : ∀ n, Ext.{w} Y Y' n) :
    Annihilates t₀ y₀ (productClasses k B₀ X₀ X₀' Y Y' (F.restrict ξ) v) := by
  obtain ⟨v, rfl⟩ := (signedClasses k Y Y').surjective v
  have h₁ := LinearMap.congr_fun P.restrict_comp_productClasses (ξ ⊗ₜ v)
  simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul] at h₁
  exact h₁ ▸ (h v).fibreRestrict k hy P.gysin_bijective (P.cls Y') ht hM

end Product

end SatakeTheory

end
