/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.ClassChange
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreCup

/-!
# Restrictions to a fibre do not depend on the identification of the constant sheaves

The class of a fibre in a family begins with an identification of the constant sheaf of the family
with the inverse image of that of the fibre. When the endomorphisms of the constant sheaf come from
natural endomorphisms of the identity, as those of a structure module do, the restriction of classes
to the fibre is the same for all identifications.

## Main results

* `SatakeTheory.isFibreClass_of_isIso`
-/

universe w v v₀ u u₀ d d₀

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory

noncomputable section

namespace SatakeTheory

section Change

variable {D D₀ : Type*} [Category* D] [HasShift D ℤ] [Category* D₀] [HasShift D₀ ℤ] {J : D₀ ⥤ D}
  [J.CommShift ℤ] {O K : D} {O₀ K₀ : D₀} {t : O ⟶ K} {t₀ : O₀ ⟶ K₀} {a e : ℤ}
  {γ : ShiftedHom O (J.obj O₀) e} {y : ShiftedHom O K a} {y₀ : ShiftedHom O₀ K₀ a}

/-- The class of a fibre may be changed by an automorphism of the source that acts on the constant
sheaf and commutes with the class. -/
theorem IsFibreClass.precomp (H : IsFibreClass J γ t t₀ y y₀) {φ : O ⟶ O} {T : K ⟶ K}
    (h : φ ≫ t = t ≫ T) (h' : φ ≫ y = y ≫ T⟦a⟧' ) : IsFibreClass J (φ ≫ γ) t t₀ y y₀ := by
  obtain ⟨r, hr, hy⟩ := H
  refine ⟨T ≫ r, ?_, ?_⟩
  · rw [← Category.assoc, ← h, Category.assoc, hr, Category.assoc]
  · simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc] at hy ⊢
    rw [← reassoc_of% h', hy]

end Change

section Identification

variable {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [HasDerivedCategory.{d₀} C₀]
  {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{d} C]
  {G : C₀ ⥤ C} {G' : C ⥤ C} [(G ⋙ G').Additive] [PreservesFiniteLimits (G ⋙ G')]
  [PreservesFiniteColimits (G ⋙ G')] {n : ℕ} (c : ∀ R, Ext.{w} R (G'.obj R) n) {O : C} {O₀ : C₀}
  (hO : ∀ φ : O ⟶ O, ∃ θ : 𝟭 C ⟶ 𝟭 C, θ.app O = φ) {K : DerivedCategory C} {K₀ : DerivedCategory C₀}
  {t : (singleFunctor C 0).obj O ⟶ K} {t₀ : (singleFunctor C₀ 0).obj O₀ ⟶ K₀} {a : ℤ}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K a}
  {y₀ : ShiftedHom ((singleFunctor C₀ 0).obj O₀) K₀ a}

include hO in
/-- **Restriction to a fibre is the same for all identifications** of the constant sheaf with the
inverse image of that of the fibre. -/
theorem isFibreClass_of_isIso {r₀ r : O ⟶ G.obj O₀} [IsIso r₀]
    (H : IsFibreClass (G ⋙ G').mapDerivedCategory
      (derivedClass (G ⋙ G') ((Ext.mk₀ r₀).comp (c _) (zero_add n))) t t₀ y y₀) :
    IsFibreClass (G ⋙ G').mapDerivedCategory
      (derivedClass (G ⋙ G') ((Ext.mk₀ r).comp (c _) (zero_add n))) t t₀ y y₀ := by
  obtain ⟨θ, hθ⟩ := hO (r ≫ inv r₀)
  obtain ⟨T, hT, hT'⟩ := DerivedCategory.exists_natTrans θ
  have hφ : T.app ((singleFunctor C 0).obj O) = (singleFunctor C 0).map (r ≫ inv r₀) := by
    rw [hT, hθ]
  have h := H.precomp (φ := (singleFunctor C 0).map (r ≫ inv r₀)) (T := T.app K)
    (by rw [← hφ]; exact (T.naturality t).symm)
    (by rw [← hφ, ← hT']; exact (T.naturality y).symm)
  have h₁ : (Ext.mk₀ r).comp (c _) (zero_add n) =
      (Ext.mk₀ (r ≫ inv r₀)).comp ((Ext.mk₀ r₀).comp (c _) (zero_add n)) (zero_add n) := by
    rw [Ext.mk₀_comp_mk₀_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rwa [h₁, ← comp_derivedClass, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

end Identification

end SatakeTheory

end
