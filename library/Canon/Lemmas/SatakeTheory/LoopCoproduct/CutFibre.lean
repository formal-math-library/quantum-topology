/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSliceData
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CentralFibre

/-!
# Annihilators on a family of pairs and on its fibres

A family of pairs of objects over the line has a fibre at each of its points, cut out by a function.
A class on the family whose restriction to one fibre annihilates the products of classes there
annihilates their extensions to the family, so its restriction to any other fibre annihilates the
restrictions of these.

## Main results

* `SatakeTheory.annihilates_family_of_fibre`
* `SatakeTheory.annihilates_fibre_of_family`
-/

universe w t v v' u u' d

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory LanglandsSatake
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

section Equality

variable {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasDerivedCategory C₀]
  {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  {j j' : C₀ ⥤ C} [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j'] {O : C} {O₀ : C₀} {c : ℕ}
  {γ : Ext.{w} O (j.obj O₀) c} {γ' : Ext.{w} O (j'.obj O₀) c} {K : DerivedCategory C}
  {K₀ : DerivedCategory C₀} {t : (singleFunctor C 0).obj O ⟶ K}
  {t₀ : (singleFunctor C₀ 0).obj O₀ ⟶ K₀} {a : ℤ}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K a}
  {y₀ : ShiftedHom ((singleFunctor C₀ 0).obj O₀) K₀ a}

/-- Restrictions to a fibre for equal direct images. -/
theorem isFibreClass_of_heq (h : j = j') (hγ : HEq γ γ')
    (H : IsFibreClass j'.mapDerivedCategory (derivedClass j' γ') t t₀ y y₀) :
    IsFibreClass j.mapDerivedCategory (derivedClass j γ) t t₀ y y₀ := by
  subst h
  cases hγ
  exact H

omit [HasExt.{w} C] in
/-- Classes extend uniquely to values in equal direct images. -/
theorem injective_comp_of_eq (h : j = j') {N : DerivedCategory C₀} {i : ℤ}
    (H : Function.Injective fun g : ShiftedHom K (j'.mapDerivedCategory.obj N) i => t ≫ g) :
    Function.Injective fun g : ShiftedHom K (j.mapDerivedCategory.obj N) i => t ≫ g := by
  subst h
  exact H

end Equality

section CutFibre

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} [∀ P, HasExt.{w} (M P)]
  [∀ P, EnoughInjectives (M P)] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {T T' Y : V} [HasDerivedCategory.{d} (M ((E.tensor.obj T).obj Y))]
  [HasDerivedCategory.{d} (M ((E.tensor.obj T').obj Y))] {X X' : M T} {Z Z' : M T'}
  {F : FactorFibre.{t, w} k X X' Z Z'} {Q Q' : M Y}
  {G : M ((E.tensor.obj T').obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
  {G' : M ((E.tensor.obj T).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
  [(G ⋙ G').Additive] [PreservesFiniteLimits (G ⋙ G')] [PreservesFiniteColimits (G ⋙ G')]
  {c : ∀ R, Ext.{w} R (G'.obj R) 1}
  (hF : PairingWindows.HasCutFibre (E := E) F (Q := Q) (Q' := Q') (G := G) (G' := G') c) {a : ℕ}
  {K : DerivedCategory (M ((E.tensor.obj T).obj Y))}
  {K₀ : DerivedCategory (M ((E.tensor.obj T').obj Y))}
  {t : (singleFunctor _ 0).obj (((E.ext T Y).obj X).obj Q) ⟶ K}
  {t₀ : (singleFunctor _ 0).obj (((E.ext T' Y).obj Z).obj Q) ⟶ K₀}
  {y : ShiftedHom ((singleFunctor _ 0).obj (((E.ext T Y).obj X).obj Q)) K (a : ℤ)}
  {y₀ : ShiftedHom ((singleFunctor _ 0).obj (((E.ext T' Y).obj Z).obj Q)) K₀ (a : ℤ)}
  (hO : ∀ φ : ((E.ext T Y).obj X).obj Q ⟶ ((E.ext T Y).obj X).obj Q,
    ∃ θ : 𝟭 (M ((E.tensor.obj T).obj Y)) ⟶ 𝟭 _, θ.app (((E.ext T Y).obj X).obj Q) = φ)
  {r₀ : ((E.ext T Y).obj X).obj Q ⟶ G.obj (((E.ext T' Y).obj Z).obj Q)} [IsIso r₀]
  (hy : IsFibreClass (G ⋙ G').mapDerivedCategory
    (derivedClass (G ⋙ G') ((Ext.mk₀ r₀).comp (c _) (zero_add 1))) t t₀ y y₀)
  (ht : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K ((G ⋙ G').mapDerivedCategory.obj
    ((singleFunctor _ 0).obj (((E.ext T' Y).obj Z').obj Q'))) i => t ≫ g)

include hF hO hy ht

/-- A class on the family of pairs annihilates the products of families of classes whose
restrictions to the fibre the restriction of the class annihilates. -/
theorem annihilates_family_of_fibre
    (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K
      ((singleFunctor _ 0).obj (((E.ext T Y).obj X').obj Q')) i => t ≫ g) {ξ : ∀ n, Ext.{w} X X' n}
    (h : ∀ v, Annihilates t₀ y₀ (productClasses k (E.ext T' Y) Z Z' Q Q' (F.restrict ξ) v))
    (v : ∀ n, Ext.{w} Q Q' n) : Annihilates t y (productClasses k (E.ext T Y) X X' Q Q' ξ v) := by
  obtain ⟨P, hP, he, ⟨r, hr, hγ⟩, -⟩ := hF
  refine annihilates_product_of_fibre P (isFibreClass_of_heq hP hγ
    (isFibreClass_of_isIso c hO hy))
    (fun i => injective_comp_of_eq hP (ht i)) hM he h v

/-- The restriction to a fibre of a class on the family of pairs annihilates the restrictions of the
products of families of classes which the class annihilates. -/
theorem annihilates_fibre_of_family
    (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K₀
      ((singleFunctor _ 0).obj (((E.ext T' Y).obj Z').obj Q')) i => t₀ ≫ g)
    {ξ : ∀ n, Ext.{w} X X' n}
    (h : ∀ v, Annihilates t y (productClasses k (E.ext T Y) X X' Q Q' ξ v))
    (v : ∀ n, Ext.{w} Q Q' n) :
    Annihilates t₀ y₀ (productClasses k (E.ext T' Y) Z Z' Q Q' (F.restrict ξ) v) := by
  obtain ⟨P, hP, he, ⟨r, hr, hγ⟩, -⟩ := hF
  refine annihilates_fibre_of_product P (isFibreClass_of_heq hP hγ
    (isFibreClass_of_isIso c hO hy))
    (fun i => injective_comp_of_eq hP (ht i)) hM h v

end CutFibre

end SatakeTheory

end
