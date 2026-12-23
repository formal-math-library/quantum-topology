/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClasses

/-!
# Functors that carry products of classes to products

A functor between the targets of two bifunctors carries products of classes to products of their
images under functors of the factors, up to isomorphisms of the objects.

## Main definitions

* `SatakeTheory.CarriesProducts`
-/

noncomputable section

universe w v₁ v₂ v₃ v₁' v₂' v₃' u₁ u₂ u₃ u₁' u₂' u₃'

open CategoryTheory Limits Abelian LanglandsSatake

namespace SatakeTheory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w} D]
  {C₁' : Type u₁'} [Category.{v₁'} C₁'] [Abelian C₁'] [HasExt.{w} C₁']
  {C₂' : Type u₂'} [Category.{v₂'} C₂'] [Abelian C₂'] [HasExt.{w} C₂']
  {D' : Type u₃'} [Category.{v₃'} D'] [Abelian D'] [HasExt.{w} D']
  (F : D ⥤ D') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₁' ⥤ C₂' ⥤ D') [∀ X, (B'.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  (p : C₁ ⥤ C₁') [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
  (r : C₂ ⥤ C₂') [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]

/-- **`F` carries products of classes to products** of their images under `p` and `r`, up to
isomorphisms of the objects. -/
def CarriesProducts {O : C₁} (M : C₁) {O' M' : C₂} {O'' : D} (v : O'' ≅ (B.obj O).obj O')
    {O₁ : C₁'} (e₁ : p.obj O ≅ O₁) {O₂ N : C₂'} (e₂ : r.obj O' ≅ O₂) (θ : r.obj M' ≅ N) : Prop :=
  ∃ (u₀ : (B'.obj O₁).obj O₂ ⟶ F.obj O'')
    (e : F.obj ((B.obj M).obj M') ⟶ (B'.obj (p.obj M)).obj N),
    IsIso u₀ ∧ IsIso e ∧ ∀ (x : ∀ n, Ext.{w} O M n) (y : ∀ n, Ext.{w} O' M' n),
      gradedPre u₀ (gradedPost (gradedMap F (gradedPre v.hom
          (gradedComp (gradedMap (B.flip.obj O') x) (gradedMap (B.obj M) y)))) e) =
        gradedComp (gradedMap (B'.flip.obj O₂) (gradedPre e₁.inv (gradedMap p x)))
          (gradedMap (B'.obj (p.obj M)) (gradedPre e₂.inv (gradedPost (gradedMap r y) θ.hom)))

end SatakeTheory

end
