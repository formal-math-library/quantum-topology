/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.SystemTransfer

/-!
# Annihilators go from one fibre to another, for any spelling of the data

The varieties and modules of a family and its fibres may be spelled in any way that is equal to
the one of the smooth spaces.

## Main results

* `SatakeTheory.Internal.annihilates_of_fibre_spelling`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands.ProperComparison LanglandsStatement DerivedCategory
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows HopfAlgebra
open ClassicalLanglands hiding gradedMap
open scoped Polynomial TensorProduct
open Polynomial (X C)

namespace SatakeTheory

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {T T₀ Y : SmoothSpace k}
  {V V₀ W : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [Smooth V₀.hom] [Smooth W.hom]
  [Smooth (V ⨯ W).hom] [Smooth (V₀ ⨯ W).hom]
  {p₀ p₁ : T.toOver ⟶ T₀.toOver} {f₀ f₁ : Γ(T.toOver.left, ⊤)} {X' : T.Modules}
  {X₀ X₀' X₁' : T₀.Modules} {Q Q' : Y.Modules}
  {F₀ : FactorFibre.{u, u} k (structureModule T.toOver : T.Modules) X' X₀ X₀'}
  {F₁ : FactorFibre.{u, u} k (structureModule T.toOver : T.Modules) X' (structureModule T₀.toOver)
    X₁'}
  (fibre₀ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₀ (Y := Y) (Q := Q) (Q' := Q')
    (G := modulePullback (systemPairMap p₀ Y)) (G' := cutTarget (systemPairFunction f₀ Y))
    (fun R => cut (systemPairFunction f₀ Y) R))
  (fibre₁ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₁ (Y := Y) (Q := Q) (Q' := Q')
    (G := modulePullback (systemPairMap p₁ Y)) (G' := cutTarget (systemPairFunction f₁ Y))
    (fun R => cut (systemPairFunction f₁ Y) R))
  {r₀ r₁ : V ⨯ W ⟶ V₀ ⨯ W} {s₀ s₁ : Γ((V ⨯ W).left, ⊤)}
  [(modulePullback r₀ ⋙ cutTarget s₀).Additive]
  [PreservesFiniteLimits (modulePullback r₀ ⋙ cutTarget s₀)]
  [PreservesFiniteColimits (modulePullback r₀ ⋙ cutTarget s₀)]
  [(modulePullback r₁ ⋙ cutTarget s₁).Additive]
  [PreservesFiniteLimits (modulePullback r₁ ⋙ cutTarget s₁)]
  [PreservesFiniteColimits (modulePullback r₁ ⋙ cutTarget s₁)]
  {e : ℕ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (V ⨯ W)))}
  {K₀ K₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (V₀ ⨯ W)))}
  {τ : (singleFunctor _ 0).obj (structureModule _) ⟶ K}
  {τ₀ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀}
  {τ₁ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₁}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K (e : ℤ)}
  {y₀ : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₀ (e : ℤ)}
  {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₁ (e : ℤ)}
  {i₀ : structureModule _ ⟶ (modulePullback r₀).obj (structureModule _)} [IsIso i₀]
  {i₁ : structureModule _ ⟶ (modulePullback r₁).obj (structureModule _)} [IsIso i₁]
  (hy₀ : IsFibreClass (modulePullback r₀ ⋙ cutTarget s₀).mapDerivedCategory
    (derivedClass (modulePullback r₀ ⋙ cutTarget s₀)
      ((Ext.mk₀ i₀).comp (cut s₀ _) (zero_add 1))) τ τ₀ y y₀)
  (hy₁ : IsFibreClass (modulePullback r₁ ⋙ cutTarget s₁).mapDerivedCategory
    (derivedClass (modulePullback r₁ ⋙ cutTarget s₁)
      ((Ext.mk₀ i₁).comp (cut s₁ _) (zero_add 1))) τ τ₁ y y₁)
  {M' : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {M₀ M₀' M₁' : SheafOfModules.{u} (differentialOperatorSheaf V₀)}
  {R R' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K ((singleFunctor _ 0).obj
    (((externalProduct V W).obj M').obj R')) i => τ ≫ g)
  (hM₀ : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    ((modulePullback r₀ ⋙ cutTarget s₀).mapDerivedCategory.obj ((singleFunctor _ 0).obj
      (((externalProduct V₀ W).obj M₀').obj R'))) i => τ ≫ g)
  (hM₁ : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    ((modulePullback r₁ ⋙ cutTarget s₁).mapDerivedCategory.obj ((singleFunctor _ 0).obj
      (((externalProduct V₀ W).obj M₁').obj R'))) i => τ ≫ g)
  (hK₁ : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K₁ ((singleFunctor _ 0).obj
    (((externalProduct V₀ W).obj M₁').obj R')) i => τ₁ ≫ g)
  {ξ : ∀ n, Ext.{u} (structureModule T.toOver : T.Modules) X' n}
  {u₀ : ∀ n, Ext.{u} X₀ X₀' n} {u₁ : ∀ n, Ext.{u} (structureModule T₀.toOver : T₀.Modules) X₁' n}
  (hu₀ : ∀ n, gysinClass F₀.push F₀.γ rfl (u₀ n) = (ξ n).comp F₀.cls (add_comm n 1))
  (hu₁ : ∀ n, gysinClass F₁.push F₁.γ rfl (u₁ n) = (ξ n).comp F₁.cls (add_comm n 1))
  {z₀ : ∀ n, Ext.{u} M₀ M₀' n} {z₁ : ∀ n, Ext.{u} (structureModule V₀) M₁' n}
  (eR : structureModule W ≅ R)
  (e₀ : structureModule (V₀ ⨯ W) ≅ ((externalProduct V₀ W).obj M₀).obj R)
  (e₁ : structureModule (V₀ ⨯ W) ≅ ((externalProduct V₀ W).obj (structureModule V₀)).obj R)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1000000 in
include fibre₀ fibre₁ hy₀ hy₁ hM hM₀ hM₁ hK₁ eR hu₀ hu₁ in
/-- **Annihilators go from one fibre of a family to another**, for any spelling of the varieties and
modules. -/
theorem Internal.annihilates_of_fibre_spelling (hV : V = T.toOver) (hV₀ : V₀ = T₀.toOver)
    (hW : W = Y.toOver) (hr₀ : HEq (prod.map p₀ (𝟙 Y.toOver)) r₀)
    (hr₁ : HEq (prod.map p₁ (𝟙 Y.toOver)) r₁)
    (hs₀ : HEq ((prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₀) s₀)
    (hs₁ : HEq ((prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₁) s₁)
    (hM' : HEq M' X') (hX₀ : HEq M₀ X₀) (hX₀' : HEq M₀' X₀') (hX₁' : HEq M₁' X₁')
    (hR : HEq R Q) (hR' : HEq R' Q') (hz₀ : HEq z₀ u₀) (hz₁ : HEq z₁ u₁)
    (h : ∀ v : ∀ n, Ext.{u} R R' n, Annihilates τ₀ y₀ (gradedPre e₀.hom
      (gradedComp (gradedMap ((externalProduct V₀ W).flip.obj R) z₀)
        (gradedMap ((externalProduct V₀ W).obj M₀') v))))
    (v : ∀ n, Ext.{u} R R' n) :
    Annihilates τ₁ y₁ (gradedPre e₁.hom
      (gradedComp (gradedMap ((externalProduct V₀ W).flip.obj R) z₁)
        (gradedMap ((externalProduct V₀ W).obj M₁') v))) := by
  subst hV hV₀ hW
  cases hM'; cases hX₀; cases hX₀'; cases hX₁'; cases hR; cases hR'; cases hz₀; cases hz₁
  have X := annihilates_of_systemFibre fibre₀ fibre₁ (eq_of_heq hr₀) (eq_of_heq hr₁)
    (eq_of_heq hs₀) (eq_of_heq hs₁) hy₀ hy₁ hM hM₀ hM₁ hK₁ hu₀ hu₁ eR e₀ e₁
  exact X h v

end SatakeTheory

end
