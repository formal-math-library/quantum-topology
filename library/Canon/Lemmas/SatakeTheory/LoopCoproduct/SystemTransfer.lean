/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CutTransfer
import Canon.Lemmas.SatakeTheory.PairData.FamilyReading

/-!
# Annihilators go from one fibre of a family of smooth spaces to another

## Main results

* `SatakeTheory.annihilates_of_systemFibre`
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
  [Smooth (T.toOver ⨯ Y.toOver).hom] [Smooth (T₀.toOver ⨯ Y.toOver).hom]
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
  {r₀ r₁ : T.toOver ⨯ Y.toOver ⟶ T₀.toOver ⨯ Y.toOver} (hr₀ : prod.map p₀ (𝟙 _) = r₀)
  (hr₁ : prod.map p₁ (𝟙 _) = r₁) {s₀ s₁ : Γ((T.toOver ⨯ Y.toOver).left, ⊤)}
  (hs₀ : (prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₀ = s₀)
  (hs₁ : (prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₁ = s₁)
  [(modulePullback r₀ ⋙ cutTarget s₀).Additive]
  [PreservesFiniteLimits (modulePullback r₀ ⋙ cutTarget s₀)]
  [PreservesFiniteColimits (modulePullback r₀ ⋙ cutTarget s₀)]
  [(modulePullback r₁ ⋙ cutTarget s₁).Additive]
  [PreservesFiniteLimits (modulePullback r₁ ⋙ cutTarget s₁)]
  [PreservesFiniteColimits (modulePullback r₁ ⋙ cutTarget s₁)]
  {e : ℕ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (T.toOver ⨯ Y.toOver)))}
  {K₀ K₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (T₀.toOver ⨯ Y.toOver)))}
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
  (hM : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K ((singleFunctor _ 0).obj
    (((externalProduct T.toOver Y.toOver).obj X').obj Q')) i => τ ≫ g)
  (hM₀ : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    ((modulePullback r₀ ⋙ cutTarget s₀).mapDerivedCategory.obj ((singleFunctor _ 0).obj
      (((externalProduct T₀.toOver Y.toOver).obj X₀').obj Q'))) i => τ ≫ g)
  (hM₁ : ∀ i : ℤ, Function.Injective fun g : ShiftedHom K
    ((modulePullback r₁ ⋙ cutTarget s₁).mapDerivedCategory.obj ((singleFunctor _ 0).obj
      (((externalProduct T₀.toOver Y.toOver).obj X₁').obj Q'))) i => τ ≫ g)
  (hK₁ : ∀ i : ℤ, Function.Surjective fun g : ShiftedHom K₁ ((singleFunctor _ 0).obj
    (((externalProduct T₀.toOver Y.toOver).obj X₁').obj Q')) i => τ₁ ≫ g)
  {ξ : ∀ n, Ext.{u} (structureModule T.toOver : T.Modules) X' n}
  {u₀ : ∀ n, Ext.{u} X₀ X₀' n} {u₁ : ∀ n, Ext.{u} (structureModule T₀.toOver : T₀.Modules) X₁' n}
  (hu₀ : ∀ n, gysinClass F₀.push F₀.γ rfl (u₀ n) = (ξ n).comp F₀.cls (add_comm n 1))
  (hu₁ : ∀ n, gysinClass F₁.push F₁.γ rfl (u₁ n) = (ξ n).comp F₁.cls (add_comm n 1))
  (eY : structureModule Y.toOver ≅ Q)
  (e₀ : structureModule (T₀.toOver ⨯ Y.toOver) ≅
    ((externalProduct T₀.toOver Y.toOver).obj X₀).obj Q)
  (e₁ : structureModule (T₀.toOver ⨯ Y.toOver) ≅
    ((externalProduct T₀.toOver Y.toOver).obj (structureModule T₀.toOver)).obj Q)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 4000000 in
-- the spaces of the system are compared with products of windows in each argument
include fibre₀ fibre₁ hr₀ hr₁ hs₀ hs₁ hy₀ hy₁ hM hM₀ hM₁ hK₁ eY hu₀ hu₁ in
/-- **Annihilators go from one fibre of a family of smooth spaces to another.** -/
theorem annihilates_of_systemFibre
    (h : ∀ v : ∀ n, Ext.{u} Q Q' n, Annihilates τ₀ y₀ (gradedPre e₀.hom
      (gradedComp (gradedMap ((externalProduct T₀.toOver Y.toOver).flip.obj Q) u₀)
        (gradedMap ((externalProduct T₀.toOver Y.toOver).obj X₀') v))))
    (v : ∀ n, Ext.{u} Q Q' n) :
    Annihilates τ₁ y₁ (gradedPre e₁.hom
      (gradedComp (gradedMap ((externalProduct T₀.toOver Y.toOver).flip.obj Q) u₁)
        (gradedMap ((externalProduct T₀.toOver Y.toOver).obj X₁') v))) := by
  subst hr₀ hr₁ hs₀ hs₁
  have eP : (⟨SheafOfModules.{u} (differentialOperatorSheaf (T.toOver ⨯ Y.toOver))⟩ :
      LinearCategory k) = ⟨(((smoothExternalSystem k).tensor.obj T).obj Y).Modules⟩ := rfl
  have eP₀ : (⟨SheafOfModules.{u} (differentialOperatorSheaf (T₀.toOver ⨯ Y.toOver))⟩ :
      LinearCategory k) = ⟨(((smoothExternalSystem k).tensor.obj T₀).obj Y).Modules⟩ := rfl
  refine (nonempty_structureModule_iso_product (Y := T.toOver) (Z := Y.toOver) (Iso.refl _)
    eY).elim fun e => ?_
  have hz₀ : ∀ v : ∀ n, Ext.{u} Q Q' n,
      HEq (gradedComp (gradedMap ((externalProduct T₀.toOver Y.toOver).flip.obj Q) u₀)
        (gradedMap ((externalProduct T₀.toOver Y.toOver).obj X₀') v))
      (gradedComp (gradedMap (((smoothExternalSystem k).ext T₀ Y).flip.obj Q) u₀)
        (gradedMap (((smoothExternalSystem k).ext T₀ Y).obj X₀') v)) := fun _ => HEq.rfl
  have hz₁ : HEq (gradedComp (gradedMap ((externalProduct T₀.toOver Y.toOver).flip.obj Q) u₁)
        (gradedMap ((externalProduct T₀.toOver Y.toOver).obj X₁') v))
      (gradedComp (gradedMap (((smoothExternalSystem k).ext T₀ Y).flip.obj Q) u₁)
        (gradedMap (((smoothExternalSystem k).ext T₀ Y).obj X₁') v)) := HEq.rfl
  have X := annihilates_of_hasCutFibre (Φ := smoothPullbackSystem k) (E := smoothExternalSystem k)
    fibre₀ fibre₁ eP eP₀ eP₀ (externalProduct_obj_heq rfl rfl HEq.rfl HEq.rfl)
    (externalProduct_obj_heq rfl rfl HEq.rfl HEq.rfl)
    (externalProduct_obj_heq rfl rfl HEq.rfl HEq.rfl)
    (externalProduct_obj_heq rfl rfl HEq.rfl HEq.rfl)
    (externalProduct_obj_heq rfl rfl HEq.rfl HEq.rfl)
    (externalProduct_obj_heq rfl rfl HEq.rfl HEq.rfl)
    e e₀ e₁ (fun φ => exists_natTrans_app_structureModule φ)
    (q₀ := modulePullback (prod.map p₀ (𝟙 _)))
    (q₁ := modulePullback (prod.map p₁ (𝟙 _)))
    (s₀ := cutTarget ((prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₀))
    (s₁ := cutTarget ((prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₁))
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (d₀ := fun R => cut ((prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₀) R)
    (d₁ := fun R => cut ((prod.fst : T.toOver ⨯ Y.toOver ⟶ _).left.appTop f₁) R)
    HEq.rfl HEq.rfl (fun f => cut_naturality _ f) (fun f => cut_naturality _ f)
    hu₀ hu₁ hz₀ hz₁ hy₀ hy₁ hM hM₀ hM₁ hK₁
  exact X h

end SatakeTheory

end
