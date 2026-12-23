/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyTransfer
import Canon.Lemmas.SatakeTheory.LoopCoproduct.RootSupports
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreSpelling
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GysinAnnihilators

/-!
# Annihilators where the roots are apart

Let `z` be a class on the products of loops and lattices of a level, and `y₁` the class where the
roots are apart that it gives through the family of pairs. When `z` annihilates the external
products of the restriction of a class of the family of an object, `y₁` annihilates those of its
restriction to the fibre where the roots are apart.

## Main results

* `SatakeTheory.LoopCoproduct.Internal.annihilates_root`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsStatement DerivedCategory TopologicalSpace
  LanglandsSatake LanglandsSatake.PairingWindows HopfAlgebra
open ClassicalLanglands hiding gradedMap
open scoped Polynomial
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

namespace SatakeTheory.LoopCoproduct

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  standardDModuleDerived smooth_graphAmbient MatrixRealisation.smooth_latticeAmbient
  LanglandsSatake.smooth_latticeAmbient_jets smooth_graphAmbient_baseOver smooth_line

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (ρ : MatrixRealisation k H) {L N a : ℕ}
  [Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom]
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  {R : Type u} [CommRing R] [Algebra k R] {s : R} {r q : R[X]} (hs : IsUnit s)
  (hq : IsRootMultiplier N a s r q) (ψ : R →ₐ[k] k)
  {A B : ρ.SatakeCategory P} (hA : HasSatakeLevel ρ P A L) (hB : HasSatakeLevel ρ P B L)
  {F₀ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
    (objectFamily ρ A N a) (systemFunctions (windowSpace ρ a (N + a)))
    (windowObj ρ P A a (N + a))}
  {F₁ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
    (objectFamily ρ A N a) (structureModule (windowSpace ρ a (N + a)).toOver)
    ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj
      ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))}
  (fibre₀ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₀
    (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
    (Q' := windowObj ρ P B 0 a)
    (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
    (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
    (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)) R))
  (fibre₁ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₁
    (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
    (Q' := windowObj ρ P B 0 a)
    (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) (ψ s)) (windowSpace ρ 0 a)))
    (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C (ψ s) : k[X]))
      (windowSpace ρ 0 a)))
    (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C (ψ s) : k[X]))
      (windowSpace ρ 0 a)) R))
  {p₀ p₁ : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
  {f₀ f₁ : Γ(((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left, ⊤)}
  [(modulePullback p₀ ⋙ cutTarget f₀).Additive]
  [PreservesFiniteLimits (modulePullback p₀ ⋙ cutTarget f₀)]
  [PreservesFiniteColimits (modulePullback p₀ ⋙ cutTarget f₀)]
  [(modulePullback p₁ ⋙ cutTarget f₁).Additive]
  [PreservesFiniteLimits (modulePullback p₁ ⋙ cutTarget f₁)]
  [PreservesFiniteColimits (modulePullback p₁ ⋙ cutTarget f₁)]
  (hp₀ : p₀ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k)))
  (hp₁ : p₁ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (ψ s)))
  (hf₀ : f₀ = pairParameter ρ a (N + a) (X : k[X]))
  (hf₁ : f₁ = pairParameter ρ a (N + a) (X - C (ψ s) : k[X]))
  {r₀ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
    (modulePullback p₀).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))}
  [IsIso r₀]
  {r₁ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
    (modulePullback p₁).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))}
  [IsIso r₁]
  {Z₁ : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
  (hZ₁ : (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ L N a = Z₁)
  {K : Complexes ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)}
  {K₀ K₁ : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
  {t : (singleFunctor _ 0).obj (structureModule _) ⟶ K}
  {t₀ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀}
  {t₁ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₁}
  (ht : IsConstantComplex (familyPart ρ L N a) t) (ht₁ : IsConstantComplex Z₁ t₁) {c : ℕ}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K (c : ℤ)}
  {z : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₀ (c : ℤ)}
  {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₁ (c : ℤ)}
  (hy₀ : IsFibreClass (modulePullback p₀ ⋙ cutTarget f₀).mapDerivedCategory
    (derivedClass (modulePullback p₀ ⋙ cutTarget f₀) ((Ext.mk₀ r₀).comp (cut f₀
      ((modulePullback p₀).obj (structureModule _))) (zero_add 1))) t t₀ y z)
  (hy₁ : IsFibreClass (modulePullback p₁ ⋙ cutTarget f₁).mapDerivedCategory
    (derivedClass (modulePullback p₁ ⋙ cutTarget f₁) ((Ext.mk₀ r₁).comp (cut f₁
      ((modulePullback p₁).obj (structureModule _))) (zero_add 1))) t t₁ y y₁)
  {ξ : ∀ n, Ext.{u} (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
    (objectFamily ρ A N a) n}
  {u₀ : ∀ n, Ext.{u} (systemFunctions (windowSpace ρ a (N + a))) (windowObj ρ P A a (N + a)) n}
  {u₁ : ∀ n, Ext.{u} (structureModule (windowSpace ρ a (N + a)).toOver)
    ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj
      ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n}
  (hu₀ : ∀ n, gysinClass F₀.push F₀.γ rfl (u₀ n) = (ξ n).comp F₀.cls (add_comm n 1))
  (hu₁ : ∀ n, gysinClass F₁.push F₁.γ rfl (u₁ n) = (ξ n).comp F₁.cls (add_comm n 1))
  (e₀ : structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ≅
    ((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
      (systemFunctions (windowSpace ρ a (N + a)))).obj (systemFunctions (windowSpace ρ 0 a)))
  (e₁ : structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ≅
    ((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
      (structureModule (graphAmbient ρ a (N + a)))).obj (systemFunctions (windowSpace ρ 0 a)))

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 4000000 in
-- the spaces of the system are compared with products of windows in each argument
include hG hA hB fibre₀ fibre₁ hp₀ hp₁ hf₀ hf₁ hZ₁ ht ht₁ hy₀ hy₁ hu₀ hu₁ in
/-- **Annihilators where the roots are apart**, from those at the origin. -/
theorem Internal.annihilates_root (hN : L ≤ N) (ha : L ≤ a)
    (h : ∀ v, Annihilates t₀ z (gradedPre e₀.hom (productClasses k
      (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a))
        (systemFunctions (windowSpace ρ a (N + a))) (windowObj ρ P A a (N + a))
          (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) u₀ v)))
    (v : ∀ n, Ext.{u} (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) n) :
    Annihilates t₁ y₁ (gradedPre e₁.hom (productClasses k
      (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a))
        (structureModule (graphAmbient ρ a (N + a)))
          ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj
            ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))
              (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) u₁ v)) := by
  have hf₀' : f₀ = pairParameter ρ a (N + a) (X - C (0 : k) : k[X]) := by
    rw [hf₀, Polynomial.C_0, sub_zero]
  have hZ₀ := preimage_familyPart_zero ρ a hG P (Polynomial.aeval_X (0 : k)) hN
  have hZ := (preimage_familyPart_root ρ a hG P hs hq ψ (Polynomial.aeval_X _) hN).trans hZ₁
  have h₀ := holonomicOn_windowPart ρ hA hB hN ha
  have h₁ := holonomicOn_root ρ hA hB hs hq ψ hN ha hZ₁
  rw [productClasses_apply k]
  refine Internal.annihilates_of_fibre_spelling (T := familyLine ρ a (N + a))
    (T₀ := windowSpace ρ a (N + a)) (Y := windowSpace ρ 0 a) fibre₀ fibre₁ hy₀ hy₁
    (fun i => (ht.bijective_shiftedHom (holonomicOn_familyPart ρ hA hB hN ha) i).2)
    (fun i => (bijective_comp_fibre ρ a hp₀ hf₀' hZ₀ h₀ le_rfl ht i).1)
    (fun i => (bijective_comp_fibre ρ a hp₁ hf₁ hZ h₁ le_rfl ht i).1)
    (fun i => (ht₁.bijective_shiftedHom h₁ i).2) hu₀ hu₁
    (pointUnitIso (windowSpace ρ 0 a)) e₀ e₁ rfl rfl rfl (heq_of_eq hp₀.symm) (heq_of_eq hp₁.symm)
    (heq_of_eq hf₀.symm) (heq_of_eq hf₁.symm) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl (fun v => ?_) v
  rw [← productClasses_apply k]
  exact h v

end SatakeTheory.LoopCoproduct

end
