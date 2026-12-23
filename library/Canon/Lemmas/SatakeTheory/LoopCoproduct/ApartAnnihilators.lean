/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyLift
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GysinAnnihilators
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ProductDetection
import Canon.Lemmas.SatakeTheory.LoopCoproduct.RootAnnihilators

/-!
# Classes that annihilate inverse images to the loops

Let `z` be a class on the products of loops and lattices of a level that annihilates the external
products of the inverse images of the classes of an object to the loops. Then the class where the
roots are apart that `z` gives through the family of pairs annihilates the Gysin classes of the
external products of the classes of the object.

## Main results

* `SatakeTheory.LoopCoproduct.Internal.annihilates_gysin_of_lift`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands.ProperComparison LanglandsStatement DerivedCategory
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows HopfAlgebra
  TopologicalSpace
open ClassicalLanglands hiding gradedMap
open scoped Polynomial TensorProduct
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

namespace SatakeTheory.LoopCoproduct

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  zariskiTopologyPoints HasFiniteBiproducts.of_hasFiniteProducts standardDModuleDerived
  smooth_prod smooth_latticeAmbient preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback isProper_latticeAmbient smooth_graphAmbient smooth_line
  smooth_latticeAmbient_baseOver smooth_graphAmbient_baseOver smooth_graphAmbient_prod
  LanglandsSatake.smooth_latticeAmbient_jets preservesFiniteLimits_latticeSlice
  preservesFiniteColimits_latticeSlice additive_latticeSlice linear_latticeSlice
  preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice additive_levelSlice
  linear_levelSlice

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PsiFamily (space := windowSpace ρ) (systemMult ρ) (windowObj ρ P)}
  (he : IsEvenFamily psi) (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  {L N a : ℕ}

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 8000000 in
-- the data of the family are large
/-- **Where the roots are apart**, the class that `z` gives annihilates the Gysin classes of the
external products of the classes of two objects, when `z` annihilates the external products of their
inverse images to the loops. -/
theorem Internal.annihilates_gysin_of_lift (hG : IsReductive k H) {A B : ρ.SatakeCategory P}
    (hA : HasSatakeLevel ρ P A L) (hB : HasSatakeLevel ρ P B L) (hN : L ≤ N) (hLa : L ≤ a)
    (hl : HasPairLevels ψ A (𝟙_ _) a (N + a))
    (hp : HEq (ψ A (𝟙_ _) 0 a (N + a)) (psi A (𝟙_ _) 0 a (N + a)))
    {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
    (hunit : Function.Bijective fun r : k => r • unit)
    (lift : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext.{u} (systemFunctions (windowSpace ρ a (N + a)))
      (windowObj ρ P A a (N + a)) n)
    (hlift : ∀ x, (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
        (isAssociativeMult_systemMult ρ) psi he @hn ha).pair k A (𝟙_ _) 0 a (N + a)
        (systemBottom P ρ γ hγ (A ⊗ 𝟙_ _) (N + a) (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
      (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
        (isAssociativeMult_systemMult ρ) psi he @hn ha).box k A (𝟙_ _) 0 a (N + a) (lift x)
        (systemBottom P ρ γ hγ (𝟙_ _) a unit))
    (hcancel : Function.Injective fun x => (ofFamilies (systemPoints k) (systemMult ρ)
        (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi he @hn ha).box k A (𝟙_ _) 0 a (N + a) x
          (systemBottom P ρ γ hγ (𝟙_ _) a unit))
    [Algebra.Smooth k (JetAlgebra k H (2 * a))]
    [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
    [Algebra.Smooth k (Localization.Away (X : k[X]))]
    [Nontrivial (Localization.Away (X : k[X]))]
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X))
    {r q : (Localization.Away (X : k[X]))[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X) r q)
    (φ : Localization.Away (X : k[X]) →ₐ[k] k)
    [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
    [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
    [PreservesFiniteLimits (pushforwardDModule
      (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a))))]
    [PreservesFiniteColimits (pushforwardDModule
      (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a))))]
    [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
    [PreservesFiniteColimits (modulePullback (jetFst ρ N a))]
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
    (hp₁ : p₁ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval
      (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X))))
    (hf₀ : f₀ = pairParameter ρ a (N + a) (X : k[X]))
    (hf₁ : f₁ = pairParameter ρ a (N + a)
      (X - C (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X)) : k[X]))
    {r₀ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
      (modulePullback p₀).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))}
    [IsIso r₀]
    {r₁ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
      (modulePullback p₁).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))}
    [IsIso r₁]
    {Z₁ : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
    (hZ₁ : (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ L N a = Z₁)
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
    (e₀ : structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ≅
      ((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
        (systemFunctions (windowSpace ρ a (N + a)))).obj (systemFunctions (windowSpace ρ 0 a)))
    (h : ∀ (u : (ρ.cohomology P γ).obj A)
      (v : ∀ n, Ext.{u} (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) n),
        Annihilates t₀ z (gradedPre e₀.hom (productClasses k
          (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a))
            (systemFunctions (windowSpace ρ a (N + a))) (windowObj ρ P A a (N + a))
              (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) (lift u) v)))
    {G : ∀ c, Ext.{u} (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))
      ((pushforwardDModule (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a)))).obj
        (structureModule ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
          graphAmbient ρ 0 a))) c}
    (hΓ : HasFibreDegrees (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a))) G)
    (x : (ρ.cohomology P γ).obj A)
    (v : ∀ n, Ext.{u} (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a) n) :
    Annihilates t₁ y₁ (gradedComp G (gradedMap (pushforwardDModule (prod.map (rootSlice ρ hs hq φ)
      (𝟙 (graphAmbient ρ 0 a)))) (gradedPre structureProductIso.hom (productClasses k
        (externalProduct (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) (graphAmbient ρ 0 a))
          (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))
          ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))
          (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a)
            (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
              (gradedMap (modulePullback (jetFst ρ N a)) (cohomologyClasses ρ γ hγ A N x)))
                v)))) := by
  have := hG.1
  have hAN := hA.mono hN
  have := isClosedImmersion_rootSlice ρ hs hq φ
  refine (exists_objectFibres hG ρ hs hq φ rfl hAN (cohomologyClasses ρ γ hγ A N)).elim
    fun F₀ h' => h'.elim fun F₁ h' => ?_
  have h₁ := h'.1
  have fibre₀ := h'.2.1
  have fibre₁ := h'.2.2.1
  refine h'.2.2.2.elim fun Γs h' => h'.elim fun source h' => ?_
  refine (SatakeTheory.Internal.exists_familyLift ρ γ hγ he hn ha hG hAN hl hp hunit lift hlift
    hcancel hs hq φ rfl h₁ h'.2.1 h'.2.2 source h'.1 (fibre₀ _ hl.level_right)
    (fibre₁ _ hl.level_right) x).elim fun ξ hξ => hξ.1.elim fun u hu => ?_
  have hu₀ (n : ℕ) : gysinClass F₀.push F₀.γ rfl (lift u n) =
      (ξ n).comp F₀.cls (add_comm n 1) := by
    rw [← hu]
    exact gysinClass_fibreRestrict k F₀.push F₀.gysin_bijective F₀.cls ξ n
  have hu₁ (n : ℕ) : gysinClass F₁.push F₁.γ rfl (source x n) =
      (ξ n).comp F₁.cls (add_comm n 1) := by
    rw [← eq_of_heq hξ.2]
    exact gysinClass_fibreRestrict k F₁.push F₁.gysin_bijective F₁.cls ξ n
  refine (nonempty_structureModule_iso_product (Y := graphAmbient ρ a (N + a))
    (Z := graphAmbient ρ 0 a) (Iso.refl _) (pointUnitIso (windowSpace ρ 0 a))).elim fun e₁ => ?_
  have : Smooth (jetFst ρ N a).left :=
    (smooth_prod_fst_snd (ambientVariety ρ N).property.1 (jetVariety k H a).property.1).1
  have hM : IsHolonomicDModule ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)) :=
    isHolonomicDModule_transferPullback (jetFst ρ N a) (hA.2 N hN).1.1
  have hB' : IsHolonomicDModule (windowObj ρ P B 0 a) :=
    isHolonomicDModule_graphLift ρ (hB.2 _ hLa).1.1
  have h₂ := Internal.annihilates_root hG ρ hs hq φ hA hB (fibre₀ B (hB.mono hLa))
    (fibre₁ B (hB.mono hLa)) hp₀ hp₁ hf₀ hf₁ hZ₁ ht ht₁ hy₀ hy₁ hu₀ hu₁ e₀ e₁ hN hLa (h u)
  rw [h'.1 x] at h₂
  rw [productClasses_apply k]
  exact SatakeTheory.Internal.annihilates_gysin_product (rootSlice ρ hs hq φ)
    (smoothSeparated_prod (smoothSeparated_latticeAmbient ρ N) (jetVariety k H a).property)
    (smoothSeparated_graphAmbient ρ a (N + a)) (smoothSeparated_graphAmbient ρ 0 a)
    h'.2.2 (fun a => (h'.2.1 _).2 a) hΓ structureProductIso.hom hM hB'
    (pointUnitIso (windowSpace ρ 0 a)) e₁ (fun v => by rw [← productClasses_apply k]; exact h₂ v) v

end SatakeTheory.LoopCoproduct

end
