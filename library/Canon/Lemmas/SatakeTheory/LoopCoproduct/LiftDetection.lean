/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ApartAnnihilators
import Canon.Lemmas.SatakeTheory.LoopCoproduct.WindowDetection

/-!
# Products of inverse images to the loops detect classes on the products of loops and lattices

## Main results

* `SatakeTheory.LoopCoproduct.Internal.comp_eq_zero_of_annihilates_lift`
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
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (ρ : MatrixRealisation k H)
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
  {L L' N a : ℕ}

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 8000000 in
-- the data of the family are large
/-- **Detection on the products of loops and lattices**: a class that annihilates the external
products of the inverse images of classes to the loops with classes of lattices restricts to zero
on the products of a smaller level. -/
theorem Internal.comp_eq_zero_of_annihilates_lift (hG : IsReductive k H)
    {T : List (ρ.SatakeCategory P)} (hT : DetectsLevel T L L' N a)
    (hlev : ∀ A ∈ T, HasSatakeLevel ρ P A L') (hL : L ≤ L') (hN : L' ≤ N) (hLa : L' ≤ a)
    (hl : ∀ A ∈ T, HasPairLevels ψ A (𝟙_ _) a (N + a))
    (hp : ∀ A ∈ T, HEq (ψ A (𝟙_ _) 0 a (N + a)) (psi A (𝟙_ _) 0 a (N + a)))
    {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
    (hunit : Function.Bijective fun r : k => r • unit)
    (lift : ∀ A, (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
      Ext.{u} (systemFunctions (windowSpace ρ a (N + a))) (windowObj ρ P A a (N + a)) n)
    (hlift : ∀ A ∈ T, ∀ x, (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
        (isAssociativeMult_systemMult ρ) psi he @hn ha).pair k A (𝟙_ _) 0 a (N + a)
        (systemBottom P ρ γ hγ (A ⊗ 𝟙_ _) (N + a) (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
      (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
        (isAssociativeMult_systemMult ρ) psi he @hn ha).box k A (𝟙_ _) 0 a (N + a) (lift A x)
        (systemBottom P ρ γ hγ (𝟙_ _) a unit))
    (hcancel : ∀ A ∈ T, Function.Injective fun x => (ofFamilies (systemPoints k) (systemMult ρ)
        (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi he @hn ha).box k A (𝟙_ _) 0 a (N + a) x
          (systemBottom P ρ γ hγ (𝟙_ _) a unit))
    {K₀ K₀' : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
    {t₀ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀} {q₀ : K₀ ⟶ K₀'}
    (ht₀ : IsConstantComplex (windowPart ρ L' N a) t₀)
    (ht₀' : IsConstantComplex (windowPart ρ L N a) (t₀ ≫ q₀)) {e : ℕ}
    (z : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₀ (e : ℤ))
    (e₀ : structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ≅
      ((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
        (systemFunctions (windowSpace ρ a (N + a)))).obj (systemFunctions (windowSpace ρ 0 a)))
    (h : ∀ A ∈ T, ∀ B ∈ T, ∀ (u : (ρ.cohomology P γ).obj A)
      (v : ∀ n, Ext.{u} (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) n),
        Annihilates t₀ z (gradedPre e₀.hom (productClasses k
          (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a))
            (systemFunctions (windowSpace ρ a (N + a))) (windowObj ρ P A a (N + a))
              (systemFunctions (windowSpace ρ 0 a)) (windowObj ρ P B 0 a) (lift A u) v))) :
    z ≫ q₀⟦(e : ℤ)⟧' = 0 := by
  have := JetAlgebra.smooth k H (2 * a)
  have := smoothOfRelativeDimension_jets hG (2 * a)
  have h' := exists_lineRoots N a (one_ne_zero (α := k))
  have := h'.1
  have := h'.2.1
  have hs := h'.2.2.1
  refine h'.2.2.2.elim fun r h' => h'.elim fun q h' => h'.elim fun φ h' => ?_
  have hq := h'.1
  have := (exact_rootSlice ρ hs hq φ).1
  have := (exact_rootSlice ρ hs hq φ).2
  have := (exact_jetsProjection ρ (N := N) (a := a)).1
  have := (exact_jetsProjection ρ (N := N) (a := a)).2
  have hS : Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    ((familyLine ρ a (N + a)).prod (windowSpace ρ 0 a)).smooth
  have hS₀ : Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom :=
    ((windowSpace ρ a (N + a)).prod (windowSpace ρ 0 a)).smooth
  have hS₁ : Smooth ((graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ⨯ baseOver k k[X]).hom :=
    (prodVariety (prodVariety (graphVariety ρ a (N + a)) (graphVariety ρ 0 a))
      (parameterVariety k k[X])).property.1
  have hpr (t : k) : Smooth (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)).left :=
    (exists_pairSliceIso ρ a (N + a) (X : k[X]) (Polynomial.aeval t)).elim fun U h => by
      have := (smooth_prod_fst_snd hS₀ (parameterVariety k k[X]).property.1).1
      have : IsIso U.hom.left := ((Over.forget _).mapIso U).isIso_hom
      rw [← h.1, Over.comp_left]
      exact MorphismProperty.comp_mem _ _ _ inferInstance ‹_›
  have i₀ := exact_sliceImage_pairSlice ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k))
    (r := (X : k[X]))
  have i₁ := exact_sliceImage_pairSlice ρ a (N + a) (X : k[X]) (Polynomial.aeval
    (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X)))
    (r := (X - C (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X)) : k[X]))
  have j₀ := hpr 0
  have j₁ := hpr (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X))
  refine (⟨_, rfl⟩ : ∃ p₀, p₀ = pairRetraction ρ a (N + a) (X : k[X])
    (Polynomial.aeval (0 : k))).elim fun p₀ hp₀ => ?_
  refine (⟨_, rfl⟩ : ∃ p₁, p₁ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval
    (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X)))).elim fun p₁ hp₁ => ?_
  refine (⟨_, rfl⟩ : ∃ f₀, f₀ = pairParameter ρ a (N + a) (X : k[X])).elim fun f₀ hf₀ => ?_
  refine (⟨_, rfl⟩ : ∃ f₁, f₁ = pairParameter ρ a (N + a) (X - C
    (φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X)) : k[X])).elim
      fun f₁ hf₁ => ?_
  rw [← hp₀, ← hf₀] at i₀
  rw [← hp₁, ← hf₁] at i₁
  rw [← hp₀] at j₀
  rw [← hp₁] at j₁
  have : PreservesFiniteLimits (modulePullback p₀ ⋙ cutTarget f₀) := i₀.1
  have : PreservesFiniteColimits (modulePullback p₀ ⋙ cutTarget f₀) := i₀.2.1
  have : (modulePullback p₀ ⋙ cutTarget f₀).Additive := i₀.2.2.1
  have : PreservesFiniteLimits (modulePullback p₁ ⋙ cutTarget f₁) := i₁.1
  have : PreservesFiniteColimits (modulePullback p₁ ⋙ cutTarget f₁) := i₁.2.1
  have : (modulePullback p₁ ⋙ cutTarget f₁).Additive := i₁.2.2.1
  have : PreservesFiniteLimits (modulePullback p₀) := preservesFiniteLimits_transferPullback p₀
  have : PreservesFiniteColimits (modulePullback p₀) := preservesFiniteColimits_transferPullback p₀
  have : PreservesFiniteLimits (modulePullback p₁) := preservesFiniteLimits_transferPullback p₁
  have : PreservesFiniteColimits (modulePullback p₁) := preservesFiniteColimits_transferPullback p₁
  have hc : IsClosedImmersion (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a))).left := by
    have : IsClosedImmersion (toSchemeHom (ObjectProperty.homMk (rootSlice ρ hs hq φ) :
        prodVariety (ambientVariety ρ N) (jetVariety k H a) ⟶ graphVariety ρ a (N + a))) :=
      isClosedImmersion_rootSlice ρ hs hq φ
    exact isClosedImmersion_prodVarietyMap (ObjectProperty.homMk (rootSlice ρ hs hq φ) :
        prodVariety (ambientVariety ρ N) (jetVariety k H a) ⟶ graphVariety ρ a (N + a))
          (graphVariety ρ 0 a)
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
    (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a)))
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a)))
  have : QuasiCompact (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom :=
    (prodVariety (graphVariety ρ a (N + a)) (graphVariety ρ 0 a)).property.2.2
  have : QuasiCompact ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
      graphAmbient ρ 0 a).hom := (prodVariety (prodVariety (ambientVariety ρ N)
        (jetVariety k H a)) (graphVariety ρ 0 a)).property.2.2
  refine (exists_fundamentalFamily
    (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a)))).elim fun G hΓ => ?_
  have hd : HasFibreDegrees (prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a))) G := hΓ.2
  refine (exists_eq_zero_of_hasFibreDegrees hd).elim fun S hS' => ?_
  exact comp_eq_zero_of_annihilates_root hG hγ hT hlev hL hN hLa (transferPullbackEvalIso p₀).inv
    (transferPullbackEvalIso p₁).inv hs hq φ hp₀ hp₁ hf₀ hf₁ rfl hΓ.1 hS' ht₀ ht₀' z
    fun ht hZ₁ ht₁ hy₀ hy₁ A hA B hB x v => Internal.annihilates_gysin_of_lift ρ γ hγ he hn ha hG
      (hlev A hA) (hlev B hB) hN hLa (hl A hA) (hp A hA) hunit (lift A) (hlift A hA) (hcancel A hA)
      hs hq φ hp₀ hp₁ hf₀ hf₁ hZ₁ ht ht₁ hy₀ hy₁ e₀ (h A hA B hB) hd x v

end SatakeTheory.LoopCoproduct

end
