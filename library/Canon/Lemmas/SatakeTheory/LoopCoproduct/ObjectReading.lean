/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PairData.WindowReads

/-!
# Readings of a pair along two fibres of the family of its first object

## Main results

* `SatakeTheory.exists_reading_of_objectFibres`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows HopfAlgebra
open ClassicalLanglands hiding gradedMap
open scoped Polynomial TensorProduct
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

namespace SatakeTheory

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  zariskiTopologyPoints HasFiniteBiproducts.of_hasFiniteProducts
  smooth_prod smooth_latticeAmbient preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback isProper_latticeAmbient smooth_graphAmbient smooth_line
  smooth_latticeAmbient_baseOver smooth_graphAmbient_baseOver smooth_graphAmbient_prod
  LanglandsSatake.smooth_latticeAmbient_jets preservesFiniteLimits_latticeSlice
  preservesFiniteColimits_latticeSlice additive_latticeSlice linear_latticeSlice
  preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice additive_levelSlice
  linear_levelSlice

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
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

set_option maxHeartbeats 8000000 in
-- the data of the family are large
/-- **A reading of a pair** along the transport which two fibres of the family of its first object
give. -/
theorem exists_reading_of_objectFibres (hG : IsReductive k H) {A B : ρ.SatakeCategory P} {N a : ℕ}
    (hA : HasSatakeLevel ρ P A N) (hB : HasSatakeLevel ρ P B a)
    (hu : IsUniversalFromZero ψ A B a (N + a))
    (hw : IsHolonomicDModule (windowObj ρ P (A ⊗ B) 0 (N + a)))
    (hp : HEq (ψ A B 0 a (N + a)) (psi A B 0 a (N + a)))
    [Algebra.Smooth k (JetAlgebra k H (2 * a))]
    [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
    [Algebra.Smooth k (Localization.Away (X : k[X]))]
    [Nontrivial (Localization.Away (X : k[X]))]
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X))
    {r q : (Localization.Away (X : k[X]))[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X) r q)
    (φ : Localization.Away (X : k[X]) →ₐ[k] k) {t : k}
    (hφ : φ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X) = t)
    [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
    [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
    [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
    [PreservesFiniteColimits (modulePullback (jetFst ρ N a))]
    {F₀ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
      (objectFamily ρ A N a) (systemFunctions (windowSpace ρ a (N + a)))
      (windowObj ρ P A a (N + a))}
    {F₁ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
      (objectFamily ρ A N a) (structureModule (windowSpace ρ a (N + a)).toOver)
      ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))}
    (h₁ : ∀ n, Function.Surjective fun x : Ext.{u}
        (structureModule (familyLine (k := k) ρ a (N + a)).toOver) (objectFamily ρ A N a) n =>
      x.comp F₁.cls (add_comm n 1))
    {Γs : ∀ c, Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
      ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))) c}
    (hΓs : ∀ M, Function.Bijective fun x : ∀ l, Ext.{u}
        (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))) M l =>
      gradedComp Γs (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ)) x))
    (hΓd : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule (rootSlice ρ hs hq φ)).map
        (dimensionProjection (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule (graphAmbient ρ a (N + a)))
        ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
          (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))))
    (source : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
      Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
        ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
          ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n)
    (hsource : ∀ x, source x = gradedComp Γs
      (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ))
        (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
          (gradedMap (modulePullback (jetFst ρ N a)) (cohomologyClasses ρ γ hγ A N x)))))
    {src : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext.{u}
      (structureModule (windowSpace ρ a (N + a)).toOver : (windowSpace ρ a (N + a)).Modules)
      ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n} (hsrc : HEq source src)
    (fibre₀ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₀
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)) R))
    (fibre₁ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₁
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) t) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)) R)) :
    ∃ r, IsPairReading (F := ρ.cohomology P γ) (systemBottom P ρ γ hγ)
      (isAssociativeMult_systemMult ρ) he @hn ha (B := B) (factorTransport k F₀ F₁ h₁ src) r := by
  have := hG.1
  refine (⟨_, rfl⟩ : ∃ σ₀, rationalSlice φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    lineSum ρ N a hs hq ≫ prod.fst = σ₀).elim fun σ₀ hσ₀ => ?_
  have : IsClosedImmersion σ₀.left := hσ₀ ▸ isClosedImmersion_sumFibre ρ N a hs hq φ
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion σ₀
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion σ₀
  have := smooth_familyMult ρ a (N + a) (X : k[X])
  have := isOpenImmersion_parameterChange_away (R' := Localization.Away (X : k[X])) (X : k[X])
    (ρ.latticeAmbient (N + a) k)
  refine (exists_pairModule hG ρ γ hγ hs hq σ₀ φ hφ hσ₀ hA hB hu).elim fun L h => ?_
  refine h.2.2.2.1.elim fun θR => h.2.2.2.2.1.elim fun θ₀ => ?_
  have h := h.2.2.2.2.2
  have hmono₀ := h.1
  have hcut₀ := h.2.1
  have hΨ := h.2.2.1
  refine h.2.2.2.1.elim fun θ₁ => ?_
  have h := h.2.2.2.2
  have hmono₁ := h.1
  have hcut₁ := h.2.1
  refine h.2.2.elim fun v h => h.elim fun G h => ?_
  have hGb := h.1
  have hGd := h.2.1
  refine h.2.2.elim fun κ hκ => ?_
  have hg₀ := fun m => bijective_gysinClass_bottomUnit ρ (N + a)
    (M := windowObj ρ P (A ⊗ B) 0 (N + a)) hw m
  have hg₁ := fun m => bijective_gysinClass_lineSlice (Y := ρ.latticeAmbient (N + a) k)
    (ambientVariety ρ (N + a)) rfl t
      (isHolonomicDModule_sum ρ σ₀ (hA.2 N le_rfl).1.1 (hB.2 a le_rfl).1.1) m
  exact (exists_windowReading ρ γ hγ he hn ha hG hA hB hu hp hs hq φ hφ hσ₀ h₁ hΓs hΓd source
    hsource hsrc fibre₀ fibre₁ θ₀ hmono₀ hcut₀ rfl hg₀ hΨ θ₁ hmono₁ hcut₁ hg₁ v hGb
    hGd κ hκ).elim fun w h => h.elim fun f h => h.elim fun e h => ⟨_, h.2⟩

end SatakeTheory

end
