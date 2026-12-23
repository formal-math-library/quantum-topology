/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FactorLift
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Kunneth
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ObjectReading

/-!
# Inverse images of classes extend to the family of an object

The inverse images of the classes of an object to the loops are the restrictions to the origin of
classes of its family, which where the roots are apart restrict to the classes of the object.

## Main results

* `SatakeTheory.Internal.exists_injective_windowBox_unit`: products with the unit cancel.
* `SatakeTheory.Internal.exists_familyLift`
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

section Space

attribute [local instance] hasModuleExt

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  {S : SmoothSpace k} {V : Type u} [AddCommGroup V] [Module k V]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' N' : SheafOfModules.{u} (differentialOperatorSheaf S.toOver)}
  {v : V →ₗ[k] ∀ n, Ext.{u} M N n} {v' : V →ₗ[k] ∀ n, Ext.{u} M' N' n}

/-- Equal maps to classes on a variety and on a smooth space equal to it have equal values. -/
theorem heq_apply_space (hZ : Z = S.toOver) (hM : HEq M M') (hN : HEq N N') (h : HEq v v') (x : V) :
    HEq (v x) (v' x) := by
  subst hZ; cases hM; cases hN; cases h; exact HEq.rfl

end Space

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

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1600000 in
/-- **The product with the bottom class of the unit cancels** on the windows of graphs. -/
theorem Internal.exists_injective_windowBox_unit (hG : IsReductive k H)
    {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
    (hunit : Function.Bijective fun r : k => r • unit) (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => (ofFamilies (systemPoints k) (systemMult ρ) (windowHom ρ P)
        (isAssociativeMult_systemMult ρ) psi he @hn ha).box k A (𝟙_ _) 0 b c x
          (systemBottom P ρ γ hγ (𝟙_ _) b unit) := by
  have hK := KunnethBijective.pointInputs (systemPoints k) rfl HEq.rfl
    kunnethBijective_smoothExternalSystem exists_bound_of_quasicoherentModules
  exact exists_injective_familyBox_unit (isAssociativeMult_systemMult ρ) he hn ha
    (systemBottom P ρ γ hγ) unit hunit isIso_systemPoints_iota quasicoherentModules
    (by exact hK.1) (by exact exists_quasicoherentModules_windowObj)
    (by exact fun A => exists_bijective_windowBottom ρ γ hγ _ hG A) A

variable {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 8000000 in
-- the data of the family are large
/-- **The inverse images of the classes of an object to the loops extend to its family**, with the
classes of the object where the roots are apart. -/
theorem Internal.exists_familyLift (hG : IsReductive k H) {A : ρ.SatakeCategory P} {N a : ℕ}
    (hA : HasSatakeLevel ρ P A N) (hl : HasPairLevels ψ A (𝟙_ _) a (N + a))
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
    (fibre₀ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₀
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P (𝟙_ _) 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)) R))
    (fibre₁ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₁
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P (𝟙_ _) 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) t) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)) R)) (x : (ρ.cohomology P γ).obj A) :
    ∃ ξ, (∃ x', F₀.restrict ξ = lift x') ∧ HEq (F₁.restrict ξ) (source x) := by
  have := finite_cohomology hG P ρ γ hγ
  refine (exists_classes_space (S := windowSpace ρ a (N + a))
    (M' := structureModule (windowSpace ρ a (N + a)).toOver)
    (N' := (pushforwardDModule (rootSlice ρ hs hq φ)).obj
      ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) source rfl HEq.rfl
        HEq.rfl).elim fun src hsrc => ?_
  refine (exists_reading_of_objectFibres ρ γ hγ he hn ha hG hA hl.level_right hl.universal
    hl.holonomic hp hs hq φ hφ h₁ hΓs hΓd source hsource hsrc fibre₀ fibre₁).elim fun r hr => ?_
  refine (hr.exists_lift hunit lift hlift hcancel).elim fun ξ hξ => ⟨ξ x, ?_, ?_⟩
  · exact (hξ.2.le ⟨x, rfl⟩).imp fun x' h => h.symm
  · exact (heq_of_eq (LinearMap.congr_fun hξ.1 x)).trans (heq_apply_space rfl HEq.rfl HEq.rfl hsrc
      x).symm

end SatakeTheory

end
