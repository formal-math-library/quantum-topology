import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowTransportLevels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.FamilyReading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.GysinSlices
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Module
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.ObjectFibres
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.WindowConsequences

/-!
# Transports of pairs, weights and the exchange for a convolution pairing

The module of the family of each pair, with its fibres at the origin and at a point where the roots
are apart, reads the pair along the transport of the first object which the two fibres of its own
family give.  So all pairs with one first object are read along one transport of it.

## Main results

* `SatakeTheory.exists_readingLevels`
* `SatakeTheory.transports_weights_exchange_of_pairing`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows HopfAlgebra

open ClassicalLanglands hiding gradedMap

open scoped Polynomial TensorProduct

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian

section Space

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  {S : SmoothSpace k} {V : Type u} [AddCommGroup V] [Module k V]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' N' : SheafOfModules.{u} (differentialOperatorSheaf S.toOver)}

/-- Classes on a variety are classes on a smooth space equal to it. -/
theorem exists_classes_space (v : V →ₗ[k] ∀ n, Ext.{u} M N n) (hZ : Z = S.toOver) (hM : HEq M M')
    (hN : HEq N N') : ∃ v' : V →ₗ[k] ∀ n, Ext.{u} M' N' n, HEq v v' := by
  subst hZ; cases hM; cases hN; exact ⟨v, HEq.rfl⟩

end Space

attribute [local instance] zariskiTopologyPoints HasFiniteBiproducts.of_hasFiniteProducts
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

omit [ConnectedSpace (PrimeSpectrum H)]
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- **The levels at which a pair can be read**, from some level on. -/
theorem exists_readingLevels (huniv : IsUniversalPairing ρ P ψ)
    (hpsi : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (psi A B a b c) (ψ A B a b c)) (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ a N, n ≤ a → n ≤ N → HasSatakeLevel ρ P A N ∧ HasPairLevels ψ A B a (N + a) ∧
      HEq (ψ A B 0 a (N + a)) (psi A B 0 a (N + a)) := by
  refine (exists_pairLevels huniv A B).elim fun n hn => (hpsi A B).elim fun m hm =>
    ⟨n + m, fun a N ha hN => ?_⟩
  have h := hn a (N + a) (by omega) (by omega)
  exact ⟨by simpa using h.level_left, h, (hm 0 a (N + a) (by omega) (by omega)).symm⟩

omit [ConnectedSpace (PrimeSpectrum H)]
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The direct image of a product of holonomic modules along a sum of lattices is holonomic. -/
theorem isHolonomicDModule_sum {N a b : ℕ}
    (σ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
    [IsClosedImmersion σ.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hM : IsHolonomicDModule M) (hM' : IsHolonomicDModule M') :
    IsHolonomicDModule ((pushforwardDModule σ).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj M).obj M')) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let f : prodVariety (ambientVariety ρ N) (ambientVariety ρ a) ⟶ ambientVariety ρ b :=
    ObjectProperty.homMk σ
  have : IsClosedImmersion (toSchemeHom f) := ‹IsClosedImmersion σ.left›
  exact isHolonomicDModule_pushforward f (isHolonomicDModule_externalProduct inferInstance hM hM')

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R'] [Nontrivial R']

set_option maxHeartbeats 8000000 in
-- the data of the family of each pair are large
/-- Pairs have transports, weights restrict and the exchange lifts, from roots of the parameter off
the origin over a localisation at the parameter. -/
theorem transports_weights_exchange_of_roots (hG : IsReductive k H)
    (huniv : IsUniversalPairing ρ P ψ)
    (hpsi : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (psi A B a b c) (ψ A B a b c))
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X))
    (hroots : ∀ (N a : ℕ) {t : k}, t ≠ 0 → ∃ (r q : R'[X]) (φ : R' →ₐ[k] k),
      IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q ∧
        φ (IsScalarTower.toAlgHom k k[X] R' X) = t) :
    HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he @hn ha (systemBottom P ρ γ hγ) ∧
      ∀ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
        (Function.Bijective fun r : k => r • unit) →
        unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0 →
          FamilyRestrictsWeights P ρ γ (isAssociativeMult_systemMult ρ) he @hn ha
            (systemBottom P ρ γ hγ) unit ∧
          FamilyLiftsExchange P ρ γ (isAssociativeMult_systemMult ρ) he @hn ha
            (systemBottom P ρ γ hγ) unit := by
  choose n hlev using exists_readingLevels ρ huniv hpsi
  refine HasFamilyReads.transports_weights_exchange (R' := R')
    (κ₀ := fun b => (windowKappa ρ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) b).hom) hG
    (bottomUnitIso ρ) (hn := @hn) (n := n) ⟨fun A B₀ a N t ht ha₀ hN₀ => ?_⟩
  have := hG.1
  have := JetAlgebra.smooth k H (2 * a)
  have := smoothOfRelativeDimension_jets hG (2 * a)
  refine (hroots N a ht).elim fun r h => h.elim fun q h => h.elim fun φ h => ?_
  have hq := h.1
  have hφ := h.2
  have := (exact_rootSlice ρ hs hq φ).1
  have := (exact_rootSlice ρ hs hq φ).2
  have := (exact_jetsProjection ρ (N := N) (a := a)).1
  have := (exact_jetsProjection ρ (N := N) (a := a)).2
  refine (exists_objectFibres hG ρ hs hq φ hφ (hlev A B₀ a N ha₀ hN₀).1
    (cohomologyClasses ρ γ hγ A N)).elim fun F₀ h => h.elim fun F₁ h => ?_
  have h₁ := h.1
  have fibre₀ := h.2.1
  have fibre₁ := h.2.2.1
  refine h.2.2.2.elim fun Γs h => h.elim fun source h => ?_
  have hsource := h.1
  have hΓs := h.2.1
  have hΓd := h.2.2
  refine (exists_classes_space (S := windowSpace ρ a (N + a))
    (M' := structureModule (windowSpace ρ a (N + a)).toOver)
    (N' := (pushforwardDModule (rootSlice ρ hs hq φ)).obj
      ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) source rfl HEq.rfl
        HEq.rfl).elim fun src hsrc => ?_
  refine ⟨factorTransport k F₀ F₁ h₁ src, fun B hBa hBN => ?_⟩
  have h := hlev A B a N hBa hBN
  have hA := h.1
  have hB := h.2.1.level_right
  have hu := h.2.1.universal
  have hw := h.2.1.holonomic
  have hp := h.2.2
  refine (⟨_, rfl⟩ : ∃ σ₀, rationalSlice φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    lineSum ρ N a hs hq ≫ prod.fst = σ₀).elim fun σ₀ hσ₀ => ?_
  have : IsClosedImmersion σ₀.left := hσ₀ ▸ isClosedImmersion_sumFibre ρ N a hs hq φ
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion σ₀
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion σ₀
  have := smooth_familyMult ρ a (N + a) (X : k[X])
  have := isOpenImmersion_parameterChange_away (R' := R') (X : k[X])
    (ρ.latticeAmbient (N + a) k)
  refine (exists_pairModule hG ρ γ hγ hs hq σ₀ φ hφ hσ₀ hA hB hu).elim fun L h => ?_
  have hL := h.1
  have hsub := h.2.1
  have hquot := h.2.2.1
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
  refine (exists_windowReading ρ γ hγ he hn ha hG hA hB hu hp hs hq φ hφ hσ₀ h₁ hΓs hΓd source
    hsource hsrc (fibre₀ B hB) (fibre₁ B hB) θ₀ hmono₀ hcut₀ rfl hg₀ hΨ θ₁ hmono₁ hcut₁ hg₁ v hGb
    hGd κ hκ).elim fun w h => h.elim fun f h => h.elim fun e h => ?_
  exact ⟨_, h.2, .intro rfl hs hq φ hφ σ₀ hσ₀ hL hsub hquot θR θ₀ hg₀ hmono₁ hcut₁ θ₁ hg₁ f e h.1 v
    G hGb hGd κ hκ w⟩

/-- **Pairs have transports, weights restrict and the exchange lifts**, for a universal pairing with
its family of classes: all pairs with one first object are read along one transport of it. -/
theorem transports_weights_exchange_of_pairing (hG : IsReductive k H)
    (huniv : IsUniversalPairing ρ P ψ)
    (hpsi : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (psi A B a b c) (ψ A B a b c)) :
    HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he @hn ha (systemBottom P ρ γ hγ) ∧
      ∀ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
        (Function.Bijective fun r : k => r • unit) →
        unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0 →
          FamilyRestrictsWeights P ρ γ (isAssociativeMult_systemMult ρ) he @hn ha
            (systemBottom P ρ γ hγ) unit ∧
          FamilyLiftsExchange P ρ γ (isAssociativeMult_systemMult ρ) he @hn ha
            (systemBottom P ρ γ hγ) unit :=
  have h := exists_lineRoots 0 0 (one_ne_zero (α := k))
  have := h.1
  have := h.2.1
  transports_weights_exchange_of_roots (R' := Localization.Away (X : k[X])) ρ γ hγ he hn ha hG huniv
    hpsi h.2.2.1 fun N a _ ht => (exists_lineRoots N a ht).2.2.2

end SatakePackage.SatakeTheory

end
