/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Fibre.ConvolutionCohomology

/-!
# The Künneth isomorphism of convolution

Cohomology is monoidal for convolution by the Künneth isomorphism: on loops times lattices the
inverse image of the product of two classes along the multiplication is the exterior product of the
inverse image of the first and the second.

## Main definitions

* `SatakeTheory.IsKunneth`: the formula for the product of two classes.
* `SatakeTheory.IsGraphKunneth`: the formula on the windows of graphs.

## Main results

* `SatakeTheory.exists_isKunneth_of_pairing`: cohomology is monoidal for convolution by the Künneth
  isomorphism.
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows

open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

section Families

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  {space : ℕ → ℕ → V} {mult : MultFamily E space} {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)

variable (U obj) in
/-- Cohomology as classes on the windows of families. -/
abbrev FamilyLift := ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
  Abelian.Ext.{w} ((Φ.pull (U.terminal.from (space b c))).obj U.O) (obj A b c) n

/-- The tensorator of cohomology is the Künneth isomorphism of convolution: the inverse image of the
product of two classes along the multiplication of windows is the exterior product of the inverse
image `lift` of the first and the second. -/
structure IsKunneth (bottom : FamilyBottom P ρ γ U obj) (μ : (ρ.cohomology P γ).Monoidal)
    (lift : FamilyLift P ρ γ U obj) : Prop where
  /-- The unit spans the cohomology of the delta object. -/
  unit_bijective : Function.Bijective fun r : k => r • μ.toLaxMonoidal.ε.hom (1 : k)
  /-- The inverse image of a class is that of its product with the unit. -/
  lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    (ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ _) 0 b c
        (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
      (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ _) 0 b c (lift A b c x)
        (bottom (𝟙_ _) b (μ.toLaxMonoidal.ε.hom (1 : k)))
  /-- The inverse image along the multiplication is injective. -/
  injective : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective
    ((ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)
  /-- The formula for the product of two classes. -/
  pair_μ : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
    (ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c
        (bottom (A ⊗ B) c ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
      (ofFamilies U mult hom h psi he hn ha).box k A B 0 b c (lift A b c x) (bottom B b y)

variable {P ρ γ h he hn ha} in
theorem exists_isKunneth {bottom : FamilyBottom P ρ γ U obj}
    {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
    (hunit : Function.Bijective fun r : k => r • unit)
    (lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
      (ofFamilies U mult hom h psi he hn ha).cl k A b c)
    (hlift : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      (ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ _) 0 b c
          (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
        (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ _) 0 b c (lift A b c x)
          (bottom (𝟙_ _) b unit))
    (hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective
      ((ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (μ : (ρ.cohomology P γ).Monoidal) (hε : μ.toLaxMonoidal.ε.hom (1 : k) = unit)
    (hμ : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
      (ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c
          (bottom (A ⊗ B) c ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
        (ofFamilies U mult hom h psi he hn ha).box k A B 0 b c (lift A b c x) (bottom B b y)) :
    ∃ lift, IsKunneth P ρ γ h he hn ha bottom μ lift := by
  subst hε
  exact ⟨lift, hunit, hlift, hinj, hμ⟩

end Families

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

section Windows

variable [MonoidalCategory (ρ.SatakeCategory P)]
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  (hψ : IsUniversalPairing ρ P ψ)
  {psi : PsiFamily (systemMult ρ) (windowObj ρ P)} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)
  (hpsi : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
    HEq (psi A B a b c) (ψ A B a b c))

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The tensorator of cohomology is the Künneth isomorphism of convolution on the windows of
graphs. -/
abbrev IsGraphKunneth (μ : (ρ.cohomology P γ).Monoidal)
    (lift : FamilyLift (space := windowSpace ρ) P ρ γ (systemPoints k) (windowObj ρ P)) : Prop :=
  IsKunneth P ρ γ (isAssociativeMult_systemMult ρ) he hn ha (systemBottom P ρ γ hγ) μ lift

include hG hγ hdelta in
set_option linter.unusedSectionVars false in
-- this linter takes minutes on the statement
set_option maxHeartbeats 1600000 in
-- the inputs are read in the spelling of the system
/-- **Cohomology is monoidal by the Künneth isomorphism**, from transports of pairs, the
normalisation of the left unit, degrees, weights and exchange. -/
theorem exists_isKunneth_graph
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
    (hunit : Function.Bijective fun r : k => r • unit)
    (transport : HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ))
    (left_normalised : IsLeftNormalisedFamily P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit)
    (hdegree : FamilyAddsDegrees P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit)
    (hres : FamilyRestrictsWeights P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit)
    (hexchange : FamilyLiftsExchange P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit) :
    ∃ μ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (Λ →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) ∧
      ∃ lift, IsGraphKunneth P ρ γ hγ he hn ha μ lift := by
  have hi : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have hV : ∀ a b c e, IsIso ((smoothAssociatorSystem k).assocV (windowSpace ρ c e)
      (windowSpace ρ b c) (windowSpace ρ a b)) := fun _ _ _ _ => isIso_smoothAssocV _ _ _
  have hM : ∀ (A B D : ρ.SatakeCategory P) a b c e,
      IsIso ((smoothAssociatorSystem k).assocM (P := windowSpace ρ c e) (Q := windowSpace ρ b c)
        (R := windowSpace ρ a b) (windowObj ρ P A c e) (windowObj ρ P B b c)
        (windowObj ρ P D a b)) := fun _ _ _ _ _ _ _ => isIso_assocM _ _ _
  have hC : ∀ {Q R S : SmoothSpace k} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : S.Modules), IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
    fun g f h e K =>
      ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app K).isIso_hom
  have hK := KunnethBijective.pointInputs (systemPoints k) rfl HEq.rfl
    kunnethBijective_smoothExternalSystem exists_bound_of_quasicoherentModules
  refine (exists_centralDerivationData ρ (P := P) γ hγ (smoothAssociatorSystem k)
    carriesPairing_smoothAssociatorSystem (systemMult ρ) fun _ _ _ => rfl).elim
    fun c h => h.elim fun c₁ h => h.elim fun c₂ h => ?_
  exact exists_monoidal_cohomology_of_families_with hG P ρ γ hγ hdelta
    (isAssociativeMult_systemMult ρ) (psi := psi) (by exact he) (by exact hn) (by exact ha)
    (systemBottom P ρ γ hγ) unit quasicoherentModules
    (by exact fun hA hB => quasicoherentModules_ext hA hB) (by exact hK.1) (by exact hK.2)
    (by exact exists_quasicoherentModules_windowObj)
    (by exact fun f => exists_windowBottom_natural ρ γ hγ _ f)
    (by exact fun A => exists_bijective_windowBottom ρ γ hγ _ hG A) hunit
    (by exact transport) (by exact left_normalised) (by exact hdegree) c (by exact h.1) c₁ c₂
    (by with_reducible exact h.2.1) (by exact h.2.2.1) (by exact h.2.2.2.1) (by exact h.2.2.2.2.1)
    (by exact hres) (by exact hexchange)
    (Q := fun μ => ∃ lift, IsGraphKunneth P ρ γ hγ he hn ha μ lift)
    (by exact exists_isKunneth hunit)

include hG hdelta hψ hpsi in
/-- **Cohomology is monoidal by the Künneth isomorphism**, from a universal pairing with a
normalised left unit. -/
theorem exists_isKunneth_of_pairing
    (hleft : HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
        (systemBottom P ρ γ hγ) →
      ∀ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
        (Function.Bijective fun r : k => r • unit) →
        IsLeftNormalisedFamily P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
          (systemBottom P ρ γ hγ) unit) :
    ∃ μ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (Λ →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) ∧
      ∃ lift, IsGraphKunneth P ρ γ hγ he hn ha μ lift :=
  (exists_unit_of_pairing hG P ρ γ hγ hdelta hψ he hn ha hpsi).elim fun unit h =>
    (transports_weights_exchange_of_pairing ρ γ hγ he hn ha hG hψ hpsi).elim fun transport h' =>
      exists_isKunneth_graph P ρ γ hG hγ hdelta he hn ha unit h.1 transport
        (hleft transport unit h.1) h.2.2 (h' unit h.1 h.2.1).1 (h' unit h.1 h.2.1).2

end Windows

end SatakeTheory

end
