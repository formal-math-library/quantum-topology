/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Convolution.GraphUniversal
import Canon.Lemmas.SatakeTheory.Convolution.MonoidalWitness
import Canon.Lemmas.SatakeTheory.Fibre.GraphAssembly
import Canon.Lemmas.SatakeTheory.Fibre.GraphFamiliesOfClosure
import Canon.Lemmas.SatakeTheory.Fibre.GraphLeftNormalised
import Canon.Lemmas.SatakeTheory.Fibre.GraphRealisation
import Canon.Lemmas.SatakeTheory.Fibre.OfPairing
import Canon.Lemmas.SatakeTheory.PairData.WindowReads

/-!
# Convolution with its families of classes

The monoidal structure of convolution on the Satake category comes with universal classes on the
graphs, and these are even, natural and associative on the windows. Cohomology is monoidal for it:
weights add, the cups are derivations and the exchange lifts.

## Main results

* `SatakeTheory.exists_convolution_families_cohomology`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H Λ) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

section Pairing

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

include hG hdelta hψ hpsi in
/-- **Cohomology is monoidal for a universal pairing**, when the left unit is normalised for every
spanning element of the cohomology of the unit. -/
theorem exists_monoidal_cohomology_of_universalPairing
    (hleft : HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
        (systemBottom P ρ γ hγ) →
      ∀ unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)),
        (Function.Bijective fun r : k => r • unit) →
        IsLeftNormalisedFamily P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
          (systemBottom P ρ γ hγ) unit) :
    ∃ _ : (ρ.cohomology P γ).Monoidal,
      (∀ wt : (ρ.cohomology P γ).Grading (Λ →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A :=
  (exists_unit_of_pairing hG P ρ γ hγ hdelta hψ he hn ha hpsi).elim fun unit h =>
    (transports_weights_exchange_of_pairing ρ γ hγ he hn ha hG hψ hpsi).elim fun transport h' =>
      (exists_monoidal_cohomology_graph hG P ρ γ hγ hdelta he hn ha unit h.1 transport
        (hleft transport unit h.1) h.2.2 (h' unit h.1 h.2.1).1 (h' unit h.1 h.2.1).2).imp
          fun _ h => h.2

end Pairing

include hG hγ in
set_option maxHeartbeats 1600000 in
-- the monoidal structure of the closure is generalised in large terms
/-- **Convolution with its families of classes and its monoidal cohomology.** -/
theorem exists_convolution_families_cohomology :
    ∃ _ : MonoidalCategory (ρ.SatakeCategory P),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
        MonoidalLinear k (ρ.SatakeCategory P)) ∧
      IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      (∃ (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
          Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
            ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)
        (psi : PsiFamily (systemMult ρ) (windowObj ρ P)),
        IsUniversalPairing ρ P ψ ∧ IsEvenFamily psi ∧ IsNaturalFamily (windowHom ρ P) psi ∧
        IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi ∧
        ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
          HEq (psi A B a b c) (ψ A B a b c)) ∧
      ∃ _ : (ρ.cohomology P γ).Monoidal,
        (∀ wt : (ρ.cohomology P γ).Grading (Λ →+ ℤ),
          (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
        (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
          (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
        ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
          Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
            (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A := by
  refine (nonempty_universal_graph hG ρ P isPentagon_smoothAssociatorSystem).elim fun U => ?_
  refine (exists_delta_unit hG U).elim fun one h => h.elim fun hone h => h.2.elim fun β => ?_
  refine (exists_hasNormalisedStep_graph hγ β (hasGraphStep hone hG U h.1 hγ)).elim
    fun step h' => h'.elim fun hnat hstep => ?_
  have hclauses := convolution_clauses hG U one hone β step hnat h.1
  have hfamilies := exists_graphFamilies_areFamiliesOfClosure ρ P
    (satakeClosure hG ρ P U.product one hone β step hnat)
  -- the monoidal structure is a variable, so that the kernel does not unfold it
  generalize hM : (satakeClosure hG ρ P U.product one hone β step hnat).monoidalCategory = M
    at hclauses hfamilies
  refine hfamilies.elim fun ψ h => h.elim fun psi h => ?_
  obtain ⟨⟨-, hψ, -⟩, he, hn, ha, hpsi, hfam⟩ := h
  exact ⟨M, hclauses.1, hclauses.2.2, hclauses.2.1, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩,
    exists_monoidal_cohomology_of_universalPairing hG P ρ γ hγ hclauses.2.2 hψ he hn ha hpsi
      fun transport unit hu => isLeftNormalisedFamily_graph hG P ρ γ hγ he hn ha
        (satakeClosure hG ρ P U.product one hone β step hnat) hM.symm hfam hstep transport unit hu⟩

end SatakeTheory

end
