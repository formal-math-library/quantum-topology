/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Kunneth

/-!
# Convolution with the Künneth isomorphism

The Satake category of a connected reductive group is monoidal by convolution, with a universal
pairing on the windows of graphs, and cohomology is monoidal by the Künneth isomorphism.

## Main results

* `SatakeTheory.exists_isKunnethStructure`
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

section Structure

variable [MonoidalCategory (ρ.SatakeCategory P)]

/-- Classes of pairing that come from a universal pairing on all windows with large gaps. -/
def ComesFromUniversal (psi : PsiFamily (systemMult ρ) (windowObj ρ P)) : Prop :=
  ∃ ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n,
    IsUniversalPairing ρ P ψ ∧ ∀ A B, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (psi A B a b c) (ψ A B a b c)

/-- A universal pairing of the lifts of two objects on the windows of graphs. -/
structure GraphPairing where
  /-- The classes of the pairing. -/
  psi : PsiFamily (systemMult ρ) (windowObj ρ P)
  even : IsEvenFamily psi
  natural : IsNaturalFamily (windowHom ρ P) psi
  assoc : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi
  universal : ComesFromUniversal P ρ psi

/-- The monoidal structure of cohomology is the Künneth isomorphism of convolution. -/
def IsKunnethStructure (μ : (ρ.cohomology P γ).Monoidal) : Prop :=
  ∃ (Ψ : GraphPairing P ρ) (lift : _), IsGraphKunneth P ρ γ hγ Ψ.even Ψ.natural Ψ.assoc μ lift

end Structure

include hG hγ in
set_option maxHeartbeats 1600000 in
-- the monoidal structure of the closure is generalised in large terms
/-- **Convolution makes the Satake category monoidal, with cohomology monoidal by the Künneth
isomorphism.** -/
theorem exists_isKunnethStructure :
    ∃ _ : MonoidalCategory (ρ.SatakeCategory P),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
        MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)) ∧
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
        IsKunnethStructure P ρ γ hγ μ := by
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
  refine ⟨M, hclauses.1, hclauses.2.1, hclauses.2.2, ?_⟩
  refine (exists_isKunneth_of_pairing P ρ γ hG hγ hclauses.2.2 hψ he hn ha hpsi
      fun transport unit hu => isLeftNormalisedFamily_graph hG P ρ γ hγ he hn ha
        (satakeClosure hG ρ P U.product one hone β step hnat) hM.symm hfam hstep transport unit
          hu).imp fun μ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  exact ⟨⟨psi, he, hn, ha, ψ, hψ, hpsi⟩, h.2.2.2.2⟩

end SatakeTheory

end
