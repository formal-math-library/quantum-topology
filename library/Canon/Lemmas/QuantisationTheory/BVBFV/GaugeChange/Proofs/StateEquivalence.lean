/-
Equivalence up to a sign among the states of a BF-like theory.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.BasesChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Proofs.EquivalenceRelation
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation

/-!
# Equivalence up to a sign among the states of a theory

The states of a theory are formal functionals, symmetric in the letters of their composite fields,
and the boundary operator keeps such functionals if the interaction solves the classical master
equation, is unimodular and has no hidden faces.  So among these states equivalence up to a sign is
symmetric and transitive.

## Main results

* `QuantisationTheory.BVBFV.IsNormalisedFeynmanState.areEquivalentUpToSign_symm`
* `QuantisationTheory.BVBFV.IsNormalisedFeynmanState.areEquivalentUpToSign_trans`
-/

open BVBFV FieldTheoryResults.BVBFV StatementNotions.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.IsNormalisedFeynmanState

variable {n : ℕ} {P : PolarisedManifold n} {gf gf₁ gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {c : ResidualBases gf} {c₁ : ResidualBases gf₁} {c' : ResidualBases gf'}
  {Ψ Ψ₁ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- A normalised state is symmetric in the letters of its composite fields. -/
theorem isSymmetricFunctional (h : IsNormalisedFeynmanState V c c' Ψ) :
    IsSymmetricFunctional Ψ := by
  obtain ⟨e, z, -, rfl⟩ := eq_smul_transported h
  exact (isSymmetricFunctional_sumOverGraphs c gf').smul _

/-- **Among the states of a theory equivalence up to a sign is transitive.** -/
theorem areEquivalentUpToSign_trans (hn : n ≠ 0) (hΨ : IsNormalisedFeynmanState V c c Ψ)
    (hΨ₁ : IsNormalisedFeynmanState V c c₁ Ψ₁)
    (h₁ : AreEquivalentUpToSign c gf₁ V Set.univ Ψ Ψ₁)
    (h₂ : AreEquivalentUpToSign (transportedBases c gf₁) gf' V Set.univ Ψ₁ Ψ') :
    AreEquivalentUpToSign c gf' V Set.univ Ψ Ψ' :=
  h₁.trans hn hΨ.isSymmetricFunctional hΨ₁.isSymmetricFunctional h₂

/-- **Among the states of a theory equivalence up to a sign is symmetric**, if the interaction
solves the classical master equation, is unimodular and has no hidden faces. -/
theorem areEquivalentUpToSign_symm [DecidableEq ι] (hn : n ≠ 0) (hV : V.SatisfiesCME)
    (hu : V.IsUnimodular) (hf : HiddenFacesVanish V c.gaugeData)
    (hΨ : IsNormalisedFeynmanState V c c Ψ) (hΨ' : IsNormalisedFeynmanState V c c' Ψ')
    (h : AreEquivalentUpToSign c gf' V Set.univ Ψ Ψ') :
    AreEquivalentUpToSign (transportedBases c gf') gf V Set.univ Ψ' Ψ :=
  h.symm hn hΨ.isSymmetricFunctional hΨ'.isSymmetricFunctional fun F hF =>
    isSymmetricFunctional_boundaryOperator (ResidualSpace.ofBases c) hn hV hu hf (g := F) hF

end QuantisationTheory.BVBFV.IsNormalisedFeynmanState

end
