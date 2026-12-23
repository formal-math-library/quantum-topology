/-
The sheaf of algebras attached to the quantum semi-invariants exists.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.ReductionSheaf
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantImage
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.GeneralLinear

/-!
# A sheaf of algebras attached to `R`

The sheaf of the graded algebra `R` is a sheaf of algebras attached to `R`, for every quiver,
dimension vector and parameters.

## Main results

* `ShortProofs.QuiverReductionTests.exists_isReductionSheaf`: that sheaf.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry QuantumGroup QuantumGroup.ReductiveDatum

namespace ShortProofs.QuiverReductionTests

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

variable (hℓ hℓ1 hq ξ θ) in
/-- Quantum Frobenius is compatible with the two reductions. -/
theorem frobeniusCompatible [Fintype Q.I₀] :
    QuiverSheaf.FrobeniusCompatible (d := d) hℓ hℓ1 hq ξ θ where
  central := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  fibre _ hz := QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hz
  semi _ _ hz := QuiverReduction.frobeniusEmbedding_mem_semiInvariants hℓ hℓ1 hq
    (fun w => isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
      (isFrobeniusOrder_gl hℓ hℓ1 hq (d w)))
    (fun _ hy => QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hy) hz

/-- **There is a sheaf of algebras attached to `R`.** -/
theorem exists_isReductionSheaf [Fintype Q.I₀] :
    ∃ (A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
      (ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A),
      IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι :=
  ⟨_, _, QuiverSheaf.isReductionSheaf_gradedSheaf (frobeniusCompatible hℓ hℓ1 hq ξ θ)⟩

end ShortProofs.QuiverReductionTests

end
