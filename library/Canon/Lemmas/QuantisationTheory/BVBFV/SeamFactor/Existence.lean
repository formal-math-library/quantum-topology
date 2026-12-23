/-
Cancelling the pairs of the seam stays in the family of contractions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.CancelledBounds
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Cancel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.CrossIntegrable

/-!
# The rules of cancelling hold for any gauge fixings

For any gauge fixings of the two pieces, bases of their residual fields and interactions, the
contractions of the sums with marked variables are reached again after the pairs of the seam at a
residual coordinate of either piece are cancelled.  With this the fibre integral of the pairing
along the seam of the two states, hence the glued state, exists.

## Main results

* `QuantisationTheory.BVBFV.staysInFamily`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- **Cancelling stays in the family of contractions** of two pieces with a seam. -/
theorem staysInFamily (hn : n ≠ 0) (G : BoundaryGluing P₁ P₂ P) {gf₁ : GaugeFixing P₁}
    {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) {ι : Type}
    [Fintype ι] (V₁ : Interaction n P₁.M ι) (V₂ : Interaction n P₂.M ι) :
    GluedState.StaysInFamily G c₁ c₂ V₁ V₂ :=
  ⟨isReached_strippedLeft_contractionFamily hn (markedContractible G c₁ c₂ V₁ V₂)
      (markedCrossIntegrable G c₁ c₂ V₁ V₂),
    isReached_strippedRight_contractionFamily hn (markedContractible G c₁ c₂ V₁ V₂)
      (markedCrossIntegrable G c₁ c₂ V₁ V₂)⟩

end QuantisationTheory.BVBFV

end
