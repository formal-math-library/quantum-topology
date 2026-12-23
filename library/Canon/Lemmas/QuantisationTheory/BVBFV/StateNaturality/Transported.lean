/-
The bases of one gauge fixing read in another.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transition

/-!
# Transported bases

Dual bases of the residual fields for one gauge fixing are dual for every other, as integrals of
closed forms see only their classes.  So the state of a second gauge fixing, in any of its bases,
read in the coordinates of bases for the first is its state in the transported bases.

## Main definitions

* `QuantisationTheory.BVBFV.transportedBases`: the same classes, for another gauge fixing.

## Main results

* `QuantisationTheory.BVBFV.comap_transition_feynmanState_transported`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- **The same bases of classes for another gauge fixing.** -/
def transportedBases (c : ResidualBases gf) (gf' : GaugeFixing P) : ResidualBases gf' where
  rank := c.rank
  basisA := c.basisA
  basisB := c.basisB
  duality p i j := by
    obtain ⟨D, hD⟩ := P.exists_cohomologyPairing (p : ℕ) (n + 1 - p)
    rw [← hD, gf'.classB_repB, gf'.classA_repA, ← c.duality p i j, ← hD, gf.classB_repB,
      gf.classA_repA]

variable {gf' : GaugeFixing P} {ι : Type}

/-- **The state of another gauge fixing in the coordinates of `c`** is its state in the transported
bases, whatever bases it is computed in. -/
theorem comap_transition_feynmanState_transported (c : ResidualBases gf)
    (c' : ResidualBases gf') (V : Interaction n P.M ι) :
    comap (c.transition ι c') (feynmanState V c'.gaugeData P.orientation P.boundaryOrientation) =
      feynmanState V (transportedBases c gf').gaugeData P.orientation P.boundaryOrientation := by
  have hext : ∀ {A B : GradedSpace.{0}} (L₁ L₂ : GradedMap A B 0),
      L₁.components = L₂.components → L₁ = L₂ := by
    rintro A B ⟨⟩ ⟨⟩ rfl
    rfl
  have h : c.transition ι c' = (transportedBases c gf').transition ι c' :=
    hext (A := c.gaugeData.variables ι) (B := c'.gaugeData.variables ι) _ _
      (funext fun i => by rcases i with ⟨_ | _, j, p, k⟩ | a <;> rfl)
  rw [h]
  exact comap_transition_feynmanState (transportedBases c gf') c' rfl rfl rfl
    (feynmanStateConverges (ResidualSpace.ofBases c') V)

/-- For its own gauge fixing the bases are unchanged. -/
theorem transportedBases_self (c : ResidualBases gf) : transportedBases c gf = c := rfl

end QuantisationTheory.BVBFV
