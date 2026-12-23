/-
The boundary operator of an interacting theory satisfies its condition.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundarySquareZero

/-!
# Interactions whose boundary operator squares to zero

A state is a cocycle for the boundary operator, which has to square to zero. It does for every
gauge fixing if the interaction is unimodular and solves the classical master equation, and its
hidden faces vanish.

* `QuantisationTheory.BVBFV.boundaryOperatorSquaresToZero`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- **The boundary operator squares to zero** for a unimodular solution of the classical master
equation whose hidden faces vanish. -/
theorem boundaryOperatorSquaresToZero {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι} (c : ResidualBases gf)
    (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V c.gaugeData) :
    BoundaryOperatorSquaresToZero V c := fun _ hF hw =>
  FieldTheoryResults.BVBFV.boundaryOperator_boundaryOperator_eq_zero c hn hcme hV hhidden hF hw

end QuantisationTheory.BVBFV
