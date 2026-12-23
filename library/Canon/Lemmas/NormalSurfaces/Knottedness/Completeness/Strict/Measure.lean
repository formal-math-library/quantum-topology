/-
The pairs of bridges of core cells on one edge of a stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.StagePotential
import Mathlib.Tactic.Ring

/-!
# Bridge pairs

The potential of a stage can stay while bridges of core cells that are one edge of the stage fall
apart.  Their pairs are counted; there are polynomially many in the potential.  A run of sides of a
prism is joined by steps along rims and over edges between glued darts.

## Main definitions

* `PatternedComplex.GluedStep`: one step along a run of sides.
* `PatternedComplex.bridgePairs`: the pairs of core bridge darts on one edge.

## Main results

* `PatternedComplex.bridgePairs_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

open scoped Classical

variable (C : PatternedComplex)

/-- One step between glued darts: along a rim or over an edge. -/
def GluedStep (d e : Fin C.size) : Prop :=
  C.kind d = .glued ∧ C.kind e = .glued ∧ (e = C.next d ∨ e = C.flip d)

/-- The bridge darts of the core. -/
noncomputable def coreBridges : Finset (Fin C.size) :=
  {d | C.IsCore d ∧ C.IsBridge d}

/-- The pairs of core bridge darts on one edge. -/
noncomputable def edgePairs : Finset (Fin C.size × Fin C.size) :=
  {p ∈ C.coreBridges ×ˢ C.coreBridges | circleSetoid C.flip C.glue p.1 p.2}

/-- The number of pairs of core bridge darts on one edge. -/
noncomputable def bridgePairs : ℕ :=
  C.edgePairs.card

variable {C}

/-- Membership of the core bridge darts. -/
theorem mem_coreBridges {d : Fin C.size} : d ∈ C.coreBridges ↔ C.IsCore d ∧ C.IsBridge d := by
  simp [coreBridges]

/-- Membership of the pairs. -/
theorem mem_edgePairs {a b : Fin C.size} : (a, b) ∈ C.edgePairs ↔
    (C.IsCore a ∧ C.IsBridge a) ∧ (C.IsCore b ∧ C.IsBridge b) ∧
      circleSetoid C.flip C.glue a b := by
  simp [edgePairs, mem_coreBridges, and_assoc]

/-- Small core cells have few pairs beside the potential. -/
theorem bridgePairs_le (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) :
    C.bridgePairs ≤ 14400 * C.stagePotential ^ 2 := by
  have h : C.coreBridges.card ≤ 120 * C.stagePotential :=
    (Finset.card_le_card fun d hd => Finset.mem_filter.2
      ⟨Finset.mem_univ d, (mem_coreBridges.1 hd).1⟩).trans (card_coreDarts_le hw)
  refine ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)).trans ?_
  refine (Nat.mul_le_mul h h).trans_eq ?_
  ring

end NormalSurfaces.Knottedness.PatternedComplex
