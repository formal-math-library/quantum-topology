/-
The residual fields of two disjoint intervals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ResidualFields

/-!
# The residual fields of two disjoint intervals

An interval with one end of each kind has no residual fields, one with both ends in the
`B`-representation has some in the degrees `1` and `-2`, and so has their disjoint union.

## Main results

* `QuantisationTheory.BVBFV.DisjointUnion.nontrivial_residualFields_union`
* `QuantisationTheory.BVBFV.DisjointUnion.subsingleton_residualFields_union`
-/

open _root_.BVBFV _root_.BVBFV.IntervalModel _root_.BVBFV.IntervalEdge
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.DisjointUnion

/-- With both ends in the `B`-representation there is a residual field of degree one. -/
theorem nontrivial_residualFields_none : Nontrivial (ResidualFields none 1) := by
  let x := basesNone (one_ne_zero (α := ℝ)) 0 (0 : Fin 1)
  refine ⟨⟨residualA none 0 x, 0, fun h => ?_⟩⟩
  exact (basesNone (one_ne_zero (α := ℝ)) 0).ne_zero (0 : Fin 1)
    ((residualA_fst none 0 x (by simp)).symm.trans (congrFun (congrArg Prod.fst h) _))

/-- The two intervals have a residual field of degree one. -/
theorem nontrivial_residualFields_union :
    Nontrivial (ResidualFields (mixed.disjointUnion none) 1) := by
  obtain ⟨e, -⟩ := exists_residualFields_union mixed none
  have := nontrivial_residualFields_none
  exact (e 1).toEquiv.nontrivial

/-- The two intervals have no residual fields in degrees other than `1` and `-2`. -/
theorem subsingleton_residualFields_union {g : ℤ} (h₁ : g ≠ 1) (h₂ : g ≠ -2) :
    Subsingleton (ResidualFields (mixed.disjointUnion none) g) := by
  obtain ⟨e, -⟩ := exists_residualFields_union mixed none
  have := subsingleton_residualFields_mixed g
  have : Subsingleton (ResidualFields none g) := ⟨fun v w => Prod.ext
    (funext fun k => (subsingleton_cohomologyA_none fun h => h₁ (by have := k.2; omega)).elim _ _)
    (funext fun k => (subsingleton_cohomologyB_none fun h => h₂ (by have := k.2; omega)).elim _ _)⟩
  exact (e g).toEquiv.subsingleton

end QuantisationTheory.BVBFV.DisjointUnion

end
