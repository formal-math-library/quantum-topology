import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.MatchingReduction
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight

/-!
# The odd steps of the rational filtration by Y-graphs

An odd step of the filtration by the standard Y-graphs in the handlebody is spanned modulo the next
one by configurations of matchings of its slots, of which there are none, as their number is odd.
The bijection of classes carries this filtration to the one by embedded Y-claspers.

## Main results

* `Manifold3.yFiltration_two_mul_add_one_eq_add_two`
-/

noncomputable section

namespace Manifold3

open Canon Canon.BraidGroup

/-- An odd step of the rational filtration by Y-graphs equals the next one. -/
theorem yFiltration_two_mul_add_one_eq_add_two (n : ℕ) :
    yFiltration ℚ (2 * n + 1) = yFiltration ℚ (2 * n + 2) := by
  have hodd : yGraphFiltration ℚ (2 * n + 1) = yGraphFiltration ℚ (2 * n + 2) :=
    le_antisymm
      (yGraphFiltration_odd_le
        (respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration)
        (odd_two_mul_add_one n) (yGraphFiltration_le_span_insertionBrackets _))
      (antitone_yGraphFiltration (Nat.le_succ _))
  refine Submodule.map_injective_of_injective (f := Finsupp.lmapDomain ℚ ℚ
    HomologySphereClass.otherEquiv)
      (Finsupp.mapDomain_injective (M := ℚ) HomologySphereClass.otherEquiv.injective) ?_
  simpa only [Clasper.map_yFiltration_eq] using hodd

end Manifold3

end
