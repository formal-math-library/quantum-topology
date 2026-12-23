import Canon.Lemmas.SmallIndexSubfactors.Completeness.AffineLeaf
import Canon.Lemmas.SmallIndexSubfactors.Completeness.FiveDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.Two
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeaves
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The search from 2 chain edges at index five closes

Each state of the table has all its children among the leaves and the later states, checked by
the kernel.

## Main results

* `SmallIndexSubfactors.closesWith_fiveStatesTwo`: the table closes.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- **The table from 2 chain edges closes.** -/
theorem closesWith_fiveStatesTwo :
    closesWith 5 (searchFilters 5001 1000)
      (runLeaf 2 (fun j => decide (j < 2)) fun s => fiveDead fiveCertificatesTwo 2 s ||
        (decide (2 < 4) && (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s)))
      (chainState 2 :: fiveStatesTwo) = true := by
  simp only [searchFilters, fiveStatesTwo, fiveBranchesTwo, List.map, closesWith,
    entryCloses_inter_assocFilters 5 (normFilters 5001 1000)
      (assocFilters.inter (normFilters 5001 1000)) fun _ => rfl, Bool.and_eq_true,
    and_true]
  and_intros <;> decide +kernel

end SmallIndexSubfactors
