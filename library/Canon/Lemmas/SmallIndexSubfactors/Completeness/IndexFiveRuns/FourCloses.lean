import Canon.Lemmas.SmallIndexSubfactors.Completeness.AffineLeaf
import Canon.Lemmas.SmallIndexSubfactors.Completeness.FiveDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.Four
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeaves
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The search from 4 chain edges at index five closes

Each state of the table has all its children among the leaves and the later states, checked by
the kernel.

## Main results

* `SmallIndexSubfactors.closesWith_fiveStatesFour`: the table closes.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- **The table from 4 chain edges closes.** -/
theorem closesWith_fiveStatesFour :
    closesWith 5 (searchFilters 5001 1000)
      (runLeaf 4 (fun j => decide (j < 4)) fun s => fiveDead fiveCertificatesFour 4 s ||
        (decide (4 < 4) && (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s)))
      (chainState 4 :: fiveStatesFour) = true := by
  simp only [searchFilters, fiveStatesFour, fiveBranchesFour, List.map, closesWith,
    entryCloses_inter_assocFilters 5 (normFilters 5001 1000)
      (assocFilters.inter (normFilters 5001 1000)) fun _ => rfl, Bool.and_eq_true,
    and_true]
  and_intros <;> decide +kernel

end SmallIndexSubfactors
