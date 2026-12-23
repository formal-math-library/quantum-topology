import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Runs.ThreeBlocks

/-!
# The table from 3 chain edges: entries 230 to 400

Each depth of the table is checked by the kernel in short ranges.

## Main results

* `FarTopology.Subf.closesThree_230`: the first of these ranges of entries.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- The entries from 230 to 400. -/
theorem closesThree_230 : ∀ i ∈ List.range' 230 171, closesThree 401 38 i = true := by
  rw [← List.all_eq_true, show List.range' 230 171 =
      ([(230, 20), (250, 20), (270, 20), (290, 20), (310, 20), (330, 20), (350, 20),
        (370, 20), (390, 11)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

end FarTopology.Subf
