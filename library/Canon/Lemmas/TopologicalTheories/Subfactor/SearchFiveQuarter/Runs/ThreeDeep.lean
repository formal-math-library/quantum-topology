import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Runs.ThreeBlocks

/-!
# The table from 3 chain edges: entries 401 to 505

Each depth of the table is checked by the kernel in short ranges.

## Main results

* `FarTopology.Subf.closesThree_401`: the first of these ranges of entries.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- The entries from 401 to 438. -/
theorem closesThree_401 : ∀ i ∈ List.range' 401 38, closesThree 439 35 i = true := by
  rw [← List.all_eq_true, show List.range' 401 38 =
      ([(401, 20), (421, 18)] : List (ℕ × ℕ)).flatMap fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- The entries from 439 to 473. -/
theorem closesThree_439 : ∀ i ∈ List.range' 439 35, closesThree 474 16 i = true := by
  rw [← List.all_eq_true, show List.range' 439 35 =
      ([(439, 20), (459, 15)] : List (ℕ × ℕ)).flatMap fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- The entries from 474 to 489. -/
theorem closesThree_474 : ∀ i ∈ List.range' 474 16, closesThree 490 16 i = true := by
  rw [← List.all_eq_true]
  decide +kernel

/-- The entries from 490 to 505. -/
theorem closesThree_490 : ∀ i ∈ List.range' 490 16, closesThree 506 0 i = true := by
  rw [← List.all_eq_true]
  decide +kernel

end FarTopology.Subf
