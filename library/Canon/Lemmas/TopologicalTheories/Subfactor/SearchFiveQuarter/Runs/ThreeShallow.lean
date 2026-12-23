import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Runs.ThreeBlocks

/-!
# The table from 3 chain edges: entries 0 to 229

Each depth of the table is checked by the kernel in short ranges.

## Main results

* `FarTopology.Subf.closesThree_0`: the first of these ranges of entries.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- The entries from 0 to 0. -/
theorem closesThree_0 : ∀ i ∈ List.range' 0 1, closesThree 1 4 i = true := by
  rw [← List.all_eq_true]
  decide +kernel

/-- The entries from 1 to 4. -/
theorem closesThree_1 : ∀ i ∈ List.range' 1 4, closesThree 5 21 i = true := by
  rw [← List.all_eq_true]
  decide +kernel

/-- The entries from 5 to 25. -/
theorem closesThree_5 : ∀ i ∈ List.range' 5 21, closesThree 26 128 i = true := by
  rw [← List.all_eq_true, show List.range' 5 21 =
      ([(5, 20), (25, 1)] : List (ℕ × ℕ)).flatMap fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- The entries from 26 to 153. -/
theorem closesThree_26 : ∀ i ∈ List.range' 26 128, closesThree 154 76 i = true := by
  rw [← List.all_eq_true, show List.range' 26 128 =
      ([(26, 20), (46, 20), (66, 20), (86, 20), (106, 20), (126, 20),
        (146, 8)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- The entries from 154 to 229. -/
theorem closesThree_154 : ∀ i ∈ List.range' 154 76, closesThree 230 171 i = true := by
  rw [← List.all_eq_true, show List.range' 154 76 =
      ([(154, 20), (174, 20), (194, 20), (214, 16)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

end FarTopology.Subf
