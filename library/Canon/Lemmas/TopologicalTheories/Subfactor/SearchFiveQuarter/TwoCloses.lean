import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Leaves
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.FastClosing
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Two
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The search from 2 chain edges at squared modulus at most `21 / 4` closes

Each state of the table has all its children under the closed filters among the leaves and the
later states, checked by the kernel on the pruned children in short ranges.

## Main results

* `FarTopology.Subf.closesWith_fiveQuarterTableTwo`: the table closes.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The leaves of the search from 2 chain edges. -/
private noncomputable def leafTwo (s : List LevelUnits) : Bool :=
  stillChain 2 (s.map LevelUnits.leftRows) || listedLeaf 2 fiveQuarterResidualTwo s

/-- The table of the search from 2 chain edges, the chain first. -/
private def tableTwo : List (List LevelUnits) :=
  chainState 2 :: fiveQuarterTableTwo.map fun t => chainState 2 ++ t

/-- The test on one entry of the table, by the pruned children. -/
private noncomputable def entryClosesTwo (i : ℕ) : Bool :=
  let s := tableTwo.getD i []
  leafTwo s || (fastChildren 5 5251 1000 s).all
    fun c => leafTwo c || (tableTwo.drop (i + 1)).any fun t => sameSizes c t && sameUpTo c t

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000 in
/-- Every entry of the table closes. -/
private theorem entryClosesTwo_all : ∀ i ∈ List.range' 0 82, entryClosesTwo i = true := by
  rw [← List.all_eq_true, show List.range' 0 82 =
      ([(0, 1), (1, 1), (2, 1), (3, 7), (10, 10), (20, 10), (30, 4), (34, 3), (37, 3), (40, 10),
        (50, 10), (60, 10), (70, 12)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- **The table from 2 chain edges closes.** -/
theorem closesWith_fiveQuarterTableTwo :
    closesWith 5 (closedFilters 5251 1000)
      (fun s => stillChain 2 (s.map LevelUnits.leftRows) ||
        listedLeaf 2 fiveQuarterResidualTwo s)
      (chainState 2 :: fiveQuarterTableTwo.map fun t => chainState 2 ++ t) = true := by
  refine closesWith_of_forall fun i hi => entryCloses_of_fast ?_
  have hlen : tableTwo.length = 82 := rfl
  change i < tableTwo.length at hi
  exact entryClosesTwo_all i (List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩)

end FarTopology.Subf
