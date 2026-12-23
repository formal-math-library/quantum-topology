import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Runs.ThreeShallow
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Runs.ThreeMiddle
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Runs.ThreeDeep

/-!
# The search from 3 chain edges at squared modulus at most `21 / 4` closes

Each entry of the table has all its children among the leaves and the entries of the next depth,
for the filters of the search on all sublists of a new depth.

## Main results

* `FarTopology.Subf.closesWith_fiveQuarterTableThree`: the table closes.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- **The table from 3 chain edges closes.** -/
theorem closesWith_fiveQuarterTableThree :
    closesWith 5 (closedFilters 5251 1000)
      (fun s => stillChain 3 (s.map LevelUnits.leftRows) ||
        listedLeaf 3 fiveQuarterResidualThree s)
      (chainState 3 :: fiveQuarterTableThree.map fun t => chainState 3 ++ t) = true := by
  refine closesWith_of_forall fun i hi => ?_
  change i < tableThree.length at hi
  have hlen : tableThree.length = 506 := by decide +kernel
  obtain h | h | h | h | h | h | h | h | h | h : i < 1 ∨
      1 ≤ i ∧ i < 5 ∨
      5 ≤ i ∧ i < 26 ∨
      26 ≤ i ∧ i < 154 ∨
      154 ≤ i ∧ i < 230 ∨
      230 ≤ i ∧ i < 401 ∨
      401 ≤ i ∧ i < 439 ∨
      439 ≤ i ∧ i < 474 ∨
      474 ≤ i ∧ i < 490 ∨
      490 ≤ i ∧ i < 506 := by omega
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_0 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_1 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_5 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_26 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_154 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_230 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_401 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_439 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_474 i (List.mem_range'_1.2 (by omega)))
  · exact entryCloses_of_closesThree (by omega)
      (closesThree_490 i (List.mem_range'_1.2 (by omega)))

end FarTopology.Subf
