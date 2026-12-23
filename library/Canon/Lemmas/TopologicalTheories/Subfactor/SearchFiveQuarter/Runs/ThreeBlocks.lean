/-
The test on the entries of the table from 3 chain edges.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Leaves
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Three
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.FastClosing
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The table from 3 chain edges: the test on an entry

The table is sorted by depth, so the children of an entry are looked for in the block of the next
depth.

## Main definitions

* `FarTopology.Subf.tableThree`: the table, the chain first.
* `FarTopology.Subf.closesThree`: the test on an entry.

## Main results

* `FarTopology.Subf.entryCloses_of_closesThree`: it implies that the entry closes.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The table of the search from 3 chain edges, the chain first. -/
def tableThree : List (List LevelUnits) :=
  chainState 3 :: fiveQuarterTableThree.map fun t => chainState 3 ++ t

/-- The children of the entry `i` are among the `n` entries from `lo` on, the states at which the
search stops and the dead states. -/
noncomputable def closesThree (lo n i : ℕ) : Bool :=
  closesInBlock 5 5251 1000
    (fun c => stillChain 3 (c.map LevelUnits.leftRows) || fiveQuarterDead 3 c)
    tableThree fiveQuarterResidualThree lo n i

/-- **The test on an entry.** -/
theorem entryCloses_of_closesThree {lo n i : ℕ} (hlo : i < lo) (h : closesThree lo n i = true) :
    entryCloses 5 (closedFilters 5251 1000)
      (fun s => stillChain 3 (s.map LevelUnits.leftRows) ||
        listedLeaf 3 fiveQuarterResidualThree s)
      (tableThree.drop (i + 1)) (tableThree.getD i []) = true :=
  entryCloses_of_closesInBlock hlo
    (fun c hc => by
      simp only [listedLeaf, Bool.or_eq_true] at hc ⊢
      exact hc.imp_right Or.inl)
    (fun c hc => by simp [listedLeaf, hc]) h

end FarTopology.Subf
