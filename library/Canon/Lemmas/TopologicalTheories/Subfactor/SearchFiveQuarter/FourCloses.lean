import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Four
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Leaves
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.FastClosing
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The search from 4 chain edges at squared modulus at most `21 / 4` closes

Each state of the table has all its children under the closed filters among the leaves and the
later states, checked by the kernel on the pruned children in short ranges.

## Main results

* `FarTopology.Subf.closesWith_fiveQuarterTableFour`: the table closes.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- The leaves of the search from 4 chain edges. -/
private noncomputable def leafFour (s : List LevelUnits) : Bool :=
  stillChain 4 (s.map LevelUnits.leftRows) || listedLeaf 4 fiveQuarterResidualFour s

/-- The table of the search from 4 chain edges, the chain first. -/
private def tableFour : List (List LevelUnits) :=
  chainState 4 :: fiveQuarterTableFour.map fun t => chainState 4 ++ t

/-- The test on one entry of the table, by the pruned children. -/
private noncomputable def entryClosesFour (i : ℕ) : Bool :=
  let s := tableFour.getD i []
  leafFour s || (fastChildren 5 5251 1000 s).all
    fun c => leafFour c || (tableFour.drop (i + 1)).any fun t => sameSizes c t && sameUpTo c t

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000 in
/-- Every entry of the table closes. -/
private theorem entryClosesFour_all : ∀ i ∈ List.range' 0 40, entryClosesFour i = true := by
  rw [← List.all_eq_true, show List.range' 0 40 =
      ([(0, 1), (1, 1), (2, 8), (10, 10), (20, 10), (30, 10)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- **The table from 4 chain edges closes.** -/
theorem closesWith_fiveQuarterTableFour :
    closesWith 5 (closedFilters 5251 1000)
      (fun s => stillChain 4 (s.map LevelUnits.leftRows) ||
        listedLeaf 4 fiveQuarterResidualFour s)
      (chainState 4 :: fiveQuarterTableFour.map fun t => chainState 4 ++ t) = true := by
  refine closesWith_of_forall fun i hi => entryCloses_of_fast ?_
  have hlen : tableFour.length = 40 := rfl
  change i < tableFour.length at hi
  exact entryClosesFour_all i (List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩)

end FarTopology.Subf
