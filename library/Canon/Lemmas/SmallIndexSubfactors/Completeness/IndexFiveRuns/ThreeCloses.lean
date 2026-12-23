import Canon.Lemmas.SmallIndexSubfactors.Completeness.AffineLeaf
import Canon.Lemmas.SmallIndexSubfactors.Completeness.FiveDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.Three
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeaves
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The search from 3 chain edges at index five closes

The entries of the table are checked in short ranges in the kernel, with the children at an
even depth computed one graph at a time.

## Main results

* `SmallIndexSubfactors.closesWith_fiveStatesThree`: the table closes on impossible states and
  the shapes of supertransitivity three.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- The leaves of the search from 3 chain edges at index five. -/
private noncomputable def fiveLeafThree : List LevelUnits → Bool :=
  runLeaf 3 (fun j => decide (j < 3)) fun s => fiveDead fiveCertificatesThree 3 s ||
    (decide (3 < 4) && (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s))

/-- The table of the search from 3 chain edges, the chain first. -/
private def fiveTableThree : List (List LevelUnits) :=
  chainState 3 :: fiveStatesThree

/-- The test on one entry of the table, by the split children. -/
private noncomputable def entryClosesThree (i : ℕ) : Bool :=
  let s := fiveTableThree.getD i []
  fiveLeafThree s || (splitChildren 5 (normFilters 5001 1000) (searchFilters 5001 1000) s).all
    fun c => fiveLeafThree c || (fiveTableThree.drop (i + 1)).any (sameUpTo c)

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000 in
/-- Every entry of the table closes. -/
private theorem entryClosesThree_all :
    ∀ i ∈ List.range' 0 117, entryClosesThree i = true := by
  rw [← List.all_eq_true, show List.range' 0 117 =
      ([(0, 9), (9, 9), (18, 5), (23, 4), (27, 9), (36, 9), (45, 9), (54, 9), (63, 9), (72, 9),
        (81, 5), (86, 3), (89, 1), (90, 4), (94, 5), (99, 9), (108, 4), (112, 5)] :
          List (ℕ × ℕ)).flatMap fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- **The search from 3 chain edges at index five closes.** -/
theorem closesWith_fiveStatesThree :
    closesWith 5 (searchFilters 5001 1000)
      (runLeaf 3 (fun j => decide (j < 3)) fun s => fiveDead fiveCertificatesThree 3 s ||
        (decide (3 < 4) && (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s)))
      (chainState 3 :: fiveStatesThree) = true := by
  refine closesWith_of_forall fun i hi => ?_
  have hlen : (chainState 3 :: fiveStatesThree).length = 117 := by
    simp [fiveStatesThree, fiveBranchesThree]
  rw [hlen] at hi
  rw [entryCloses_inter_assocFilters 5 (normFilters 5001 1000) (searchFilters 5001 1000)
    fun _ => rfl]
  exact entryClosesThree_all i (List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩)

end SmallIndexSubfactors
