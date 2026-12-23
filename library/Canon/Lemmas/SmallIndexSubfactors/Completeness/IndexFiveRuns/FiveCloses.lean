import Canon.Lemmas.SmallIndexSubfactors.Completeness.AffineLeaf
import Canon.Lemmas.SmallIndexSubfactors.Completeness.FiveDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFiveRuns.Five
import Canon.Lemmas.SmallIndexSubfactors.Completeness.SquareLeaves
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# The search from 5 chain edges at index five closes

The certificates for the weights are checked first, each once, so that the test on a state only
looks it up among them. The entries of the table are then checked in short ranges, with the
children at an even depth computed one graph at a time.

## Main results

* `SmallIndexSubfactors.closesWith_fiveStatesFive`: the table closes on impossible states.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- The leaves of the search from 5 chain edges at index five, with the certified states looked
up. -/
private noncomputable def fiveLeafFive : List LevelUnits → Bool :=
  runLeaf 5 (fun j => decide (j < 5)) fun s =>
    (crossDead 5 s || quadDead 5 s || spokeYDead 5 s || (Nat.ble 1 5 && stableBreakDead 5 s) ||
      fiveCertificatesFive.any fun e => decide (e.1 = s)) ||
    (decide (5 < 4) && (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s))

/-- The table of the search from 5 chain edges, the chain first. -/
private def fiveTableFive : List (List LevelUnits) :=
  chainState 5 :: fiveStatesFive

/-- The test on one entry of the table, by the split children. -/
private noncomputable def entryClosesFive (i : ℕ) : Bool :=
  let s := fiveTableFive.getD i []
  fiveLeafFive s || (splitChildren 5 (normFilters 5001 1000) (searchFilters 5001 1000) s).all
    fun c => fiveLeafFive c || (fiveTableFive.drop (i + 1)).any (sameUpTo c)

/-- The test on the certificates from the `a`th on, `n` of them. -/
private def refutedFive (a n : ℕ) : Bool :=
  ((fiveCertificatesFive.drop a).take n).all fun e => weightRefuted 5 e.1 e.2

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000 in
/-- Every certificate refutes its state. -/
private theorem refutedFive_all : ∀ e ∈ fiveCertificatesFive, weightRefuted 5 e.1 e.2 = true := by
  rw [← List.all_eq_true,
    show fiveCertificatesFive =
        ([(0, 25), (25, 2), (27, 2), (29, 1), (30, 1), (31, 1), (32, 2), (34, 1), (35, 1),
          (36, 1), (37, 1), (38, 1)] : List (ℕ × ℕ)).flatMap
            fun c => (fiveCertificatesFive.drop c.1).take c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  simp only [← refutedFive.eq_def]
  and_intros <;> decide +kernel

-- The kernel checks take minutes in all.
set_option maxHeartbeats 4000000 in
/-- Every entry of the table closes. -/
private theorem entryClosesFive_all :
    ∀ i ∈ List.range' 0 117, entryClosesFive i = true := by
  rw [← List.all_eq_true, show List.range' 0 117 =
      ([(0, 8), (8, 6), (14, 6), (20, 4), (24, 3), (27, 3), (30, 3), (33, 3), (36, 4), (40, 20),
        (60, 2), (62, 2), (64, 2), (66, 3), (69, 9), (78, 10), (88, 7), (95, 1), (96, 1), (97, 1),
        (98, 1), (99, 1), (100, 8), (108, 9)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- **The search from 5 chain edges at index five closes.** -/
theorem closesWith_fiveStatesFive :
    closesWith 5 (searchFilters 5001 1000)
      (runLeaf 5 (fun j => decide (j < 5)) fun s => fiveDead fiveCertificatesFive 5 s ||
        (decide (5 < 4) && (aglLeaf s || a5Leaf s || a5DualLeaf s || s5Leaf s || s5DualLeaf s)))
      (chainState 5 :: fiveStatesFive) = true := by
  simp only [fiveDead, weightDead_eq_any refutedFive_all]
  refine closesWith_of_forall fun i hi => ?_
  have hlen : (chainState 5 :: fiveStatesFive).length = 117 := by
    simp [fiveStatesFive, fiveBranchesFive]
  rw [hlen] at hi
  rw [entryCloses_inter_assocFilters 5 (normFilters 5001 1000) (searchFilters 5001 1000)
    fun _ => rfl]
  exact entryClosesFive_all i (List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩)

end SmallIndexSubfactors
