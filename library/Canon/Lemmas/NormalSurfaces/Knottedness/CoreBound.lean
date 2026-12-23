/-
How many codes the core of a compressed cut has.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCore

/-!
# The size of the core

The gaps outside the parallelity bundle start at two ends of each dart and at the bundles, and
each of these brings at most one gap for each dart. So the core has polynomially many codes in the
darts and the bundles, however large the numbers of points are.

## Main results

* `CompressedPattern.length_bundleSeeds_le`: the seeds are few.
* `PatternedComplex.Pattern.IsCompressedBy.length_coreCodes_le`: the core codes are few.
-/

namespace NormalSurfaces.Knottedness

open Finset

/-- The seeds are at most two for each dart and one for each bundle. -/
theorem CompressedPattern.length_bundleSeeds_le (m : CompressedPattern) :
    m.bundleSeeds.length ≤ 2 * m.table.length + m.2.2.length := by
  have hsum : ∑ d ∈ range m.table.length, (m.2.2.filter fun b => decide (b.dart = d)).length ≤
      m.2.2.length := by
    induction m.2.2 with
    | nil => simp
    | cons b l ih =>
      simp only [List.filter_cons, apply_ite List.length, List.length_cons]
      refine le_trans (sum_le_sum (g := fun d => (l.filter fun b => decide (b.dart = d)).length +
        if b.dart = d then 1 else 0) fun d _ => ?_) ?_
      · by_cases h : b.dart = d <;> simp [h]
      · rw [sum_add_distrib, sum_ite_eq]
        split_ifs <;> omega
  have hflat : ∀ n : ℕ, ((List.range n).flatMap fun d => ((0 :: m.countAt d ::
      (m.2.2.filter fun b => decide (b.dart = d)).map ArcBundle.first).filter fun i =>
        decide (i ≤ m.countAt d) && !m.isStripCode d i).map fun i => (d, i)).length ≤
      ∑ d ∈ range n, (2 + (m.2.2.filter fun b => decide (b.dart = d)).length) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, sum_range_succ]
      refine Nat.add_le_add ih ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      simp only [List.length_cons, List.length_map]
      omega
  refine (hflat _).trans ?_
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.mul_comm]
  exact Nat.add_le_add_left hsum _

namespace PatternedComplex.Pattern.IsCompressedBy

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern}

/-- **The core has few codes**, polynomially many in the darts and the bundles. -/
theorem length_coreCodes_le (h : P.IsCompressedBy m)
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    m.coreCodes.length ≤ 3 * ((2 * C.size + m.2.2.length) * C.size) := by
  refine m.length_coreCodes_le.trans (Nat.mul_le_mul_left 3 ?_)
  refine (h.length_le_of_isReached hedge (nodup_closeList _) fun g hg =>
    isReached_of_mem_iterate hg).trans ?_
  rw [h.length_table_eq]
  exact Nat.mul_le_mul_right _ (h.length_table_eq ▸ m.length_bundleSeeds_le)

end PatternedComplex.Pattern.IsCompressedBy

end NormalSurfaces.Knottedness
