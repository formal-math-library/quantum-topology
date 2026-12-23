/-
Clusters of boundedly many moving points of the line.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Clusters of boundedly many moving points

A sequence of sets of boundedly many reals has a subsequence along which the points fall into
finitely many clusters: each stays within a bounded distance of a centre chosen among the points,
and the centres, in increasing order, drift infinitely far apart.

## Main results

* `FiniteSets.exists_clusters`: the subsequence with its centres.
-/

open Filter

namespace FiniteSets

/-- **Clusters.**  Sets of at most `K` reals have, along a subsequence, finitely many centres
drifting apart, to one of which each point stays boundedly close. -/
theorem exists_clusters {T : ℕ → Finset ℝ} {K : ℕ} (hT : ∀ n, (T n).card ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (m : ℕ) (c : Fin m → ℕ → ℝ) (R : ℝ),
      (∀ i n, c i n ∈ T (φ n)) ∧
      (∀ i j, i < j → Tendsto (fun n => c j n - c i n) atTop atTop) ∧
      ∀ n, ∀ t ∈ T (φ n), ∃ i, |t - c i n| ≤ R := by
  induction K generalizing T with
  | zero =>
    refine ⟨id, strictMono_id, 0, fun i => i.elim0, 0, fun i => i.elim0, fun i => i.elim0,
      fun n t ht => ?_⟩
    simp [Finset.card_eq_zero.1 (Nat.le_zero.1 (hT n))] at ht
  | succ K ih =>
    -- the points that are not largest
    have hlow : ∀ n, ((T n).filter fun t => ∃ t' ∈ T n, t < t').card ≤ K := fun n => by
      rcases (T n).eq_empty_or_nonempty with h | h
      · simp [h]
      · refine Nat.le_of_lt_succ ((Finset.card_lt_card ?_).trans_le (hT n))
        exact Finset.filter_ssubset.2 ⟨_, (T n).max'_mem h, fun ⟨t', ht', hlt⟩ =>
          hlt.not_ge ((T n).le_max' t' ht')⟩
    obtain ⟨φ, hφ, m, c, R, hc, hgap, hR⟩ := ih hlow
    have hcT : ∀ i n, c i n ∈ T (φ n) := fun i n => (Finset.mem_filter.1 (hc i n)).1
    by_cases H : ∀ B : ℕ, ∃ᶠ n in atTop, ∃ t ∈ T (φ n), ∀ i, B + max R 0 + c i n < t
    · -- a new centre
      obtain ⟨ψ, hψ, hψt⟩ := extraction_forall_of_frequently H
      choose t ht hlt using hψt
      refine ⟨φ ∘ ψ, hφ.comp hψ, m + 1, Fin.snoc (fun i n => c i (ψ n)) t, max R 0,
        fun i n => ?_, fun i j hij => ?_, fun n s hs => ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using ht n
        | cast i => simpa using hcT i (ψ n)
      · induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (lt_irrefl _)
          | cast i =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact tendsto_atTop_mono (fun n => by
              linarith [hlt n i, le_max_right R 0]) tendsto_natCast_atTop_atTop
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (Fin.le_last _).not_gt
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact (hgap i j (by simpa using hij)).comp hψ.tendsto_atTop
      · by_cases hs' : ∃ t' ∈ T (φ (ψ n)), s < t'
        · obtain ⟨i, hi⟩ := hR (ψ n) s (Finset.mem_filter.2 ⟨hs, hs'⟩)
          refine ⟨i.castSucc, ?_⟩
          rw [Fin.snoc_castSucc]
          exact hi.trans (le_max_left _ _)
        · simp only [not_exists, not_and, not_lt] at hs'
          have htop : ¬∃ t' ∈ T (φ (ψ n)), t n < t' := fun h => by
            obtain ⟨i, hi⟩ := hR (ψ n) (t n) (Finset.mem_filter.2 ⟨ht n, h⟩)
            linarith [(abs_le.1 hi).2, hlt n i, le_max_left R 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          simp only [not_exists, not_and, not_lt] at htop
          exact ⟨Fin.last m, by simp [le_antisymm (htop s hs) (hs' _ (ht n))]⟩
    · -- the largest point stays with the others
      simp only [not_forall, not_frequently, not_exists, not_and, not_lt] at H
      obtain ⟨B, hB⟩ := H
      obtain ⟨N, hN⟩ := eventually_atTop.1 hB
      refine ⟨fun n => φ (N + n), hφ.comp fun a b h => Nat.add_lt_add_left h N, m,
        fun i n => c i (N + n), B + max R 0, fun i n => hcT i _, fun i j hij => ?_,
        fun n s hs => ?_⟩
      · exact (hgap i j hij).comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
      · have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
        by_cases hs' : ∃ t' ∈ T (φ (N + n)), s < t'
        · obtain ⟨i, hi⟩ := hR (N + n) s (Finset.mem_filter.2 ⟨hs, hs'⟩)
          exact ⟨i, hi.trans (by linarith [le_max_left R 0])⟩
        · simp only [not_exists, not_and, not_lt] at hs'
          obtain ⟨i, hi⟩ := hN (N + n) (Nat.le_add_right N n) s hs
          refine ⟨i, abs_le.2 ⟨?_, by linarith⟩⟩
          linarith [hs' _ (hcT i (N + n)), le_max_right R 0]

end FiniteSets
