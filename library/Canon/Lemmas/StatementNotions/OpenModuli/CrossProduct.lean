/-
Levels of subsets of an interval of numbers.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing

/-!
# Levels of subsets

A shuffle is a set `S` of steps; its level at `k` is the number of members of `S` below `k`.

## Main results

* `StatementNotions.OpenModuli.exists_lv_eq`: every level below the size of `S` is attained at a
  member.
-/

open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

namespace StatementNotions.OpenModuli

/-- Every level below the size of a set is the level of a member. -/
theorem exists_lv_eq {S : Finset ℕ} {n i : ℕ} (hS : S ⊆ Finset.range n) (hi : i < S.card) :
    ∃ k < n, k ∈ S ∧ EZ.lv S k = i := by
  have hn : ∃ x, i + 1 ≤ EZ.lv S x := ⟨n, by rw [EZ.lv_of_subset hS le_rfl]; exact hi⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hn = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hn
    rw [h] at this
    simp [EZ.lv] at this
  have h1 := Nat.find_spec hn
  have h2 := Nat.find_min hn (m := k) (by omega)
  rw [hk, EZ.lv_succ] at h1
  have hkS : k ∈ S := by
    by_contra h
    rw [if_neg h] at h1
    omega
  rw [if_pos hkS] at h1
  exact ⟨k, Finset.mem_range.1 (hS hkS), hkS, by omega⟩

end StatementNotions.OpenModuli
