/-
Cyclically reduced words in a cyclic subgroup of a free group.
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Cyclically reduced words in a cyclic subgroup

Non-empty cyclically reduced words stand for non-trivial elements, and a power of such a word
with positive exponent is reduced as it stands.  So two words whose elements have a common
positive power begin with the same letter.

## Main results

* `SkeinStructure.Guts.exists_head_eq_of_mem_zpowers`: of three such words in one cyclic subgroup
  two begin with the same letter.
-/

open Subgroup

namespace SkeinStructure.Guts

variable {α : Type*}

/-- The reduced word of a power of a cyclically reduced word is the word repeated. -/
theorem toWord_mk_pow [DecidableEq α] {L : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced L) (n : ℕ) :
    (FreeGroup.mk L ^ n).toWord = (List.replicate n L).flatten := by
  rw [FreeGroup.toWord_pow, FreeGroup.toWord_mk, h.isReduced.reduce_eq,
    (h.flatten_replicate n).isReduced.reduce_eq]

/-- A non-empty reduced word is not the unit. -/
theorem mk_ne_one [DecidableEq α] {L : List (α × Bool)} (h : FreeGroup.IsReduced L)
    (hne : L ≠ []) : FreeGroup.mk L ≠ 1 := by
  intro h1
  refine hne ?_
  rw [← h.reduce_eq, ← FreeGroup.toWord_mk, h1, FreeGroup.toWord_one]

/-- Cyclically reduced words with a common positive power begin with the same letter. -/
theorem head_eq_of_pow_eq [DecidableEq α] {L L' : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced L) (h' : FreeGroup.IsCyclicallyReduced L') {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : FreeGroup.mk L ^ a = FreeGroup.mk L' ^ b) :
    L.head? = L'.head? := by
  have e := congrArg FreeGroup.toWord he
  rw [toWord_mk_pow h, toWord_mk_pow h'] at e
  simpa [List.head?_flatten_replicate, ha, hb] using congrArg List.head? e

/-- **Of three cyclically reduced words in one cyclic subgroup two begin with the same letter.**
Two of the exponents have the same sign. -/
theorem exists_head_eq_of_mem_zpowers [DecidableEq α] {g : FreeGroup α}
    (L : Fin 3 → List (α × Bool)) (hne : ∀ i, L i ≠ [])
    (hred : ∀ i, FreeGroup.IsCyclicallyReduced (L i))
    (hg : ∀ i, FreeGroup.mk (L i) ∈ Subgroup.zpowers g) :
    ∃ i j, i ≠ j ∧ (L i).head? = (L j).head? := by
  choose k hk using fun i => mem_zpowers_iff.1 (hg i)
  have hk0 : ∀ i, k i ≠ 0 := fun i h0 =>
    mk_ne_one (hred i).isReduced (hne i) (by rw [← hk i, h0, zpow_zero])
  obtain ⟨i, j, hij, hsame⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i => decide (0 < k i)) (by simp)
  simp only [decide_eq_decide] at hsame
  refine ⟨i, j, hij, head_eq_of_pow_eq (hred i) (hred j) (a := (k j).natAbs) (b := (k i).natAbs)
    (Int.natAbs_ne_zero.2 (hk0 j)) (Int.natAbs_ne_zero.2 (hk0 i)) ?_⟩
  rw [← hk i, ← hk j, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 1
  rcases (hk0 i).lt_or_gt with hi | hi
  · have hj : k j < 0 := lt_of_le_of_ne (not_lt.1 fun h => hi.not_gt (hsame.2 h)) (hk0 j)
    rw [Int.ofNat_natAbs_of_nonpos hi.le, Int.ofNat_natAbs_of_nonpos hj.le]
    ring
  · rw [Int.natAbs_of_nonneg hi.le, Int.natAbs_of_nonneg (hsame.1 hi).le]
    ring

end SkeinStructure.Guts
