/-
The order parity of a cut curve as a sum over pairs of pieces, and sums over unordered pairs.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.OrderParity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Range

/-!
# The order parity as a sum over pairs of pieces

## Main statements

* `Surface.orderParity_ends_range`: the pairs within the pieces and the pairs between pieces.
* `Surface.nodup_ends_range`: the ends differ when they are given injectively.
* `Surface.sum_key_lt_eq`: a symmetric sum over unordered pairs does not depend on the order.
-/

open Classical

noncomputable section

namespace Surface

variable {F : Type*}

/-- The two ends of the piece `j`, whose successor enters at `σ (j + 1)`. -/
def rangeEnd (f : ℕ → F) (a b : ℕ → Fin 3) (σ : ℕ → ℝ) (j : ℕ) (k : Fin 2) : PieceEnd F :=
  if k = 0 then ((f j, a j), σ j) else ((f j, b j), 1 - σ (j + 1))

/-- The ends of consecutive pieces are listed pair by pair. -/
private theorem endsFrom_range' (f : ℕ → F) (a b : ℕ → Fin 3) (σ : ℕ → ℝ) (n k : ℕ) :
    endsFrom ((List.range' k n).map fun j => ((f j, a j, b j), σ j)) (σ (k + n)) =
      (List.range' k n).flatMap fun j => [rangeEnd f a b σ j 0, rangeEnd f a b σ j 1] := by
  induction n generalizing k with
  | zero => simp [endsFrom]
  | succ n ih =>
    have h := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at h
    rw [List.range'_succ, List.map_cons, endsFrom, h, List.flatMap_cons]
    have hn : nextPos ((List.range' (k + 1) n).map fun j => ((f j, a j, b j), σ j))
        (σ (k + (n + 1))) = σ (k + 1) := by
      cases n with
      | zero => simp [nextPos]
      | succ n => simp [List.range'_succ, nextPos]
    simp [hn, rangeEnd, startEnd, stopEnd]

/-- The ends of a curve given by sequences of steps and positions. -/
theorem ends_range {f : ℕ → F} {a b : ℕ → Fin 3} {σ : ℕ → ℝ} {m : ℕ} (hσ : σ m = σ 0) :
    ends ((List.range m).map fun j => ((f j, a j, b j), σ j)) =
      (List.range m).flatMap fun j => [rangeEnd f a b σ j 0, rangeEnd f a b σ j 1] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ends, endsFrom]
  rw [List.range_eq_range', ← endsFrom_range' f a b σ m 0, ends, zero_add, hσ]
  congr 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp [List.range'_succ, nextPos]

/-- The order parity splits into pairs within a piece and pairs between two pieces. -/
private theorem orderParity_flatMap (E : ℕ → Fin 2 → PieceEnd F) (n : ℕ) :
    orderParity ((List.range n).flatMap fun j => [E j 0, E j 1]) =
      (∑ j ∈ Finset.range n, endLT (E j 0) (E j 1)) +
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, ∑ k, ∑ l, endLT (E i k) (E j l) := by
  induction n with
  | zero => simp [orderParity]
  | succ n ih =>
    have hcross : ∀ q, crossParity ((List.range q).flatMap fun i => [E i 0, E i 1]) [E n 0, E n 1] =
        ∑ i ∈ Finset.range q, ∑ k, ∑ l, endLT (E i k) (E n l) := by
      intro q
      induction q with
      | zero => simp [crossParity]
      | succ q ihq =>
        rw [Finset.sum_range_succ, ← ihq, List.range_succ]
        simp [crossParity, List.flatMap_append, Fin.sum_univ_two]
    rw [List.range_succ, List.flatMap_append, orderParity_append, ih, List.flatMap_singleton,
      hcross, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [orderParity]
    abel

/-- **The order parity over pairs of pieces.** -/
theorem orderParity_ends_range {f : ℕ → F} {a b : ℕ → Fin 3} {σ : ℕ → ℝ} {m : ℕ}
    (hσ : σ m = σ 0) :
    orderParity (ends ((List.range m).map fun j => ((f j, a j, b j), σ j))) =
      (∑ j ∈ Finset.range m, endLT (rangeEnd f a b σ j 0) (rangeEnd f a b σ j 1)) +
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, ∑ k, ∑ l,
          endLT (rangeEnd f a b σ i k) (rangeEnd f a b σ j l) := by
  rw [ends_range hσ, orderParity_flatMap]

/-- The ends differ when the pairs of a piece and one of its two ends have different ends. -/
theorem nodup_ends_range {f : ℕ → F} {a b : ℕ → Fin 3} {σ : ℕ → ℝ} {m : ℕ} (hσ : σ m = σ 0)
    (h : ∀ i < m, ∀ j < m, ∀ k l, rangeEnd f a b σ i k = rangeEnd f a b σ j l → i = j ∧ k = l) :
    (ends ((List.range m).map fun j => ((f j, a j, b j), σ j))).Nodup := by
  rw [ends_range hσ, List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    intro he
    exact zero_ne_one (h i (List.mem_range.1 hi) i (List.mem_range.1 hi) 0 1 he).2
  · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj hij x hxi hxj
    have key : ∀ {q}, x ∈ [rangeEnd f a b σ q 0, rangeEnd f a b σ q 1] →
        ∃ k, x = rangeEnd f a b σ q k := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := key hxi
    obtain ⟨l, hl⟩ := key hxj
    exact hij.ne (h i (List.mem_range.1 hi) j (List.mem_range.1 hj) k l (hk.symm.trans hl)).1

/-- **A symmetric sum over unordered pairs does not depend on the order.** -/
theorem sum_key_lt_eq {ι : Type*} [Fintype ι] {K K' : Type*} [LinearOrder K] [LinearOrder K']
    (κ : ι → K) (κ' : ι → K') (hκ : Function.Injective κ) (hκ' : Function.Injective κ')
    (g : ι → ι → ZMod 2) (hg : ∀ x y, g x y = g y x) :
    (∑ x, ∑ y, if κ x < κ y then g x y else 0) = ∑ x, ∑ y, if κ' x < κ' y then g x y else 0 := by
  refine CharTwo.add_eq_zero.1 ?_
  simp only [← Finset.sum_add_distrib]
  -- what is left are the pairs which the two orders order differently
  set r : ι → ι → ZMod 2 := fun x y => if κ x < κ y ∧ κ' y < κ' x then g x y else 0 with hr
  have key : ∀ x y, (if κ x < κ y then g x y else 0) + (if κ' x < κ' y then g x y else 0) =
      r x y + r y x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [hr]
    simp only [hr, hg y x]
    rcases (hκ.ne hxy).lt_or_gt with h | h <;> rcases (hκ'.ne hxy).lt_or_gt with h' | h' <;>
      simp [h, h', h.not_gt, h'.not_gt, add_self_zmod_two]
  simp only [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => r y x), add_self_zmod_two]

end Surface
