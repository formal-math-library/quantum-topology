import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums over functions and sums over multiplicities

A sum over the functions `a` from `m` slots to a finite set `I`, of a term that only depends
on the numbers of slots sent to each element, is a sum over the families of multiplicities
with total `m`, with multinomial coefficients.
-/

namespace WKnot

open Finset

/-- The multiplicities of a function on one more slot: those of its restriction to the other
slots, and one more for the value on the first slot. -/
private theorem card_filter_cons {ι : Type*} [DecidableEq ι] {m : ℕ} (i : ι)
    (a : Fin m → ι) :
    (fun j => (univ.filter fun c => (Fin.cons i a : Fin (m + 1) → ι) c = j).card) =
      (fun j => (univ.filter fun c => a c = j).card) + Pi.single i 1 := by
  funext j
  simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
    Pi.single_apply]
  rw [add_comm]
  congr 1
  simp [eq_comm]

/-- The weight of a family of multiplicities with one more at `i`. -/
private theorem prod_pow_div_factorial_add_single {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (s : ι → ℚ) {i : ι} (hi : i ∈ I) (k : ι → ℕ) :
    ((k i : ℚ) + 1) * ∏ j ∈ I, s j ^ (k j + (Pi.single i 1 : ι → ℕ) j) /
        ((k j + (Pi.single i 1 : ι → ℕ) j).factorial : ℚ) =
      s i * ∏ j ∈ I, s j ^ k j / ((k j).factorial : ℚ) := by
  have key : ∀ j ∈ I, s j ^ (k j + (Pi.single i 1 : ι → ℕ) j) /
        ((k j + (Pi.single i 1 : ι → ℕ) j).factorial : ℚ) =
      (s j ^ k j / ((k j).factorial : ℚ)) * (if j = i then s i / ((k i : ℚ) + 1) else 1) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      have h1 : ((k j : ℚ) + 1) ≠ 0 := by positivity
      have h2 : ((k j).factorial : ℚ) ≠ 0 := by positivity
      simp only [Pi.single_eq_same, Nat.factorial_succ, pow_succ, if_true]
      push_cast
      field_simp
    · simp [hj]
  have h1 : ((k i : ℚ) + 1) ≠ 0 := by positivity
  rw [prod_congr rfl key, prod_mul_distrib, prod_ite_eq' I i, if_pos hi]
  field_simp

/-- A sum over the functions from `m` slots to `I` as a sum over the multiplicities. -/
theorem sum_piFinset_eq_sum_piAntidiag {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    [Module ℚ M] (I : Finset ι) (s : ι → ℚ) (m : ℕ) (h : (ι → ℕ) → M) :
    ∑ a ∈ Fintype.piFinset fun _ : Fin m => I,
        (∏ c, s (a c)) • h (fun i => (univ.filter fun c => a c = i).card) =
      (m.factorial : ℚ) • ∑ k ∈ piAntidiag I m,
        (∏ i ∈ I, s i ^ k i / (k i).factorial) • h k := by
  induction m generalizing h with
  | zero =>
    simp
    rfl
  | succ m ih =>
    -- split a function on `m + 1` slots into its first value and the rest
    have hsplit : ∑ a ∈ Fintype.piFinset fun _ : Fin (m + 1) => I,
          (∏ c, s (a c)) • h (fun i => (univ.filter fun c => a c = i).card) =
        ∑ i ∈ I, ∑ a ∈ Fintype.piFinset fun _ : Fin m => I,
          (s i * ∏ c, s (a c)) • h ((fun j => (univ.filter fun c => a c = j).card) +
            Pi.single i 1) := by
      rw [← sum_product']
      refine (sum_nbij' (fun p : ι × (Fin m → ι) => (Fin.cons p.1 p.2 : Fin (m + 1) → ι))
        (fun a => (a 0, Fin.tail a)) ?_ ?_ ?_ ?_ ?_).symm
      · rintro ⟨i, a⟩ hp
        simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
        intro c
        refine Fin.cases ?_ (fun c => ?_) c
        · simpa using hp.1
        · simpa using hp.2 c
      · intro a ha
        simp only [mem_product, Fintype.mem_piFinset] at ha ⊢
        exact ⟨ha 0, fun c => ha c.succ⟩
      · rintro ⟨i, a⟩ _
        simp
      · intro a _
        simp
      · rintro ⟨i, a⟩ _
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [card_filter_cons]
    rw [hsplit]
    -- the induction hypothesis for the other slots
    have hstep : ∀ i ∈ I, ∑ a ∈ Fintype.piFinset fun _ : Fin m => I,
          (s i * ∏ c, s (a c)) • h ((fun j => (univ.filter fun c => a c = j).card) +
            Pi.single i 1) =
        (m.factorial : ℚ) • ∑ k ∈ piAntidiag I (m + 1),
          ((k i : ℚ) * ∏ j ∈ I, s j ^ k j / ((k j).factorial : ℚ)) • h k := by
      intro i hi
      have := ih (fun k => s i • h (k + Pi.single i 1))
      simp only [smul_smul] at this
      simp only [mul_comm (s i)]
      rw [this]
      congr 1
      -- reindex by the family with one more at `i`
      have hne : ∑ k ∈ piAntidiag I (m + 1),
            ((k i : ℚ) * ∏ j ∈ I, s j ^ k j / ((k j).factorial : ℚ)) • h k =
          ∑ k ∈ (piAntidiag I (m + 1)).filter (fun k => k i ≠ 0),
            ((k i : ℚ) * ∏ j ∈ I, s j ^ k j / ((k j).factorial : ℚ)) • h k := by
        rw [sum_filter_of_ne]
        intro k _ hk hki
        apply hk
        simp [hki]
      rw [hne]
      refine sum_nbij' (fun k => k + (Pi.single i 1 : ι → ℕ))
        (fun k => k - (Pi.single i 1 : ι → ℕ)) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_piAntidiag] at hk ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [sum_add_distrib, hk.1, sum_pi_single', hi]
        · intro j hj
          by_cases hji : j = i
          · exact hji ▸ hi
          · exact hk.2 j (by simpa [hji] using hj)
        · simp
      · intro k hk
        simp only [mem_filter, mem_piAntidiag] at hk ⊢
        refine ⟨?_, ?_⟩
        · change ∑ j ∈ I, (k j - (Pi.single i 1 : ι → ℕ) j) = m
          have h1 : ∑ j ∈ I, (k j - (Pi.single i 1 : ι → ℕ) j) +
              ∑ j ∈ I, (Pi.single i 1 : ι → ℕ) j = ∑ j ∈ I, k j := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            by_cases hji : j = i
            · subst hji
              simp only [Pi.single_eq_same]
              have := hk.2
              omega
            · simp [hji]
          simp only [sum_pi_single', hi, if_true] at h1
          have h2 : ∑ j ∈ I, k j = m + 1 := hk.1.1
          rw [h2] at h1
          omega
        · intro j hj
          exact hk.1.2 j (fun h0 => hj (by simp [h0]))
      · intro k _
        funext j
        simp
      · intro k hk
        simp only [mem_filter] at hk
        funext j
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          have := hk.2
          omega
        · simp [hji]
      · intro k _
        have := prod_pow_div_factorial_add_single I s hi k
        simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
        rw [this, mul_comm]
    rw [sum_congr rfl hstep, ← smul_sum, sum_comm, Nat.factorial_succ]
    push_cast
    rw [mul_comm, mul_smul]
    congr 1
    rw [smul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_smul, ← sum_mul, smul_smul]
    congr 2
    rw [mem_piAntidiag] at hk
    rw [← Nat.cast_sum, hk.1]
    push_cast
    ring

end WKnot
