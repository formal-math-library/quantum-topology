/-
The insertions of Chern characters as a recursion of numbers.
-/
import Canon.Lemmas.TopologicalRecursion.Local.ChernInsertions
import Canon.Lemmas.TopologicalRecursion.Local.SeriesOfNumbers

/-!
# Numbers with insertions of Chern characters

For numbers `Ψ g c m`, with a genus, a multiset `c` of insertions `p` of `ch (2 p + 1)` and a
multiset `m` of heights, Mumford's formula for one insertion is `insertNumber`.  If it holds at
some element of every nonzero `c`, then it holds at every element.

## Main definitions

* `TopologicalRecursion.Local.insertNumber`: Mumford's formula on numbers.

## Main results

* `TopologicalRecursion.Local.coeffAt_dTimes_insertSeries`: it is the formula on series.
* `TopologicalRecursion.Local.insertNumber_cons_eq`: it holds at every element.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries SplitProduct

variable (b : ℕ → ℂ) (Ψ : ℕ → Multiset ℕ → Multiset ℕ → ℂ)

/-- The insertion of `ch (2 p + 1)`: one point more, less one point raised, plus half the sum over
the boundary. -/
def insertNumber (g p : ℕ) (c m : Multiset ℕ) : ℂ :=
  b p * (Ψ g c ((2 * p + 2) ::ₘ m) -
      (m.map fun k => Ψ g c ((k + (2 * p + 1)) ::ₘ m.erase k)).sum +
    1 / 2 * ∑ a ∈ Finset.range (2 * p + 1), (-1 : ℂ) ^ a *
      ((if 0 < g then Ψ (g - 1) c (a ::ₘ (2 * p - a) ::ₘ m) else 0) +
        ∑ g' ∈ Finset.range (g + 1), (c.antidiagonal.map fun u =>
          (m.antidiagonal.map fun q =>
            Ψ g' u.1 (a ::ₘ q.1) * Ψ (g - g') u.2 ((2 * p - a) ::ₘ q.2)).sum).sum))

/-- The series of the numbers, free of `u`. -/
def insertionFamily (c : Multiset ℕ) : Series :=
  seriesOfNumbers fun g M m => if M = 0 then Ψ g c m else 0

theorem coeffAt_dTimes_insertionFamily (g M : ℕ) (c m : Multiset ℕ) :
    coeffAt g M (dTimes m (insertionFamily Ψ c)) = if M = 0 then Ψ g c m else 0 :=
  correlator_seriesOfNumbers _ g M m

/-- The rule of Leibniz for a multiset of times. -/
theorem dTimes_mul (m : Multiset ℕ) (F H : Series) :
    dTimes m (F * H) = splitMul (fun e => dTimes e F) (fun e => dTimes e H) m := by
  induction m using Multiset.induction_on generalizing F H with
  | empty => simp
  | cons k m ih =>
    rw [← dTimes_dT, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dTimes_add, ih, ih,
      splitMul_cons, splitMul_comm (fun e => dTimes e H) fun e => dTimes e (dT k F)]
    simp only [dTimes_dT]

theorem dTimes_multiset_sum (m : Multiset ℕ) (s : Multiset Series) :
    dTimes m s.sum = (s.map (dTimes m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [dTimes_zero_series]
  | cons a s ih => simp [dTimes_add, ih]

theorem coeffAt_multiset_sum (g M : ℕ) (s : Multiset Series) :
    coeffAt g M s.sum = (s.map (coeffAt g M)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeffAt_zero]
  | cons a s ih => simp [coeffAt_add, ih]

/-- Derivatives of a sum over the shifted times at a multiset. -/
theorem dTimes_qSum (m : Multiset ℕ) (Y : ℕ → Series) :
    dTimes m (qSum Y) =
      qSum (fun d => dTimes m (Y d)) + (m.map fun k => dTimes (m.erase k) (Y k)).sum := by
  induction m using Multiset.induction_on generalizing Y with
  | empty => simp
  | cons k m ih =>
    rw [← dTimes_dT, pderiv_qSum, dTimes_add, ih, Multiset.map_cons, Multiset.sum_cons,
      Multiset.erase_cons_head]
    simp only [dTimes_dT]
    rw [Multiset.map_congr (f := fun x => dTimes ((k ::ₘ m).erase x) (Y x))
      (g := fun x => dTimes (k ::ₘ m.erase x) (Y x)) rfl
      fun x hx => by rw [Multiset.erase_cons_tail_of_mem hx]]
    abel

theorem multiset_sum_map_finsetSum {ι κ : Type*} (s : Multiset ι) (t : Finset κ)
    (f : ι → κ → ℂ) :
    (s.map fun x => ∑ y ∈ t, f x y).sum = ∑ y ∈ t, (s.map fun x => f x y).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Finset.sum_add_distrib]

variable {Ψ}

/-- The correlators of a product of two derivatives of the family. -/
theorem coeffAt_dTimes_splitMul (g M i j : ℕ) (c m : Multiset ℕ) :
    coeffAt g M (dTimes m (splitMul (fun e => dT i (insertionFamily Ψ e))
      (fun e => dT j (insertionFamily Ψ e)) c)) =
      if M = 0 then ∑ g' ∈ Finset.range (g + 1), (c.antidiagonal.map fun u =>
        (m.antidiagonal.map fun q => Ψ g' u.1 (i ::ₘ q.1) * Ψ (g - g') u.2 (j ::ₘ q.2)).sum).sum
      else 0 := by
  have hq : ∀ (u : Multiset ℕ × Multiset ℕ) (q : Multiset ℕ × Multiset ℕ),
      coeffAt g M (dTimes q.1 (dT i (insertionFamily Ψ u.1)) *
        dTimes q.2 (dT j (insertionFamily Ψ u.2))) =
      if M = 0 then ∑ g' ∈ Finset.range (g + 1),
        Ψ g' u.1 (i ::ₘ q.1) * Ψ (g - g') u.2 (j ::ₘ q.2) else 0 := by
    intro u q
    rw [coeffAt_mul]
    simp only [dTimes_dT, coeffAt_dTimes_insertionFamily]
    split_ifs with hM
    · subst hM
      simp
    · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x hx => ?_
      rcases eq_or_ne x 0 with rfl | h0
      · simp [hM]
      · simp [h0]
  have e : coeffAt g M (dTimes m (splitMul (fun e => dT i (insertionFamily Ψ e))
      (fun e => dT j (insertionFamily Ψ e)) c)) =
      (c.antidiagonal.map fun u => (m.antidiagonal.map fun q =>
        coeffAt g M (dTimes q.1 (dT i (insertionFamily Ψ u.1)) *
          dTimes q.2 (dT j (insertionFamily Ψ u.2)))).sum).sum := by
    simp only [splitMul, dTimes_multiset_sum, coeffAt_multiset_sum, Multiset.map_map,
      Function.comp_def, dTimes_mul]
  rw [e]
  simp only [hq]
  split_ifs with hM
  · simp only [multiset_sum_map_finsetSum]
  · simp

/-- Mumford's formula on series is the one on numbers. -/
theorem coeffAt_dTimes_insertSeries (g M p : ℕ) (c m : Multiset ℕ) :
    coeffAt g M (dTimes m (insertSeries b (insertionFamily Ψ) p c)) =
      if M = 0 then insertNumber b Ψ g p c m else 0 := by
  rw [insertSeries, dTimes_smul, coeffAt_smul, dTimes_add, coeffAt_add, ← neg_one_smul ℂ (qSum _),
    dTimes_smul, coeffAt_smul, dTimes_qSum, coeffAt_add, coeffAt_qSum, coeffAt_multiset_sum,
    dTimes_smul, coeffAt_smul, dTimes_sum, coeffAt_sum]
  simp only [dTimes_smul, coeffAt_smul, dTimes_add, coeffAt_add, dTimes_hbar_mul, coeffAt_hbar_mul,
    coeffAt_dTimes_splitMul, dTimes_dT, coeffAt_dTimes_insertionFamily, Multiset.map_map,
    Function.comp_def]
  have e : ∀ a, (2 * p - a) ::ₘ a ::ₘ m = a ::ₘ (2 * p - a) ::ₘ m := fun a =>
    Multiset.cons_swap _ _ _
  rcases eq_or_ne M 0 with rfl | hM
  · simp only [if_true, e, show 1 + (2 * p + 1) = 2 * p + 2 by omega]
    rcases eq_or_ne g 0 with rfl | hg
    · simp only [if_true, insertNumber, lt_irrefl, if_false]
      ring
    · simp only [if_neg hg, insertNumber, if_pos (Nat.pos_of_ne_zero hg)]
      ring
  · simp [hM]

variable {b}

/-- **Mumford's formula holds at every element** if it holds at one element of each multiset. -/
theorem insertNumber_cons_eq
    (h : ∀ c : Multiset ℕ, c ≠ 0 → ∃ p ∈ c, ∀ g m, Ψ g c m = insertNumber b Ψ g p (c.erase p) m)
    (g p : ℕ) (c m : Multiset ℕ) :
    Ψ g (p ::ₘ c) m = insertNumber b Ψ g p c m := by
  have hG : IsInsertionFamily b (insertionFamily Ψ) := by
    intro c' hc
    obtain ⟨q, hq, hΨ⟩ := h c' hc
    refine ⟨q, hq, ext_coeffAt fun g' M m' => ?_⟩
    rw [coeffAt_dTimes_insertionFamily, coeffAt_dTimes_insertSeries, hΨ]
  have e := congrArg (fun F => coeffAt g 0 (dTimes m F)) (hG.cons_eq p c)
  simpa [coeffAt_dTimes_insertionFamily, coeffAt_dTimes_insertSeries] using e

end TopologicalRecursion.Local
