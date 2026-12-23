import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The class equation in rank at most five

For modular data with integral dimensions the squares `a x ^ 2` of the dimensions divide their
sum, the global dimension.  This file proves that the resulting equation has no solution on at
most five labels when the unit is the only label of dimension one:

* `ModularData.not_forall_sq_dvd_one_add_sum_sq`: there is no nonempty family of at most four
  natural numbers `f i ≥ 2` such that every `f i ^ 2` divides `1 + ∑ j, f j ^ 2`;
* `ModularData.not_forall_sq_dvd_sum_sq`: the same for a function on a set of labels with a
  unit.

For the proof let `a` be the largest of the numbers.  Then `1 + ∑ j, f j ^ 2 = (k + 1) * a ^ 2`
where `k ≤ 2`, by the size of the at most three other terms.  As `k + 1` is `2` or `3`, every
`f i` divides `a`, so it is `a` or at most half of it, and this contradicts the equation.
-/

namespace ModularData

open Finset

/-- A natural number whose square divides two or three times a square divides its root. -/
theorem dvd_of_sq_dvd_mul_sq {p x y : ℕ} (hp : p = 2 ∨ p = 3) (h : x ^ 2 ∣ p * y ^ 2) :
    x ∣ y := by
  obtain ⟨x', y', hcop, hx, hy⟩ := Nat.exists_coprime x y
  rcases Nat.eq_zero_or_pos (Nat.gcd x y) with hg | hg
  · rw [Nat.gcd_eq_zero_iff] at hg
    rw [hg.1, hg.2]
  have h1 : x' ^ 2 ∣ p * y' ^ 2 := by
    have h2 : x' ^ 2 * Nat.gcd x y ^ 2 ∣ p * y' ^ 2 * Nat.gcd x y ^ 2 := by
      have h3 : x' ^ 2 * Nat.gcd x y ^ 2 = x ^ 2 := by rw [← mul_pow, ← hx]
      have h4 : p * y' ^ 2 * Nat.gcd x y ^ 2 = p * y ^ 2 := by rw [mul_assoc, ← mul_pow, ← hy]
      rw [h3, h4]
      exact h
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hg 2) h2
  have h5 : x' ^ 2 ∣ p := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_right h1
  have h6 : x' ^ 2 ≤ 3 := by
    rcases hp with rfl | rfl
    · exact (Nat.le_of_dvd (by norm_num) h5).trans (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h5
  have h7 : x' ≤ 1 := by nlinarith
  have h8 : x' = 1 := by
    rcases Nat.eq_zero_or_pos x' with h0 | h0
    · rw [h0] at h5
      rcases hp with rfl | rfl <;> simp at h5
    · omega
  rw [hx, h8, one_mul]
  exact Nat.gcd_dvd_right x y

/-- **The class equation has no solution with at most four terms besides the unit.**  There is
no nonempty family of at most four natural numbers `f i ≥ 2` such that every `f i ^ 2` divides
`1 + ∑ j, f j ^ 2`. -/
theorem not_forall_sq_dvd_one_add_sum_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (hcard : s.card ≤ 4) (f : ι → ℕ) (hf : ∀ i ∈ s, 2 ≤ f i)
    (hdvd : ∀ i ∈ s, f i ^ 2 ∣ 1 + ∑ j ∈ s, f j ^ 2) : False := by
  classical
  -- the largest term `a`
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
  set a := f i₀ with ha
  have ha2 : 2 ≤ a := hf i₀ hi₀
  have ha4 : 4 ≤ a ^ 2 := by nlinarith
  set E := s.erase i₀ with hE
  have hEcard : E.card ≤ 3 := by
    rw [hE, card_erase_of_mem hi₀]
    omega
  have hsum : ∑ j ∈ s, f j ^ 2 = a ^ 2 + ∑ j ∈ E, f j ^ 2 := by
    rw [hE, ← add_sum_erase s (fun j => f j ^ 2) hi₀]
  have hEle : ∀ j ∈ E, f j ≤ a := fun j hj => hmax j (mem_of_mem_erase hj)
  have hE2 : ∀ j ∈ E, 2 ≤ f j := fun j hj => hf j (mem_of_mem_erase hj)
  -- `1 + T = k a²`
  obtain ⟨k, hk⟩ : a ^ 2 ∣ 1 + ∑ j ∈ E, f j ^ 2 := by
    have h1 := hdvd i₀ hi₀
    rw [hsum, ← ha, ← add_assoc, add_comm 1 (a ^ 2), add_assoc] at h1
    exact (Nat.dvd_add_right (dvd_refl _)).1 h1
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  -- the size of the terms gives `k ≤ 2`
  have hk2 : k ≤ 2 := by
    by_contra hk3
    have hk3' : 3 ≤ k := by omega
    have hT : a ^ 2 * 3 ≤ 1 + ∑ j ∈ E, f j ^ 2 := by
      rw [hk]
      exact Nat.mul_le_mul_left _ hk3'
    by_cases hall : ∀ j ∈ E, f j = a
    · have h1 : ∑ j ∈ E, f j ^ 2 = E.card * a ^ 2 := by
        rw [sum_congr rfl fun j hj => by rw [hall j hj], sum_const, smul_eq_mul]
      rw [h1] at hk
      have h2 : a ^ 2 ∣ 1 := by
        have h3 : a ^ 2 ∣ 1 + E.card * a ^ 2 := ⟨k, hk⟩
        exact (Nat.dvd_add_left (dvd_mul_left _ _)).1 h3
      have := Nat.le_of_dvd one_pos h2
      omega
    · obtain ⟨j₁, hj₁, hne⟩ : ∃ j ∈ E, f j ≠ a := by
        by_contra hcon
        exact hall fun j hj => by_contra fun hne => hcon ⟨j, hj, hne⟩
      have hlt : f j₁ + 1 ≤ a := by
        have := hEle j₁ hj₁
        omega
      have h1 : f j₁ ^ 2 + 3 ≤ a ^ 2 := by nlinarith
      have h2 : ∑ j ∈ E.erase j₁, f j ^ 2 ≤ (E.erase j₁).card • a ^ 2 :=
        sum_le_card_nsmul _ _ _ fun j hj =>
          Nat.pow_le_pow_left (hEle j (mem_of_mem_erase hj)) 2
      have h3 : (E.erase j₁).card ≤ 2 := by
        rw [card_erase_of_mem hj₁]
        omega
      have h4 : ∑ j ∈ E, f j ^ 2 = f j₁ ^ 2 + ∑ j ∈ E.erase j₁, f j ^ 2 :=
        (add_sum_erase E (fun j => f j ^ 2) hj₁).symm
      rw [smul_eq_mul] at h2
      have h5 : (E.erase j₁).card * a ^ 2 ≤ 2 * a ^ 2 := Nat.mul_le_mul_right _ h3
      omega
  -- so every term divides `a`
  have hF : 1 + ∑ j ∈ s, f j ^ 2 = (k + 1) * a ^ 2 := by
    rw [hsum, add_mul, one_mul, ← add_assoc, add_comm 1 (a ^ 2), add_assoc, hk, mul_comm]
    ring
  have hdiv : ∀ j ∈ E, f j ∣ a := fun j hj => by
    have h1 := hdvd j (mem_of_mem_erase hj)
    rw [hF] at h1
    exact dvd_of_sq_dvd_mul_sq (by omega) h1
  have hhalf : ∀ j ∈ E, f j ≠ a → 2 * f j ≤ a := fun j hj hne => by
    obtain ⟨c, hc⟩ := hdiv j hj
    have h2 := hE2 j hj
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · omega
      · omega
      · omega
    calc 2 * f j = f j * 2 := mul_comm _ _
      _ ≤ f j * c := Nat.mul_le_mul_left _ hc2
      _ = a := hc.symm
  -- split the terms into those equal to `a` and the others
  set E₁ := E.filter fun j => f j = a with hE₁
  set E₂ := E.filter fun j => ¬ f j = a with hE₂
  have hsplit : ∑ j ∈ E, f j ^ 2 = E₁.card * a ^ 2 + ∑ j ∈ E₂, f j ^ 2 := by
    rw [← sum_filter_add_sum_filter_not E (fun j => f j = a)]
    congr 1
    rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, smul_eq_mul]
  have hR : 4 * ∑ j ∈ E₂, f j ^ 2 ≤ 3 * a ^ 2 := by
    have h1 : ∑ j ∈ E₂, 4 * f j ^ 2 ≤ E₂.card • a ^ 2 :=
      sum_le_card_nsmul _ _ _ fun j hj => by
        have := hhalf j (mem_of_mem_filter j hj) (mem_filter.1 hj).2
        nlinarith
    have h2 : E₂.card ≤ 3 := (card_le_card (filter_subset _ _)).trans hEcard
    rw [smul_eq_mul, ← mul_sum] at h1
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hdR : a ^ 2 ∣ 1 + ∑ j ∈ E₂, f j ^ 2 := by
    have h1 : a ^ 2 ∣ E₁.card * a ^ 2 + (1 + ∑ j ∈ E₂, f j ^ 2) := by
      refine ⟨k, ?_⟩
      rw [← hk, hsplit]
      ring
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).1 h1
  have hle : a ^ 2 ≤ 1 + ∑ j ∈ E₂, f j ^ 2 := Nat.le_of_dvd (by omega) hdR
  have ha2' : a = 2 := by nlinarith
  have hE₂empty : E₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    have h1 := hhalf j (mem_of_mem_filter j hj) (mem_filter.1 hj).2
    have h2 := hE2 j (mem_of_mem_filter j hj)
    omega
  rw [hE₂empty, sum_empty, add_zero] at hdR
  have := Nat.le_of_dvd one_pos hdR
  omega

/-- The class equation `∑ x, a x ^ 2 = F` with `a x ^ 2 ∣ F` for all `x`, `a one = 1` and
`a x ≥ 2` for the other labels `x` has no solution on a set of at least two and at most five
labels. -/
theorem not_forall_sq_dvd_sum_sq {I : Type*} [Fintype I] [DecidableEq I] (one : I) (a : I → ℕ)
    (h2 : 2 ≤ Fintype.card I) (h5 : Fintype.card I ≤ 5) (hone : a one = 1)
    (ha : ∀ x, x ≠ one → 2 ≤ a x) (hdvd : ∀ x, a x ^ 2 ∣ ∑ y, a y ^ 2) : False := by
  have hsum : ∑ y, a y ^ 2 = 1 + ∑ y ∈ univ.erase one, a y ^ 2 := by
    rw [← add_sum_erase univ (fun y => a y ^ 2) (mem_univ one), hone, one_pow]
  have hcard : (univ.erase one).card = Fintype.card I - 1 := by
    rw [card_erase_of_mem (mem_univ one), card_univ]
  refine not_forall_sq_dvd_one_add_sum_sq (univ.erase one) ?_ (by omega) a
    (fun x hx => ha x (ne_of_mem_erase hx)) fun x _ => hsum ▸ hdvd x
  rw [← card_pos, hcard]
  omega

end ModularData
