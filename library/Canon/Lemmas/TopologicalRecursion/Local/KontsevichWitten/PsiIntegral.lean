/-
The intersection numbers of psi classes have all the Virasoro constraints.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Recursion
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.Numbers
import Canon.Lemmas.TopologicalRecursion.Local.LabelSums

/-!
# The intersection numbers are the numbers of Kontsevich and Witten

`psiNumber` applies the Virasoro constraint at a largest height only.  The numbers
`wittenNumber` have it at every level, so the two families are equal, and with that the
constraints, the string and the dilaton equation hold for `psiNumber`.

## Main results

* `TopologicalRecursion.Local.psiNumber_eq_wittenNumber`.
* `TopologicalRecursion.Local.virasoroValue_psiNumber`.
* `TopologicalRecursion.Local.psiNumber_string`, `TopologicalRecursion.Local.psiNumber_dilaton`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Finset GromovWitten
open scoped Nat

variable {n : ℕ}

/-- **The intersection numbers are those of Kontsevich and Witten.** -/
theorem psiNumber_eq_wittenNumber (g : ℕ) (d : Multiset ℕ) :
    (psiNumber g d : ℂ) = wittenNumber g d := by
  classical
  suffices h : ∀ L g (d : Multiset ℕ), 3 * g + Multiset.card d = L →
      (psiNumber g d : ℂ) = wittenNumber g d from h _ g d rfl
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro g d hL
  by_cases hdim : d.sum + 3 = 3 * g + Multiset.card d
  swap
  · rw [psiNumber_eq_zero g d fun hh => hdim hh.2, wittenNumber_eq_zero hdim, Rat.cast_zero]
  by_cases hst : 2 < 2 * g + Multiset.card d
  swap
  · rw [psiNumber_eq_zero g d fun hh => hst hh.1, Rat.cast_zero]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact (wittenNumber_unstable (by omega)).symm
    · rw [Multiset.card_eq_zero.1 (show Multiset.card d = 0 by omega), wittenNumber_zero]
  by_cases h3 : g = 0 ∧ Multiset.card d = 3
  · obtain ⟨rfl, hc⟩ := h3
    obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hc
    simp at hdim
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rw [psiNumber_zero_three _ hc (by simp), wittenNumber_zero_three, Rat.cast_one]
  by_cases h1 : g = 1 ∧ Multiset.card d = 1
  · obtain ⟨rfl, hc⟩ := h1
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc
    simp at hdim
    subst hdim
    rw [psiNumber_one_one, wittenNumber_one_one]
    norm_num
  rw [psiNumber_eq g d hst hdim h3 h1]
  have hpos : 0 < Multiset.card d := by
    by_contra h0
    have : d.sum = 0 := by rw [Multiset.card_eq_zero.1 (by omega : Multiset.card d = 0)]; rfl
    omega
  have hmem := GromovWitten.sup_mem hpos
  set j := d.sup with hj
  obtain ⟨n, K, hK⟩ := exists_labels (d.erase j)
  have hd : d = j ::ₘ labels K univ := by rw [hK, Multiset.cons_erase hmem]
  have hcard : Multiset.card d = n + 1 := by rw [hd]; simp [card_labels]
  have hv := virasoroValue_wittenNumber g K j
  rw [virasoroValue, if_neg (fun hh => h3 ⟨hh.2.1, by omega⟩),
    if_neg (fun hh => h1 ⟨hh.2.1, by omega⟩), add_zero, add_zero, ← hd] at hv
  have hstep : (psiStep psiNumber g d : ℂ) =
      ((∑ i, if j + K i = 0 then 0 else (shiftWeight j (K i) : ℂ) *
          wittenNumber g ((j + K i - 1) ::ₘ labels K (univ.erase i))) +
        1 / 2 * ∑ a ∈ range (j - 1), ((2 * a + 1)‼ : ℂ) * ((2 * (j - 2 - a) + 1)‼ : ℕ) *
          ((if 0 < g then wittenNumber (g - 1) (a ::ₘ (j - 2 - a) ::ₘ labels K univ) else 0) +
            ∑ p ∈ range (g + 1), ∑ J : Finset (Fin n), wittenNumber p (a ::ₘ labels K J) *
              wittenNumber (g - p) ((j - 2 - a) ::ₘ labels K Jᶜ))) /
        ((2 * j + 1)‼ : ℕ) := by
    rw [psiStep, ← hj, ← hK, sum_map_labels K fun k m => if j + k = 0 then 0
      else shiftWeight j k * psiNumber g ((j + k - 1) ::ₘ m)]
    simp only [sum_map_antidiagonal_labels, powerset_univ]
    push_cast [apply_ite (fun x : ℚ => (x : ℂ))]
    congr 2
    · refine sum_congr rfl fun i _ => ?_
      split_ifs with hz
      · rfl
      · have := i.pos
        rw [ih _ (by simp [card_labels]; omega) g _ rfl]
    · congr 1
      refine sum_congr rfl fun a _ => ?_
      congr 1
      congr 1
      · split_ifs with hg
        · rw [ih _ (by simp [card_labels]; omega) (g - 1) _ rfl]
        · rfl
      · refine sum_congr rfl fun p hp => sum_congr rfl fun J _ => ?_
        rw [← compl_eq_univ_sdiff]
        have hp' := mem_range.1 hp
        have hc : J.card + Jᶜ.card = n := by simp
        by_cases hA : p = 0 ∧ J.card ≤ 1
        · obtain ⟨rfl, hJ⟩ := hA
          rw [psiNumber_eq_zero 0 (a ::ₘ labels K J) (by simp [card_labels]; omega),
            wittenNumber_unstable (by simp [card_labels]; omega), Rat.cast_zero, zero_mul,
            zero_mul]
        by_cases hB : g - p = 0 ∧ Jᶜ.card ≤ 1
        · obtain ⟨hgp, hJ⟩ := hB
          rw [hgp, psiNumber_eq_zero 0 ((j - 2 - a) ::ₘ labels K Jᶜ)
              (by simp [card_labels]; omega),
            wittenNumber_unstable (m := (j - 2 - a) ::ₘ labels K Jᶜ)
              (by simp [card_labels]; omega), Rat.cast_zero, mul_zero, mul_zero]
        rw [ih _ (by simp [card_labels]; omega) p _ rfl,
          ih _ (by simp [card_labels]; omega) (g - p) _ rfl]
  rw [hstep, div_eq_iff (Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne')]
  have e1 : ∀ i : Fin n, (if j + K i = 0 then 0 else (shiftWeight j (K i) : ℂ) *
      wittenNumber g ((j + K i - 1) ::ₘ labels K (univ.erase i))) =
      if 1 ≤ j + K i then ((2 * (j + K i) - 1)‼ : ℕ) / ((2 * K i - 1)‼ : ℕ) *
        wittenNumber g ((j + K i - 1) ::ₘ labels K (univ.erase i)) else 0 := fun i => by
    rcases Nat.eq_zero_or_pos (j + K i) with h0 | h0
    · rw [if_pos h0, if_neg (by omega)]
    · rw [if_neg h0.ne', if_pos (show 1 ≤ j + K i by omega), shiftWeight, show 2 * j + 2 * K i - 1 = 2 * (j + K i) - 1 by
        omega]
      push_cast
      rfl
  have e2 : ∀ a : ℕ, (if 0 < g then wittenNumber (g - 1) (a ::ₘ (j - 2 - a) ::ₘ labels K univ)
      else 0) = if g = 0 then 0 else wittenNumber (g - 1) (a ::ₘ (j - 2 - a) ::ₘ labels K univ) :=
    fun a => by split_ifs <;> first | rfl | (exfalso; omega)
  simp only [e1, e2]
  linear_combination (1 / 2 : ℂ) * hv

/-- **All the Virasoro constraints of the intersection numbers.** -/
theorem virasoroValue_psiNumber (g : ℕ) (K : Fin n → ℕ) (j : ℕ) :
    virasoroValue (fun g m => (psiNumber g m : ℂ)) g K j = 0 := by
  simpa only [psiNumber_eq_wittenNumber] using virasoroValue_wittenNumber g K j

/-- **The string equation.** -/
theorem psiNumber_string (g : ℕ) (d : Multiset ℕ) :
    psiNumber g (0 ::ₘ d) =
      (d.map fun k => if k = 0 then 0 else psiNumber g ((k - 1) ::ₘ d.erase k)).sum +
        if g = 0 ∧ d = {0, 0} then 1 else 0 := by
  classical
  obtain ⟨n, K, rfl⟩ := exists_labels d
  apply Rat.cast_injective (α := ℂ)
  rw [sum_map_labels K fun k m => if k = 0 then 0 else psiNumber g ((k - 1) ::ₘ m)]
  push_cast [psiNumber_eq_wittenNumber, apply_ite (fun x : ℚ => (x : ℂ))]
  rw [wittenNumber_string]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos (K i) with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h.ne', if_pos (show 1 ≤ K i by omega)]
  · refine if_congr ⟨fun ⟨hg, hn, hK⟩ => ⟨hg, ?_⟩, fun ⟨hg, hd⟩ => ?_⟩ rfl rfl
    · subst hn
      simp [labels, hK]
    · have hn : n = 2 := by simpa [card_labels] using congrArg Multiset.card hd
      refine ⟨hg, hn, fun i => ?_⟩
      have : K i ∈ labels K univ := Multiset.mem_map_of_mem K (mem_univ i)
      rw [hd] at this
      simpa using this

/-- **The dilaton equation.** -/
theorem psiNumber_dilaton (g : ℕ) (d : Multiset ℕ) :
    psiNumber g (1 ::ₘ d) = (2 * g - 2 + (Multiset.card d : ℚ)) * psiNumber g d +
      if g = 1 ∧ d = 0 then 1 / 24 else 0 := by
  obtain ⟨n, K, rfl⟩ := exists_labels d
  apply Rat.cast_injective (α := ℂ)
  push_cast [psiNumber_eq_wittenNumber, apply_ite (fun x : ℚ => (x : ℂ))]
  rw [wittenNumber_dilaton]
  simp [labels]

end TopologicalRecursion.Local
