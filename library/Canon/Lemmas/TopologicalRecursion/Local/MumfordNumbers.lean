/-
Numbers with the Virasoro constraints of psi classes and Mumford's recursion solve the loop
equations.
-/
import Canon.Lemmas.TopologicalRecursion.Local.SeriesOfNumbers
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Numbers with Mumford's recursion

Let `Φ g M m` stand for the part of degree `M` of the integral over `M_(g,n)` of the classes
`ψ^(m i)` and of `exp (∑ a l u^l ch l)`, the Bernoulli numbers being absorbed in the coefficients
`a l`.  In degree `0` these obey the Virasoro constraints of the intersection numbers of psi
classes, and the degree rises by Mumford's formula for `ch l`.  Then they are a solution of the
local loop equations of `exp (∑ a l z^l)`.

## Main definitions

* `TopologicalRecursion.Local.chInsert`: the insertion of one Chern character.
* `TopologicalRecursion.Local.virasoroValue`: the Virasoro constraints.
* `TopologicalRecursion.Local.IsMumfordNumbers`.

## Main results

* `TopologicalRecursion.Local.IsMumfordNumbers.isLoopSolution`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Finset
open scoped Nat

/-- Two further points of heights `i` and `i'`, on a curve of genus one less or on two curves. -/
def pairInsert (Φ : ℕ → ℕ → Multiset ℕ → ℂ) (g M : ℕ) {n : ℕ} (K : Fin n → ℕ) (i i' : ℕ) : ℂ :=
  (if g = 0 then 0 else Φ (g - 1) M (i ::ₘ i' ::ₘ labels K univ)) +
    ∑ p ∈ range (g + 1), ∑ q ∈ range (M + 1), ∑ J : Finset (Fin n),
      Φ p q (i ::ₘ labels K J) * Φ (g - p) (M - q) (i' ::ₘ labels K Jᶜ)

/-- The insertion of the Chern character of degree `l` by Mumford's formula: one point more, less
one point raised, plus the half of the sum over the boundary. -/
def chInsert (Φ : ℕ → ℕ → Multiset ℕ → ℂ) (g M l : ℕ) {n : ℕ} (K : Fin n → ℕ) : ℂ :=
  Φ g M ((1 + l) ::ₘ labels K univ) -
      ∑ i, Φ g M ((K i + l) ::ₘ labels K (univ.erase i)) +
    1 / 2 * ∑ i ∈ range l, (-1) ^ i * pairInsert Φ g M K i (l - 1 - i)

/-- The Virasoro constraint of level `j`, the height of the first point, on numbers of psi
classes. -/
def virasoroValue (Φ : ℕ → Multiset ℕ → ℂ) (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j : ℕ) : ℂ :=
  -2 * ((2 * j + 1)‼ : ℕ) * Φ g (j ::ₘ labels K univ) +
    2 * ∑ i, (if 1 ≤ j + K i then
      ((2 * (j + K i) - 1)‼ : ℕ) / ((2 * K i - 1)‼ : ℕ) *
        Φ g ((j + K i - 1) ::ₘ labels K (univ.erase i)) else 0) +
    ∑ i ∈ range (j - 1), ((2 * i + 1)‼ : ℕ) * ((2 * (j - 2 - i) + 1)‼ : ℕ) *
      ((if g = 0 then 0 else Φ (g - 1) (i ::ₘ (j - 2 - i) ::ₘ labels K univ)) +
        ∑ p ∈ range (g + 1), ∑ J : Finset (Fin n),
          Φ p (i ::ₘ labels K J) * Φ (g - p) ((j - 2 - i) ::ₘ labels K Jᶜ)) +
    (if j = 0 ∧ g = 0 ∧ n = 2 then
      ∑ i, ∑ i' ∈ univ.erase i, if K i = 0 ∧ K i' = 0 then 1 else 0 else 0) +
    (if j = 1 ∧ g = 1 ∧ n = 0 then 1 / 4 else 0)

/-- The numbers are those of psi classes and of the Chern characters with the coefficients `a`. -/
structure IsMumfordNumbers (a : ℕ → ℂ) (Φ : ℕ → ℕ → Multiset ℕ → ℂ) : Prop where
  /-- A number lives in the degree `3 g - 3 + n`. -/
  homogeneous : ∀ g M m, Φ g M m ≠ 0 → M + m.sum + 3 = 3 * g + Multiset.card m
  /-- There are no unstable numbers. -/
  unstable : ∀ M m, Multiset.card m ≤ 2 → Φ 0 M m = 0
  /-- The Virasoro constraints in degree `0`. -/
  virasoro : ∀ (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j : ℕ),
    virasoroValue (fun g' => Φ g' 0) g K j = 0
  /-- Mumford's recursion in the degree. -/
  mumford : ∀ (g M : ℕ) {n : ℕ} (K : Fin n → ℕ),
    ((M : ℂ) + 1) * Φ g (M + 1) (labels K univ) =
      ∑ L ∈ range (M + 1), ((L : ℂ) + 1) * a (L + 1) * chInsert Φ g (M - L) (L + 1) K

/-- The modes are the double factorials. -/
theorem modeNum_natCast (i : ℕ) : modeNum i = ((2 * i + 1)‼ : ℕ) := by
  rw [modeNum, if_pos (by omega), Int.toNat_natCast, Nat.doubleFactorial_eq_prod_odd,
    Finset.prod_range_succ']
  push_cast
  simp [add_assoc, mul_add]

/-- The negative modes are the inverse double factorials. -/
theorem modeNum_neg (d : ℕ) : modeNum (-1 - d) = (-1) ^ d / ((2 * d - 1)‼ : ℕ) := by
  rw [modeNum, if_neg (by omega), show (-1 - (-1 - (d : ℤ))) = d by ring, Int.toNat_natCast]
  congr 1
  rcases d with _ | d
  · simp
  · rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega, Nat.doubleFactorial_eq_prod_odd,
      Finset.prod_range_succ']
    push_cast
    simp [add_assoc, mul_add]

/-- Every multiset is that of the labels of a tuple. -/
theorem exists_labels (m : Multiset ℕ) : ∃ (n : ℕ) (K : Fin n → ℕ), labels K univ = m :=
  ⟨m.toList.length, m.toList.get, by
    rw [labels, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

variable {a r : ℕ → ℂ} {Φ : ℕ → ℕ → Multiset ℕ → ℂ}

/-- The flow of a series of numbers with Mumford's recursion. -/
theorem IsMumfordNumbers.dU_seriesOfNumbers (h : IsMumfordNumbers a Φ) :
    dU (seriesOfNumbers Φ) = flowGen (seriesOfNumbers Φ) a 1 := by
  refine ext_coeffAt fun g M m => ?_
  obtain ⟨n, K, rfl⟩ := exists_labels m
  set S := seriesOfNumbers Φ with hS
  have hc : ∀ g' M' m', correlator S g' M' m' = Φ g' M' m' := fun g' M' m' => by
    rw [hS, correlator_seriesOfNumbers]
  rw [coeffAt_dTimes_dU, ← correlator, hc, h.mumford, flowGen, dTimes_uSum, coeffAt_uSum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [dTimes_smul, coeffAt_smul]
  congr 1
  have hq : (fun i => twist S (i + (L + 1)) 1) = fun i => (1 : ℂ) • twist S (i + (L + 1)) 1 :=
    funext fun i => (one_smul ℂ _).symm
  rw [gen, dTimes_add, coeffAt_add, hq, ← neg_one_smul ℂ (qSum _), dTimes_smul, coeffAt_smul,
    coeffAt_qSum_twist, dTimes_smul, coeffAt_smul, dTimes_sum, coeffAt_sum, chInsert]
  simp only [hc, one_mul, dTimes_smul, coeffAt_smul, coeffAt_twist_twist, pairInsert]
  ring

/-- The Virasoro constraints are the loop operators at `u = 0`. -/
theorem IsMumfordNumbers.coeff_loopOp_zero (h : IsMumfordNumbers a Φ) (hr : r 0 = 1) (j : ℕ)
    (e : Var →₀ ℕ) (he : e flowVar = 0) :
    MvPowerSeries.coeff e (loopOp (seriesOfNumbers Φ) r j 1) = 0 := by
  classical
  obtain ⟨n, K, hK⟩ := exists_labels (exponentTimes e)
  set g := e genusVar with hg
  have hne := multiplicityFactor_ne_zero (exponentTimes e)
  have he' : timesExponent g 0 (exponentTimes e) = e := by
    rw [hg, ← he, timesExponent_exponentTimes]
  refine (mul_eq_zero.1 ?_).resolve_left hne
  nth_rw 2 [← he']
  rw [← coeffAt_dTimes, ← hK, ← h.virasoro g K j]
  set S := seriesOfNumbers Φ with hS
  have hc : ∀ g' M' m', correlator S g' M' m' = Φ g' M' m' := fun g' M' m' => by
    rw [hS, correlator_seriesOfNumbers]
  have hlev : ∀ i, levelCoeff r j 0 i = modeNum i * modeNum ((j : ℤ) - 2 - i) := fun i => by
    simp [levelCoeff, hr]
  rw [loopOp, dTimes_uSum, coeffAt_uSum, zero_add, Finset.sum_range_one, Nat.sub_zero,
    dTimes_add, coeffAt_add, Nat.cast_zero, add_zero, dTimes_smul, coeffAt_smul, dTimes_hbar_mul,
    coeffAt_hbar_mul, dTimes_labels_one, quad, dTimes_add, coeffAt_add, dTimes_add, coeffAt_add,
    dTimes_sum, coeffAt_sum]
  simp only [dTimes_smul, coeffAt_smul, coeffAt_twist_twist, hc, Finset.sum_range_one,
    Nat.sub_zero, Nat.reduceAdd]
  have hlin : (fun d : ℕ => if 0 ≤ (j : ℤ) - 2 + 1 + d then
      (2 * (-1 : ℂ) ^ d * levelCoeff r j 0 (-1 - d)) • twist S ((j : ℤ) - 2 + 1 + d).toNat 1
        else 0) = fun d : ℕ =>
      (if 1 ≤ j + d then 2 * (((2 * (j + d) - 1)‼ : ℕ) : ℂ) / ((2 * d - 1)‼ : ℕ) else 0) •
        twist S (j + d - 1) 1 := by
    funext d
    rcases Nat.lt_or_ge (j + d) 1 with hd | hd
    · rw [if_neg (by omega), if_neg (by omega), zero_smul]
    · rw [if_pos (by omega), if_pos hd, show ((j : ℤ) - 2 + 1 + d).toNat = j + d - 1 by omega]
      congr 1
      rw [hlev, modeNum_neg, show (j : ℤ) - 2 - (-1 - d) = ((j + d - 1 : ℕ) : ℤ) by omega,
        modeNum_natCast, show 2 * (j + d - 1) + 1 = 2 * (j + d) - 1 by omega]
      have : ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
      linear_combination (2 * (((2 * (j + d) - 1)‼ : ℕ) : ℂ) / ((2 * d - 1)‼ : ℕ)) * this
  rw [hlin, coeffAt_qSum_twist]
  simp only [hc]
  rw [show ((j : ℤ) - 2 + 1).toNat = j - 1 by omega, virasoroValue]
  have hp : ∀ i ∈ range (j - 1), levelCoeff r j 0 (i : ℤ) =
      (((2 * i + 1)‼ : ℕ) : ℂ) * ((2 * (j - 2 - i) + 1)‼ : ℕ) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    rw [hlev, show (j : ℤ) - 2 - i = ((j - 2 - i : ℕ) : ℤ) by omega, modeNum_natCast,
      modeNum_natCast]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [hp i hi, show j - 1 - 1 - i = j - 2 - i by omega]]
  simp only [if_pos (show 1 ≤ j + 1 by omega), Nat.add_sub_cancel, Finset.mul_sum]
  rw [show 2 * 1 - 1 = 1 from rfl, Nat.doubleFactorial, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have hsq : coeffAt g 0 (dTimes (labels K univ) (if (j : ℤ) - 2 = -2 then
      levelCoeff r j 0 (-1) • (shiftedTime 0 * (shiftedTime 0 * 1)) else 0)) =
      if j = 0 ∧ g = 0 ∧ n = 2 then
        ∑ i, ∑ i' ∈ univ.erase i, if K i = 0 ∧ K i' = 0 then 1 else 0 else 0 := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [if_pos (by simp), dTimes_smul, coeffAt_smul, coeffAt_sq_time_zero, hlev]
      simp [modeNum_neg_one]
    · rw [if_neg (by omega), dTimes_zero_series, coeffAt_zero, if_neg fun hh => hj hh.1]
  have han : loopConst r j 0 *
      (if g = 0 then 0 else coeffAt (g - 1) 0 (if (univ : Finset (Fin n)) = ∅ then 1 else 0)) =
      if j = 1 ∧ g = 1 ∧ n = 0 then (1 / 4 : ℂ) else 0 := by
    by_cases hc : j = 1 ∧ g = 1 ∧ n = 0
    · obtain ⟨rfl, h1, rfl⟩ := hc
      simp [h1, loopConst, coeffAt_one]
    · rw [if_neg hc]
      split_ifs with h1 h2
      · simp
      · rw [coeffAt_one, loopConst]
        have hn : n = 0 := by simpa using congrArg Finset.card h2
        split_ifs <;> simp_all <;> omega
      · simp [coeffAt_zero]
  rw [hsq, han]
  push_cast
  rw [div_one]
  have hsum : (∑ i : Fin n, (if 1 ≤ j + K i then
      2 * (((2 * (j + K i) - 1)‼ : ℕ) : ℂ) / ((2 * K i - 1)‼ : ℕ) else 0) *
        Φ g 0 ((j + K i - 1) ::ₘ labels K (univ.erase i))) =
      ∑ i : Fin n, 2 * if 1 ≤ j + K i then (((2 * (j + K i) - 1)‼ : ℕ) : ℂ) /
        ((2 * K i - 1)‼ : ℕ) * Φ g 0 ((j + K i - 1) ::ₘ labels K (univ.erase i)) else 0 :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hsum]
  ring

/-- **Numbers with Mumford's recursion solve the loop equations** of `exp (∑ a l z^l)`. -/
theorem IsMumfordNumbers.isLoopSolution (h : IsMumfordNumbers a Φ) (hr : IsExpSeries a r) :
    IsLoopSolution r fun g m => Φ g (3 * g + Multiset.card m - m.sum - 3) m := by
  have hn : numbers (seriesOfNumbers Φ) =
      fun g m => Φ g (3 * g + Multiset.card m - m.sum - 3) m :=
    funext fun g => funext fun m => correlator_seriesOfNumbers _ _ _ _
  rw [← hn]
  refine isLoopSolution_numbers ?_ ?_ ?_
  · intro g M m hne
    rw [correlator_seriesOfNumbers] at hne
    exact h.homogeneous g M m hne
  · intro m hm
    rw [numbers, correlator_seriesOfNumbers, h.unstable _ m hm]
  · exact fun j => loopOp_one_eq_zero hr h.dU_seriesOfNumbers j fun e he =>
      h.coeff_loopOp_zero hr.zero j e he

end TopologicalRecursion.Local
