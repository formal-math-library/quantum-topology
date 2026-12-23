/-
The numbers that obey the Virasoro constraints.
-/
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.Symmetry
import Canon.Lemmas.TopologicalRecursion.Local.MumfordNumbers

/-!
# The numbers of Kontsevich and Witten

The symmetric solution of the loop equations gives numbers `wittenNumber g m` for a genus and a
multiset of heights with the Virasoro constraint at every level and all labels.  A family with
the constraints at a largest height alone and the same vanishing is this family, so every family
defined by the recursion at a largest height has all the constraints, whence string and dilaton.

## Main definitions

* `TopologicalRecursion.Local.wittenNumber`: the numbers.

## Main results

* `TopologicalRecursion.Local.virasoroValue_wittenNumber`: all the constraints.
* `TopologicalRecursion.Local.wittenNumber_string`, `TopologicalRecursion.Local.wittenNumber_dilaton`.
* `TopologicalRecursion.Local.eq_wittenNumber`: uniqueness.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp
open scoped Nat

/-- The derivative in the time `k` of the potential. -/
def wittenDeriv (k : ℕ) : Series :=
  (modeNum k)⁻¹ • wittenSeries k

theorem dT_wittenDeriv_comm (a b : ℕ) : dT a (wittenDeriv b) = dT b (wittenDeriv a) := by
  have h := oddDeriv_wittenSeries_comm a b
  rw [oddDeriv_apply, oddDeriv_apply] at h
  have ha := modeNum_natCast_ne_zero a
  have hb := modeNum_natCast_ne_zero b
  refine smul_right_injective Series (mul_ne_zero ha hb) ?_
  simp only [wittenDeriv, Derivation.map_smul, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one, mul_right_comm, mul_inv_cancel₀ ha, one_mul, h]

open Classical in
/-- The intersection number of genus `g` with the heights `m`. -/
def wittenNumber (g : ℕ) (m : Multiset ℕ) : ℂ :=
  if h : m = 0 then 0
  else coeffAt g 0 (dTimes (m.erase (Multiset.exists_mem_of_ne_zero h).choose)
    (wittenDeriv (Multiset.exists_mem_of_ne_zero h).choose))

theorem wittenNumber_zero (g : ℕ) : wittenNumber g 0 = 0 :=
  dif_pos rfl

theorem wittenNumber_cons (g k : ℕ) (m : Multiset ℕ) :
    wittenNumber g (k ::ₘ m) = coeffAt g 0 (dTimes m (wittenDeriv k)) := by
  classical
  have hne : k ::ₘ m ≠ 0 := Multiset.cons_ne_zero
  rw [wittenNumber, dif_neg hne]
  set s := (Multiset.exists_mem_of_ne_zero hne).choose with hs
  have hmem : s ∈ k ::ₘ m := (Multiset.exists_mem_of_ne_zero hne).choose_spec
  rcases eq_or_ne s k with e | e
  · rw [e, Multiset.erase_cons_head]
  · clear hs
    clear_value s
    obtain ⟨m', rfl⟩ : ∃ m', m = s ::ₘ m' :=
      Multiset.exists_cons_of_mem (by simpa [e] using hmem)
    rw [Multiset.cons_swap, Multiset.erase_cons_head, ← dTimes_dT m' k, ← dTimes_dT m' s,
      dT_wittenDeriv_comm]

/-- The numbers in degree zero. -/
def wittenDegreeNumber (g M : ℕ) (m : Multiset ℕ) : ℂ :=
  if M = 0 then wittenNumber g m else 0

/-- The potential. -/
def wittenPotential : Series :=
  seriesOfNumbers wittenDegreeNumber

theorem dT_wittenPotential (k : ℕ) : dT k wittenPotential = wittenDeriv k := by
  refine ext_coeffAt fun g M m => ?_
  rw [dTimes_dT, ← correlator, wittenPotential, correlator_seriesOfNumbers, wittenDegreeNumber]
  split_ifs with h
  · rw [h, wittenNumber_cons]
  · rw [coeffAt_dTimes]
    refine (mul_eq_zero_of_right _ (by_contra fun hne => h ?_)).symm
    have := (Submodule.smul_mem _ (modeNum k)⁻¹ (wittenSeries_mem_graded k) _ hne).1
    rwa [timesExponent_flowVar] at this

theorem correlator_wittenPotential (g : ℕ) (m : Multiset ℕ) :
    correlator wittenPotential g 0 m = wittenNumber g m := by
  rw [wittenPotential, correlator_seriesOfNumbers, wittenDegreeNumber, if_pos rfl]

/-- The series is the mode times the derivative of the potential. -/
theorem wittenSeries_eq (k : ℕ) : wittenSeries k = modeNum k • dT k wittenPotential := by
  rw [dT_wittenPotential, wittenDeriv, smul_smul,
    mul_inv_cancel₀ (modeNum_natCast_ne_zero k), one_smul]

/-- The inverse double factorial. -/
theorem invOdd_eq (d : ℕ) : invOdd d = (((2 * d - 1)‼ : ℕ) : ℂ)⁻¹ := by
  have h := modeNum_neg d
  rw [modeNum, if_neg (by omega), show (-1 - (-1 - (d : ℤ))) = d by ring, Int.toNat_natCast,
    div_eq_mul_inv, div_eq_mul_inv] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h

/-- **All the Virasoro constraints hold.** -/
theorem virasoroValue_wittenNumber (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j : ℕ) :
    virasoroValue wittenNumber g K j = 0 := by
  classical
  set S := wittenPotential with hS
  have hlin : shiftSum j wittenSeries = qSum (fun d => (if 1 ≤ j + d then
      (((2 * (j + d) - 1)‼ : ℕ) : ℂ) / ((2 * d - 1)‼ : ℕ) else 0) • twist S (j + d - 1) 1) +
      wittenSeries j := by
    rw [shiftSum, timeSum]
    congr 1
    · congr 1
      funext d
      rcases Nat.lt_or_ge (j + d) 1 with hd | hd
      · rw [if_neg (by omega), zero_smul, extZero_of_neg _ (by omega), smul_zero]
      · rw [if_pos hd, show (j : ℤ) + d - 1 = ((j + d - 1 : ℕ) : ℤ) by omega, extZero_natCast,
          wittenSeries_eq, twist_one, smul_smul, invOdd_eq, modeNum_natCast,
          show 2 * (j + d - 1) + 1 = 2 * (j + d) - 1 by omega, inv_mul_eq_div]
    · rw [show (j : ℤ) + ((1 : ℕ) : ℤ) - 1 = j by simp, extZero_natCast]
      simp [invOdd]
  have hpair : hbar * pairSum j (fun a b => oddDeriv a (wittenSeries b)) +
      pairSum j (fun a b => wittenSeries a * wittenSeries b) =
      ∑ a ∈ Finset.range (j - 1), (modeNum a * modeNum ((j - 2 - a : ℕ) : ℤ)) •
        twist S a (twist S (j - 2 - a) 1) := by
    rw [pairSum, pairSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [oddDeriv_apply, wittenSeries_eq, wittenSeries_eq, Derivation.map_smul, twist_one, twist,
      smul_add, smul_smul, mul_smul_comm, smul_mul_smul_comm]
  have h := wittenStep_wittenSeries j
  rw [wittenStep, hlin, hpair] at h
  have h0 : (1 / 2 : ℂ) • (∑ a ∈ Finset.range (j - 1),
      (modeNum a * modeNum ((j - 2 - a : ℕ) : ℤ)) • twist S a (twist S (j - 2 - a) 1)) +
      qSum (fun d => (if 1 ≤ j + d then
        (((2 * (j + d) - 1)‼ : ℕ) : ℂ) / ((2 * d - 1)‼ : ℕ) else 0) • twist S (j + d - 1) 1) +
      wittenBase j = 0 := by
    linear_combination h
  have hbase : coeffAt g 0 (dTimes (labels K Finset.univ) (wittenBase j)) =
      (if j = 0 ∧ g = 0 ∧ n = 2 then
        ∑ i, ∑ i' ∈ Finset.univ.erase i, if K i = 0 ∧ K i' = 0 then (1 : ℂ) else 0 else 0) / 2 +
      (if j = 1 ∧ g = 1 ∧ n = 0 then 1 / 4 else 0) / 2 := by
    rw [wittenBase]
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
    · rw [if_pos rfl, dTimes_smul, coeffAt_smul, show (X (timeVar 0) : Series) * X (timeVar 0) =
        shiftedTime 0 * (shiftedTime 0 * 1) by simp [shiftedTime], coeffAt_sq_time_zero]
      simp only [true_and, if_neg (show ¬((0 : ℕ) = 1 ∧ g = 1 ∧ n = 0) by omega)]
      ring
    · rw [if_neg (by omega), if_pos rfl, dTimes_smul, coeffAt_smul, ← mul_one hbar,
        dTimes_hbar_mul, coeffAt_hbar_mul, dTimes_labels_one,
        if_neg (show ¬((1 : ℕ) = 0 ∧ g = 0 ∧ n = 2) by omega)]
      by_cases hc : g = 1 ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := hc
        simp [coeffAt_one]
        norm_num
      · rw [if_neg (show ¬((1 : ℕ) = 1 ∧ g = 1 ∧ n = 0) from fun hh => hc hh.2)]
        split_ifs with h1 h2
        · simp
        · rw [coeffAt_one]
          have hn : n = 0 := by simpa using congrArg Finset.card h2
          rw [if_neg fun hh => hc ⟨by omega, hn⟩]
          simp
        · simp [coeffAt_zero]
    · rw [if_neg (by omega), if_neg (by omega), dTimes_zero_series, coeffAt_zero,
        if_neg (fun hh => by omega), if_neg (fun hh => by omega)]
      simp
  have h1 := congrArg (fun F => coeffAt g 0 (dTimes (labels K Finset.univ) F)) h0
  simp only [dTimes_add, dTimes_smul, dTimes_sum, dTimes_zero_series, coeffAt_add, coeffAt_smul,
    coeffAt_sum, coeffAt_zero, coeffAt_twist_twist, coeffAt_qSum_twist, hbase, hS,
    correlator_wittenPotential, zero_add, Finset.sum_range_one, Nat.sub_zero,
    modeNum_natCast] at h1
  rw [if_pos (show 1 ≤ j + 1 by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    show 2 * 1 - 1 = 1 from rfl, show j + 1 - 1 = j by omega, show ((1‼ : ℕ) : ℂ) = 1 by norm_num,
    div_one] at h1
  have e : ∀ i : Fin n, (if 1 ≤ j + K i then
      (((2 * (j + K i) - 1)‼ : ℕ) : ℂ) / ((2 * K i - 1)‼ : ℕ) else 0) *
        wittenNumber g ((j + K i - 1) ::ₘ labels K (Finset.univ.erase i)) =
      if 1 ≤ j + K i then (((2 * (j + K i) - 1)‼ : ℕ) : ℂ) / ((2 * K i - 1)‼ : ℕ) *
        wittenNumber g ((j + K i - 1) ::ₘ labels K (Finset.univ.erase i)) else 0 :=
    fun i => by split_ifs <;> simp
  simp only [e] at h1
  rw [virasoroValue]
  linear_combination 2 * h1

/-- The numbers vanish off the degree `3 g - 3 + n`. -/
theorem wittenNumber_eq_zero {g : ℕ} {m : Multiset ℕ}
    (h : m.sum + 3 ≠ 3 * g + Multiset.card m) : wittenNumber g m = 0 := by
  rcases Multiset.empty_or_exists_mem m with rfl | ⟨k, hk⟩
  · exact wittenNumber_zero g
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [wittenNumber_cons, coeffAt_dTimes]
  refine mul_eq_zero_of_right _ (by_contra fun hne => h ?_)
  have hw : weight varExcess (timesExponent g 0 m) =
      (m.sum : ℤ) - Multiset.card m - 3 * g := by
    clear hk h hne
    induction m using Multiset.induction with
    | empty => simp [timesExponent, weight_single, varExcess]; ring
    | cons x m ih =>
      rw [timesExponent_cons, map_add, ih, weight_single, one_smul,
        show varExcess (timeVar x) = (x : ℤ) - 1 from rfl]
      simp
      ring
  have := (Submodule.smul_mem _ (modeNum k)⁻¹ (wittenSeries_mem_graded k) _ hne).2
  rw [hw] at this
  simp
  omega

/-- There are no unstable numbers. -/
theorem wittenNumber_unstable {m : Multiset ℕ} (h : Multiset.card m ≤ 2) :
    wittenNumber 0 m = 0 := by
  rcases Multiset.empty_or_exists_mem m with rfl | ⟨k, hk⟩
  · exact wittenNumber_zero 0
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [wittenNumber_cons, coeffAt_dTimes]
  refine mul_eq_zero_of_right _
    (Submodule.smul_mem _ (modeNum k)⁻¹ (wittenSeries_mem_below k) _ ?_)
  have hw : weight varOrder (timesExponent 0 0 m) = Multiset.card m := by
    clear hk h
    induction m using Multiset.induction with
    | empty => simp [timesExponent]
    | cons x m ih =>
      rw [timesExponent_cons, map_add, ih, weight_single, one_smul, Multiset.card_cons,
        show varOrder (timeVar x) = 1 from rfl]
  rw [hw]
  simp at h
  omega

/-- `⟨τ_0^3⟩_0 = 1`. -/
theorem wittenNumber_zero_three : wittenNumber 0 {0, 0, 0} = 1 := by
  have h := virasoroValue_wittenNumber 0 (fun _ : Fin 2 => 0) 0
  simp [virasoroValue, labels] at h
  rw [show ({0, 0, 0} : Multiset ℕ) = 0 ::ₘ 0 ::ₘ {0} from rfl]
  linear_combination (-1 / 2 : ℂ) * h

/-- `⟨τ_1⟩_1 = 1 / 24`. -/
theorem wittenNumber_one_one : wittenNumber 1 {1} = 1 / 24 := by
  have h := virasoroValue_wittenNumber 1 (fun i : Fin 0 => i.elim0) 1
  simp [virasoroValue, labels, Nat.doubleFactorial] at h
  linear_combination (-1 / 6 : ℂ) * h

/-- The string equation. -/
theorem wittenNumber_string (g : ℕ) {n : ℕ} (K : Fin n → ℕ) :
    wittenNumber g (0 ::ₘ labels K Finset.univ) =
      (∑ i, if 1 ≤ K i then
        wittenNumber g ((K i - 1) ::ₘ labels K (Finset.univ.erase i)) else 0) +
      if g = 0 ∧ n = 2 ∧ ∀ i, K i = 0 then 1 else 0 := by
  classical
  have h := virasoroValue_wittenNumber g K 0
  have e1 : ∀ i : Fin n, (if 1 ≤ 0 + K i then
      (((2 * (0 + K i) - 1)‼ : ℕ) : ℂ) / ((2 * K i - 1)‼ : ℕ) *
        wittenNumber g ((0 + K i - 1) ::ₘ labels K (Finset.univ.erase i)) else 0) =
      if 1 ≤ K i then wittenNumber g ((K i - 1) ::ₘ labels K (Finset.univ.erase i)) else 0 :=
    fun i => by
      simp only [zero_add]
      split_ifs
      · rw [div_self (Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'), one_mul]
      · rfl
  have e2 : (if 0 = 0 ∧ g = 0 ∧ n = 2 then
      ∑ i, ∑ i' ∈ Finset.univ.erase i, if K i = 0 ∧ K i' = 0 then (1 : ℂ) else 0 else 0) =
      2 * if g = 0 ∧ n = 2 ∧ ∀ i, K i = 0 then 1 else 0 := by
    by_cases hc : g = 0 ∧ n = 2
    · obtain ⟨rfl, rfl⟩ := hc
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      simp only [Fin.sum_univ_two, Fin.forall_fin_two, true_and]
      rw [show (Finset.univ.erase (0 : Fin 2)) = {1} from rfl,
        show (Finset.univ.erase (1 : Fin 2)) = {0} from rfl, Finset.sum_singleton,
        Finset.sum_singleton]
      simp only [and_comm (a := K 1 = 0)]
      split_ifs <;> norm_num
    · rw [if_neg fun hh => hc hh.2, if_neg fun hh => hc ⟨hh.1, hh.2.1⟩, mul_zero]
  rw [virasoroValue, Finset.sum_congr rfl fun i _ => e1 i, e2] at h
  simp at h
  split_ifs at h ⊢ <;> linear_combination (-1 / 2 : ℂ) * h

/-- The dilaton equation. -/
theorem wittenNumber_dilaton (g : ℕ) {n : ℕ} (K : Fin n → ℕ) :
    wittenNumber g (1 ::ₘ labels K Finset.univ) =
      (2 * (g : ℂ) - 2 + n) * wittenNumber g (labels K Finset.univ) +
      if g = 1 ∧ n = 0 then 1 / 24 else 0 := by
  classical
  have h := virasoroValue_wittenNumber g K 1
  have e : ∀ i : Fin n, (if 1 ≤ 1 + K i then
      (((2 * (1 + K i) - 1)‼ : ℕ) : ℂ) / ((2 * K i - 1)‼ : ℕ) *
        wittenNumber g ((1 + K i - 1) ::ₘ labels K (Finset.univ.erase i)) else 0) =
      (2 * (K i : ℂ) + 1) * wittenNumber g (labels K Finset.univ) := fun i => by
    rw [if_pos (by omega), show 1 + K i - 1 = K i by omega,
      ← labels_insert K (Finset.notMem_erase i _), Finset.insert_erase (Finset.mem_univ i)]
    congr 1
    rw [show 2 * (1 + K i) - 1 = 2 * K i + 1 by omega,
      div_eq_iff (Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'),
      show (2 * (K i : ℂ) + 1) = ((2 * K i + 1 : ℕ) : ℂ) by push_cast; ring, ← Nat.cast_mul,
      Nat.cast_inj]
    rcases K i with _ | d
    · rfl
    · rw [show 2 * (d + 1) + 1 = 2 * d + 1 + 2 by ring, show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
        Nat.doubleFactorial_add_two]
  simp only [virasoroValue, e, ← Finset.sum_mul] at h
  rw [if_neg (show ¬((1 : ℕ) = 0 ∧ g = 0 ∧ n = 2) by omega), show 1 - 1 = 0 from rfl,
    Finset.range_zero, Finset.sum_empty] at h
  simp [Nat.doubleFactorial] at h
  by_cases hz : wittenNumber g (labels K Finset.univ) = 0
  · rw [hz] at h ⊢
    split_ifs at h ⊢ <;> linear_combination (-1 / 6 : ℂ) * h
  · have hd : (labels K Finset.univ).sum + 3 = 3 * g + Multiset.card (labels K Finset.univ) :=
      by_contra fun hne => hz (wittenNumber_eq_zero hne)
    rw [sum_labels, card_labels, Finset.card_univ, Fintype.card_fin] at hd
    have hd' : (∑ i, (K i : ℂ)) + 3 = 3 * g + n := by exact_mod_cast hd
    have hs : ∑ i : Fin n, (2 * (K i : ℂ) + 1) = 2 * (∑ i, (K i : ℂ)) + n := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [if_neg fun hh => by obtain ⟨rfl, rfl⟩ := hh; exact hz (by simp [labels, wittenNumber_zero])]
      at h ⊢
    rw [hs] at h
    linear_combination (-1 / 6 : ℂ) * h +
      (2 / 3 : ℂ) * wittenNumber g (labels K Finset.univ) * hd'

/-- **Uniqueness**: the constraints at a largest height determine the numbers. -/
theorem eq_wittenNumber {Φ : ℕ → Multiset ℕ → ℂ}
    (hu : ∀ m : Multiset ℕ, Multiset.card m ≤ 2 → Φ 0 m = 0)
    (hv : ∀ (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j : ℕ), (∀ i, K i ≤ j) →
      virasoroValue Φ g K j = 0) :
    ∀ (g : ℕ) (m : Multiset ℕ), m ≠ 0 → Φ g m = wittenNumber g m := by
  classical
  suffices h : ∀ L g (m : Multiset ℕ), 2 * g + Multiset.card m = L → m ≠ 0 →
      Φ g m = wittenNumber g m from fun g m hm => h _ g m rfl hm
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro g m hL hm
  obtain ⟨j, hj, hmax⟩ := m.toFinset.exists_max_image id
    ⟨_, Multiset.mem_toFinset.2 (Multiset.exists_mem_of_ne_zero hm).choose_spec⟩
  simp only [Multiset.mem_toFinset, id] at hj hmax
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hj
  obtain ⟨n, K, rfl⟩ := exists_labels m'
  have hK : ∀ i, K i ≤ j := fun i => hmax _ (Multiset.mem_cons_of_mem
    (Multiset.mem_map_of_mem K (Finset.mem_univ i)))
  simp only [Multiset.card_cons, card_labels, Finset.card_univ, Fintype.card_fin] at hL
  have h1 := hv g K j hK
  have h2 := virasoroValue_wittenNumber g K j
  rw [virasoroValue] at h1 h2
  have el : ∀ i : Fin n, ∀ b, Φ g (b ::ₘ labels K (Finset.univ.erase i)) =
      wittenNumber g (b ::ₘ labels K (Finset.univ.erase i)) := fun i b =>
    ih (2 * g + n) (by omega) g _ (by
      have := i.pos
      simp [card_labels]
      omega) Multiset.cons_ne_zero
  have ep : ∀ a b : ℕ, (if g = 0 then 0 else Φ (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ)) =
      if g = 0 then 0 else wittenNumber (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ) := fun a b => by
    split_ifs with hg
    · rfl
    · exact ih (2 * g + n) (by omega) _ _ (by simp [card_labels]; omega) Multiset.cons_ne_zero
  have es : ∀ (a b p : ℕ), p ∈ Finset.range (g + 1) → ∀ J : Finset (Fin n),
      Φ p (a ::ₘ labels K J) * Φ (g - p) (b ::ₘ labels K Jᶜ) =
        wittenNumber p (a ::ₘ labels K J) * wittenNumber (g - p) (b ::ₘ labels K Jᶜ) := by
    intro a b p hp J
    have hp' := Finset.mem_range.1 hp
    have hc : J.card + Jᶜ.card = n := by simp
    by_cases hA : p = 0 ∧ J.card ≤ 1
    · obtain ⟨rfl, hJ⟩ := hA
      rw [hu _ (by simp [card_labels]; omega),
        wittenNumber_unstable (by simp [card_labels]; omega), zero_mul, zero_mul]
    by_cases hB : g - p = 0 ∧ Jᶜ.card ≤ 1
    · obtain ⟨hg, hJ⟩ := hB
      rw [hg, hu (b ::ₘ labels K Jᶜ) (by simp [card_labels]; omega),
        wittenNumber_unstable (m := b ::ₘ labels K Jᶜ) (by simp [card_labels]; omega), mul_zero,
        mul_zero]
    rw [ih (2 * p + (J.card + 1)) (by omega) p _ (by simp [card_labels]) Multiset.cons_ne_zero,
      ih (2 * (g - p) + (Jᶜ.card + 1)) (by omega) (g - p) _ (by simp [card_labels])
        Multiset.cons_ne_zero]
  simp only [el, ep] at h1
  have hes : ∀ a b : ℕ, ∑ p ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
      Φ p (a ::ₘ labels K J) * Φ (g - p) (b ::ₘ labels K Jᶜ) =
      ∑ p ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
        wittenNumber p (a ::ₘ labels K J) * wittenNumber (g - p) (b ::ₘ labels K Jᶜ) :=
    fun a b => Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun J _ => es a b p hp J
  simp only [hes] at h1
  have hne : ((2 * j + 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 (two_ne_zero (α := ℂ))) hne) ?_
  linear_combination h1 - h2

end TopologicalRecursion.Local
