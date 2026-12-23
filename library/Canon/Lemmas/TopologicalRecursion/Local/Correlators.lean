/-
The correlators of a series that satisfies the loop equations.
-/
import Canon.Lemmas.TopologicalRecursion.Local.LoopSolution
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Correlators of a series

The correlator of genus `g` and degree `M` in `u` with the heights `m` is the coefficient of
`ħ ^ g u ^ M` of the derivative of the series at the times `m`, at time zero.  For a homogeneous
series the degree is `3 g - 3 + n - ∑ m`, and the loop equations of the series are those of the
numbers.

## Main definitions

* `TopologicalRecursion.Local.dTimes`, `TopologicalRecursion.Local.correlator`.
* `TopologicalRecursion.Local.IsHomogeneousSeries`, `TopologicalRecursion.Local.numbers`.

## Main results

* `TopologicalRecursion.Local.isLoopSolution_numbers`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

instance : LeftCommutative fun (k : ℕ) (F : Series) => dT k F :=
  ⟨fun j k F => pderiv_comm (timeVar j) (timeVar k) F⟩

/-- The derivative in all the times of a multiset. -/
def dTimes (m : Multiset ℕ) (F : Series) : Series :=
  m.foldr (fun k G => dT k G) F

@[simp] theorem dTimes_zero (F : Series) : dTimes 0 F = F :=
  Multiset.foldr_zero _ _

@[simp] theorem dTimes_cons (k : ℕ) (m : Multiset ℕ) (F : Series) :
    dTimes (k ::ₘ m) F = dT k (dTimes m F) :=
  Multiset.foldr_cons _ _ _ _

/-- The coefficient of `ħ ^ g u ^ M` at time zero. -/
def coeffAt (g M : ℕ) (F : Series) : ℂ :=
  coeff (single genusVar g + single flowVar M) F

/-- The correlator of genus `g` and degree `M` with heights `m`. -/
def correlator (S : Series) (g M : ℕ) (m : Multiset ℕ) : ℂ :=
  coeffAt g M (dTimes m S)

/-- A correlator lives in degree `3 g - 3 + n` only, heights and the power of `u` together. -/
def IsHomogeneousSeries (S : Series) : Prop :=
  ∀ g M m, correlator S g M m ≠ 0 → M + m.sum + 3 = 3 * g + Multiset.card m

/-- The numbers of a homogeneous series, at `u = 1`. -/
def numbers (S : Series) (g : ℕ) (m : Multiset ℕ) : ℂ :=
  correlator S g (3 * g + Multiset.card m - m.sum - 3) m

theorem dTimes_add (m : Multiset ℕ) (F G : Series) :
    dTimes m (F + G) = dTimes m F + dTimes m G := by
  induction m using Multiset.induction with
  | empty => simp
  | cons k m ih => simp [ih]

theorem dTimes_zero_series (m : Multiset ℕ) : dTimes m 0 = 0 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons k m ih => simp [ih]

theorem dTimes_smul (m : Multiset ℕ) (c : ℂ) (F : Series) :
    dTimes m (c • F) = c • dTimes m F := by
  induction m using Multiset.induction with
  | empty => simp
  | cons k m ih => simp [ih]

theorem dTimes_hbar_mul (m : Multiset ℕ) (F : Series) :
    dTimes m (hbar * F) = hbar * dTimes m F := by
  induction m using Multiset.induction with
  | empty => simp
  | cons k m ih => simp only [dTimes_cons, ih, dT_hbar_mul]

theorem dTimes_sum {ι : Type*} (m : Multiset ℕ) (s : Finset ι) (F : ι → Series) :
    dTimes m (∑ i ∈ s, F i) = ∑ i ∈ s, dTimes m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dTimes_zero_series]
  | insert i s hi ih => simp only [Finset.sum_insert hi, dTimes_add, ih]

theorem dTimes_dT (m : Multiset ℕ) (k : ℕ) (F : Series) :
    dTimes m (dT k F) = dTimes (k ::ₘ m) F := by
  induction m using Multiset.induction with
  | empty => rw [dTimes_cons, dTimes_zero, dTimes_zero]
  | cons i m ih => rw [dTimes_cons, ih, Multiset.cons_swap, dTimes_cons _ (k ::ₘ m)]

theorem dTimes_uSum (m : Multiset ℕ) (Y : ℕ → Series) :
    dTimes m (uSum Y) = uSum fun M => dTimes m (Y M) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons k m ih => simp only [dTimes_cons, ih, pderiv_uSum]

variable {n : ℕ} (K : Fin n → ℕ)

/-- The Leibniz rule for labelled derivatives. -/
theorem dTimes_labels_mul (J : Finset (Fin n)) (F G : Series) :
    dTimes (labels K J) (F * G) =
      ∑ I ∈ J.powerset, dTimes (labels K I) F * dTimes (labels K (J \ I)) G := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [labels]
  | insert i J hi ih =>
    rw [labels_insert K hi, dTimes_cons, ih, map_sum, Finset.sum_powerset_insert hi,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.1 hI h)
    have h1 : insert i J \ I = insert i (J \ I) := Finset.insert_sdiff_of_notMem _ hiI
    have h2 : insert i J \ insert i I = J \ I := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd (Or.inl rfl) hne
        · exact ⟨hx, fun h => hne (Or.inr h)⟩
      · rintro ⟨hx, hne⟩
        exact ⟨Or.inr hx, fun h => h.elim (fun e => hi (e ▸ hx)) hne⟩
    rw [h1, h2, labels_insert K hiI, labels_insert K (show i ∉ J \ I by simp [hi]), dTimes_cons,
      dTimes_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- Labelled derivatives of a sum over the shifted times. -/
theorem dTimes_labels_qSum (J : Finset (Fin n)) (Y : ℕ → Series) :
    dTimes (labels K J) (qSum Y) = qSum (fun d => dTimes (labels K J) (Y d)) +
      ∑ i ∈ J, dTimes (labels K (J.erase i)) (Y (K i)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [labels]
  | insert i J hi ih =>
    simp only [labels_insert K hi, dTimes_cons]
    rw [ih, map_add, pderiv_qSum, map_sum, Finset.sum_insert hi, Finset.erase_insert hi]
    rw [show ∀ A B C : Series, A + B + C = B + (A + C) by intro A B C; ring]
    congr 2
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ i := fun h => hi (h ▸ hx)
    rw [Finset.erase_insert_of_ne hne.symm,
      labels_insert K (fun h => hi (Finset.mem_of_mem_erase h)), dTimes_cons]

/-! ### Coefficients at time zero -/

theorem timeSupport_exponent (g M : ℕ) :
    timeSupport (single genusVar g + single flowVar M) = ∅ := by
  ext d
  simp [mem_timeSupport]

theorem coeffAt_qSum (g M : ℕ) (Y : ℕ → Series) : coeffAt g M (qSum Y) = -coeffAt g M (Y 1) := by
  simp [coeffAt, coeff_qSum, timeSupport_exponent]

theorem coeffAt_uSum (g M : ℕ) (Y : ℕ → Series) :
    coeffAt g M (uSum Y) = ∑ p ∈ Finset.range (M + 1), coeffAt g (M - p) (Y p) := by
  have e : (single genusVar g + single flowVar M : Var →₀ ℕ) flowVar = M := by simp
  rw [coeffAt, coeff_uSum, e]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeffAt, add_tsub_assoc_of_le (Finsupp.single_le_single.2 (Nat.lt_succ_iff.1
    (Finset.mem_range.1 hp))), ← Finsupp.single_tsub]

theorem coeffAt_hbar_mul (g M : ℕ) (F : Series) :
    coeffAt g M (hbar * F) = if g = 0 then 0 else coeffAt (g - 1) M F := by
  rw [coeffAt, hbar, coeff_X_mul']
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have e : (single genusVar g + single flowVar M - single genusVar 1 : Var →₀ ℕ) =
        single genusVar (g - 1) + single flowVar M := by
      ext v
      rcases v with k | b
      · simp
      · cases b <;> simp
    rw [if_pos (by simp; omega), if_neg hg, coeffAt, e]

theorem coeffAt_one (g M : ℕ) : coeffAt g M 1 = if g = 0 ∧ M = 0 then 1 else 0 := by
  classical
  rw [coeffAt, coeff_one]
  refine if_congr ⟨fun h => ⟨?_, ?_⟩, ?_⟩ rfl rfl
  · simpa using DFunLike.congr_fun h genusVar
  · simpa using DFunLike.congr_fun h flowVar
  · rintro ⟨rfl, rfl⟩
    simp

/-- The coefficient of a product at time zero. -/
theorem coeffAt_mul (g M : ℕ) (F G : Series) :
    coeffAt g M (F * G) = ∑ p ∈ Finset.range (g + 1), ∑ q ∈ Finset.range (M + 1),
      coeffAt p q F * coeffAt (g - p) (M - q) G := by
  classical
  rw [coeffAt, coeff_mul, ← Finset.sum_product']
  have he : ∀ x : Var →₀ ℕ, (∀ d, x (timeVar d) = 0) →
      x = single genusVar (x genusVar) + single flowVar (x flowVar) := by
    intro x hx
    ext v
    rcases v with d | b
    · simp [hx d]
    · cases b <;> simp
  refine Finset.sum_bij' (fun p _ => (p.1 genusVar, p.1 flowVar))
    (fun q _ => (single genusVar q.1 + single flowVar q.2,
      single genusVar (g - q.1) + single flowVar (M - q.2))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := Finset.mem_antidiagonal.1 hp
    have h1 := DFunLike.congr_fun h genusVar
    have h2 := DFunLike.congr_fun h flowVar
    simp at h1 h2
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    rw [Finset.mem_antidiagonal]
    ext v
    rcases v with d | b
    · simp
    · cases b <;> simp <;> omega
  · intro p hp
    have h := Finset.mem_antidiagonal.1 hp
    have ht : ∀ d, p.1 (timeVar d) = 0 ∧ p.2 (timeVar d) = 0 := fun d => by
      have h' := DFunLike.congr_fun h (timeVar d)
      simpa using h'
    have h1 := DFunLike.congr_fun h genusVar
    have h2 := DFunLike.congr_fun h flowVar
    simp at h1 h2
    refine Prod.ext (he _ fun d => (ht d).1).symm ?_
    rw [he p.2 fun d => (ht d).2]
    simp only
    rw [show g - p.1 genusVar = p.2 genusVar by omega,
      show M - p.1 flowVar = p.2 flowVar by omega]
  · intro q _
    simp
  · intro p hp
    have h := Finset.mem_antidiagonal.1 hp
    have ht : ∀ d, p.1 (timeVar d) = 0 ∧ p.2 (timeVar d) = 0 := fun d => by
      have h' := DFunLike.congr_fun h (timeVar d)
      simpa using h'
    have h1 := DFunLike.congr_fun h genusVar
    have h2 := DFunLike.congr_fun h flowVar
    simp at h1 h2
    rw [coeffAt, coeffAt, ← he _ fun d => (ht d).1,
      show g - p.1 genusVar = p.2 genusVar by omega,
      show M - p.1 flowVar = p.2 flowVar by omega, ← he _ fun d => (ht d).2]

theorem coeffAt_smul (g M : ℕ) (c : ℂ) (F : Series) :
    coeffAt g M (c • F) = c * coeffAt g M F := by
  simp [coeffAt]

theorem coeffAt_add (g M : ℕ) (F G : Series) :
    coeffAt g M (F + G) = coeffAt g M F + coeffAt g M G := by
  simp [coeffAt]

theorem coeffAt_zero (g M : ℕ) : coeffAt g M 0 = 0 := by
  simp [coeffAt]

theorem coeffAt_sum {ι : Type*} (g M : ℕ) (s : Finset ι) (F : ι → Series) :
    coeffAt g M (∑ i ∈ s, F i) = ∑ i ∈ s, coeffAt g M (F i) := by
  simp [coeffAt]

theorem dTimes_labels_one (J : Finset (Fin n)) :
    dTimes (labels K J) 1 = if J = ∅ then 1 else 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [labels]
  | insert i J hi ih =>
    rw [labels_insert K hi, dTimes_cons, ih, if_neg (Finset.insert_ne_empty i J)]
    split_ifs <;> simp [Derivation.map_one_eq_zero]

/-! ### The loop equations of the correlators -/

variable {S : Series}

/-- Two derivatives of the series, at the labels. -/
theorem coeffAt_twist_twist (g M a b : ℕ) :
    coeffAt g M (dTimes (labels K Finset.univ) (twist S a (twist S b 1))) =
      (if g = 0 then 0 else correlator S (g - 1) M (a ::ₘ b ::ₘ labels K Finset.univ)) +
        ∑ p ∈ Finset.range (g + 1), ∑ q ∈ Finset.range (M + 1), ∑ J : Finset (Fin n),
          correlator S p q (a ::ₘ labels K J) * correlator S (g - p) (M - q) (b ::ₘ labels K Jᶜ) := by
  classical
  rw [twist_one, twist, dTimes_add, coeffAt_add, dTimes_hbar_mul, coeffAt_hbar_mul,
    dTimes_labels_mul, coeffAt_sum]
  congr 1
  · simp only [correlator, dTimes_dT, Multiset.cons_swap a b]
  · simp only [coeffAt_mul, dTimes_dT, Finset.powerset_univ, correlator]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun J _ => by
      rw [Finset.compl_eq_univ_sdiff]

/-- One derivative of the series times a shifted time, at the labels. -/
theorem coeffAt_qSum_twist (g M : ℕ) (c : ℕ → ℂ) (b : ℕ → ℕ) :
    coeffAt g M (dTimes (labels K Finset.univ) (qSum fun d => c d • twist S (b d) 1)) =
      -(c 1 * correlator S g M (b 1 ::ₘ labels K Finset.univ)) +
        ∑ i, c (K i) * correlator S g M (b (K i) ::ₘ labels K (Finset.univ.erase i)) := by
  rw [dTimes_labels_qSum, coeffAt_add, coeffAt_qSum, coeffAt_sum]
  simp only [twist_one, dTimes_smul, coeffAt_smul, dTimes_dT, correlator]

/-- The square of the time `t 0`, at the labels. -/
theorem coeffAt_sq_time_zero (g M : ℕ) :
    coeffAt g M (dTimes (labels K Finset.univ) (shiftedTime 0 * (shiftedTime 0 * 1))) =
      if g = 0 ∧ M = 0 ∧ n = 2 then
        ∑ i, ∑ i' ∈ Finset.univ.erase i, if K i = 0 ∧ K i' = 0 then 1 else 0 else 0 := by
  classical
  set Y : Series := qSum fun e => if e = 0 then (1 : Series) else 0 with hY
  have hJ : ∀ J : Finset (Fin n), coeffAt g M (dTimes (labels K J) Y) =
      ∑ i ∈ J, if K i = 0 ∧ J.erase i = ∅ ∧ g = 0 ∧ M = 0 then 1 else 0 := by
    intro J
    rw [hY, dTimes_labels_qSum, coeffAt_add, coeffAt_qSum, coeffAt_sum, if_neg one_ne_zero,
      dTimes_zero_series, coeffAt_zero, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h1 h2 h2
    · rw [dTimes_labels_one, if_pos h2.2.1, coeffAt_one, if_pos h2.2.2]
    · rw [dTimes_labels_one]
      split_ifs with h3
      · rw [coeffAt_one, if_neg fun h => h2 ⟨h1, h3, h⟩]
      · rw [coeffAt_zero]
    · exact absurd h2.1 h1
    · rw [dTimes_zero_series, coeffAt_zero]
  rw [shiftedTime_mul_eq_qSum 0 (shiftedTime 0 * 1), shiftedTime_mul_eq_qSum 0 (1 : Series), ← hY,
    dTimes_labels_qSum, coeffAt_add, coeffAt_qSum, coeffAt_sum, if_neg one_ne_zero,
    dTimes_zero_series, coeffAt_zero, neg_zero, zero_add]
  have hcard : ∀ i i' : Fin n, i' ∈ Finset.univ.erase i →
      ((Finset.univ.erase i).erase i' = ∅ ↔ n = 2) := by
    intro i i' hi
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 2 ≤ n := by
      have h2 : i' ≠ i := Finset.ne_of_mem_erase hi
      have := i.isLt
      have := i'.isLt
      by_contra h
      exact h2 (Fin.ext (by omega))
    omega
  by_cases hc : g = 0 ∧ M = 0 ∧ n = 2
  · rw [if_pos hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [hJ]
      refine Finset.sum_congr rfl fun i' hi' => ?_
      simp [h, hc.1, hc.2.1, (hcard i i' hi').2 hc.2.2]
    · rw [dTimes_zero_series, coeffAt_zero]
      simp [h]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · rw [hJ]
      refine Finset.sum_eq_zero fun i' hi' => if_neg ?_
      rintro ⟨-, h2, h3, h4⟩
      exact hc ⟨h3, h4, (hcard i i' hi').1 h2⟩
    · rw [dTimes_zero_series, coeffAt_zero]

/-- Off its degree a correlator vanishes. -/
theorem IsHomogeneousSeries.eq_zero (hh : IsHomogeneousSeries S) {g M : ℕ} {m : Multiset ℕ}
    (h : M + m.sum + 3 ≠ 3 * g + Multiset.card m) : correlator S g M m = 0 :=
  by_contra fun h0 => h (hh g M m h0)

/-- In its degree a correlator is the number. -/
theorem eq_numbers_of_degree {g M : ℕ} {m : Multiset ℕ}
    (h : M + m.sum + 3 = 3 * g + Multiset.card m) : correlator S g M m = numbers S g m := by
  rw [numbers, show 3 * g + Multiset.card m - m.sum - 3 = M by omega]

theorem IsHomogeneousSeries.numbers_eq_zero (hh : IsHomogeneousSeries S) {g : ℕ} {m : Multiset ℕ}
    (h : 3 * g + Multiset.card m < m.sum + 3) : numbers S g m = 0 :=
  hh.eq_zero (by omega)

theorem IsHomogeneousSeries.le_of_numbers_ne_zero (hh : IsHomogeneousSeries S) {g : ℕ}
    {m : Multiset ℕ} (h : numbers S g m ≠ 0) : m.sum + 3 ≤ 3 * g + Multiset.card m :=
  le_of_not_gt fun h' => h (hh.numbers_eq_zero h')

/-- The numbers of a homogeneous series with vanishing loop operators solve the loop equations. -/
theorem isLoopSolution_numbers {r : ℕ → ℂ} (hh : IsHomogeneousSeries S)
    (hu : ∀ m : Multiset ℕ, Multiset.card m ≤ 2 → numbers S 0 m = 0)
    (hS : ∀ j, loopOp S r j 1 = 0) : IsLoopSolution r (numbers S) where
  unstable := hu
  bound g m h := hh.le_of_numbers_ne_zero h
  eqn g n K j N hN := by
    classical
    set T := ∑ i, K i with hT
    by_cases hneg : 3 * g + n < T + j + 2
    · -- every term is beyond the dimension
      have hp : ∀ a b : ℕ, pairCoeff r j a b * pairTerm (numbers S) g K a b = 0 := by
        intro a b
        rw [pairCoeff]
        split_ifs with hab
        · refine mul_eq_zero_of_right _ ?_
          rw [pairTerm]
          have h1 : g ≠ 0 → numbers S (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ) = 0 := fun hg =>
            hh.numbers_eq_zero (by simp [card_labels, sum_labels, ← hT]; omega)
          have h2 : ∀ p ∈ Finset.range (g + 1), ∀ J : Finset (Fin n),
              numbers S p (a ::ₘ labels K J) * numbers S (g - p) (b ::ₘ labels K Jᶜ) = 0 := by
            intro p hp J
            by_contra hne
            obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hne
            have ha' := hh.le_of_numbers_ne_zero ha
            have hb' := hh.le_of_numbers_ne_zero hb
            simp [card_labels, sum_labels] at ha' hb'
            have hs : ∑ i ∈ J, K i + ∑ i ∈ Jᶜ, K i = T := Finset.sum_add_sum_compl J K
            have hc : J.card + Jᶜ.card = n := by simp
            have := Finset.mem_range.1 hp
            omega
          rw [Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun J _ => h2 p hp J, add_zero]
          split_ifs with hg
          · rfl
          · exact h1 hg
        · rw [zero_mul]
      have hq : ∀ b : ℕ, pairCoeff r j (-2) b * numbers S g (b ::ₘ labels K Finset.univ) = 0 := by
        intro b
        rw [pairCoeff]
        split_ifs with hb
        · rw [hh.numbers_eq_zero (by simp [card_labels, sum_labels, ← hT]; omega), mul_zero]
        · rw [zero_mul]
      have hq' : ∀ (b : ℕ) (i : Fin n), (-1) ^ K i * pairCoeff r j (-1 - K i) b *
          numbers S g (b ::ₘ labels K (Finset.univ.erase i)) = 0 := by
        intro b i
        have hs : K i + ∑ x ∈ Finset.univ.erase i, K x = T :=
          Finset.add_sum_erase _ K (Finset.mem_univ i)
        rw [pairCoeff]
        split_ifs with hb
        · rw [hh.numbers_eq_zero (by
            simp [card_labels, sum_labels]
            have := i.pos
            omega), mul_zero]
        · rw [mul_zero, zero_mul]
      rw [loopValue, Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hp a b]
      simp only [hq, hq', Finset.sum_const_zero, add_zero, mul_zero, zero_add]
      have h3 : (if g = 1 ∧ n = 0 then (if j = 1 then (1 / 4 : ℂ) else if j = 0 then r 1 else 0)
          else 0) = 0 := by
        split_ifs with h h1 h0 <;> first
          | rfl
          | (exfalso
             obtain ⟨rfl, rfl⟩ := h
             simp at hT
             omega)
      rw [h3, add_zero]
      refine ite_eq_right_iff.2 fun h => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun i' hi' => ?_
      rw [pairCoeff, if_neg ?_, mul_zero]
      have hs : K i + K i' = T := by
        obtain ⟨-, rfl⟩ := h
        have hne := Finset.ne_of_mem_erase hi'
        rw [hT, Fin.sum_univ_two]
        fin_cases i <;> fin_cases i' <;> first | (simp_all; done) | (simp_all; omega)
      omega
    · -- the coefficient in the one degree that occurs
      obtain ⟨M, hM⟩ : ∃ M, 3 * g + n = T + j + 2 + M := ⟨3 * g + n - (T + j + 2), by omega⟩
      have h := congrArg (fun F => coeffAt g M (dTimes (labels K Finset.univ) F)) (hS j)
      simp only [loopOp, dTimes_uSum, coeffAt_uSum, dTimes_zero_series, coeffAt_zero, quad,
        dTimes_add, coeffAt_add, dTimes_smul, dTimes_hbar_mul, coeffAt_smul, coeffAt_hbar_mul,
        dTimes_sum, coeffAt_sum, Finset.sum_add_distrib] at h
      rw [← h]
      clear h
      rw [loopValue]
      congr 1
      congr 1
      congr 1
      · -- two derivatives
        simp only [coeffAt_twist_twist]
        have hL : ∀ p ∈ Finset.range (M + 1), ∑ i ∈ Finset.range ((j : ℤ) + p - 2 + 1).toNat,
            levelCoeff r j p i * ((if g = 0 then 0 else correlator S (g - 1) (M - p)
              (i ::ₘ (((j : ℤ) + p - 2 + 1).toNat - 1 - i) ::ₘ labels K Finset.univ)) +
              ∑ x ∈ Finset.range (g + 1), ∑ q ∈ Finset.range (M - p + 1), ∑ J : Finset (Fin n),
                correlator S x q (i ::ₘ labels K J) * correlator S (g - x) (M - p - q)
                  ((((j : ℤ) + p - 2 + 1).toNat - 1 - i) ::ₘ labels K Jᶜ)) =
            ∑ i ∈ Finset.range ((j : ℤ) + p - 2 + 1).toNat,
              levelCoeff r j p i * pairTerm (numbers S) g K i
                (((j : ℤ) + p - 2 + 1).toNat - 1 - i) := by
          intro p hp
          refine Finset.sum_congr rfl fun i hi => ?_
          have hp' := Finset.mem_range.1 hp
          have hi' := Finset.mem_range.1 hi
          set b := ((j : ℤ) + p - 2 + 1).toNat - 1 - i with hb
          have hib : (i : ℤ) + b = (j : ℤ) + p - 2 := by omega
          congr 1
          rw [pairTerm]
          congr 1
          · split_ifs with hg
            · rfl
            · exact eq_numbers_of_degree (by simp [card_labels, sum_labels, ← hT]; omega)
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => ?_
            have hs : ∑ i ∈ J, K i + ∑ i ∈ Jᶜ, K i = T := Finset.sum_add_sum_compl J K
            have hc : J.card + Jᶜ.card = n := by simp
            have hx' := Finset.mem_range.1 hx
            set A := ∑ i ∈ J, K i
            by_cases hin : i + A + 3 ≤ 3 * x + J.card + 1 ∧
                3 * x + J.card + 1 - (i + A + 3) ≤ M - p
            · rw [Finset.sum_eq_single (3 * x + J.card + 1 - (i + A + 3))]
              · rw [eq_numbers_of_degree (by simp [card_labels, sum_labels]; omega),
                  eq_numbers_of_degree (by simp [card_labels, sum_labels]; omega)]
              · intro q _ hq
                rw [hh.eq_zero (by simp [card_labels, sum_labels]; omega), zero_mul]
              · intro hq
                exact absurd (Finset.mem_range.2 (by omega)) hq
            · have hz : numbers S x (i ::ₘ labels K J) *
                  numbers S (g - x) (b ::ₘ labels K Jᶜ) = 0 := by
                rcases Nat.lt_or_ge (3 * x + J.card + 1) (i + A + 3) with h1 | h1
                · rw [hh.numbers_eq_zero (by simp [card_labels, sum_labels]; omega), zero_mul]
                · have h2 : M - p < 3 * x + J.card + 1 - (i + A + 3) := by omega
                  rw [hh.numbers_eq_zero (m := b ::ₘ labels K Jᶜ)
                    (by simp [card_labels, sum_labels]; omega), mul_zero]
              rw [hz]
              refine Finset.sum_eq_zero fun q hq => ?_
              rw [hh.eq_zero (g := x) (by
                simp [card_labels, sum_labels]
                have := Finset.mem_range.1 hq
                omega), zero_mul]
        rw [Finset.sum_congr rfl hL]
        have hpt : ∀ a b, pairTerm (numbers S) g K a b ≠ 0 → a + b + T + 4 ≤ 3 * g + n := by
          intro a b hne
          by_contra hlt
          refine hne ?_
          rw [pairTerm]
          rw [Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun J _ => ?_, add_zero]
          · split_ifs with hg
            · rfl
            · exact hh.numbers_eq_zero (by simp [card_labels, sum_labels, ← hT]; omega)
          · by_contra hne2
            obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hne2
            have ha' := hh.le_of_numbers_ne_zero ha
            have hb' := hh.le_of_numbers_ne_zero hb
            simp [card_labels, sum_labels] at ha' hb'
            have hs : ∑ i ∈ J, K i + ∑ i ∈ Jᶜ, K i = T := Finset.sum_add_sum_compl J K
            have hc : J.card + Jᶜ.card = n := by simp
            have := Finset.mem_range.1 hp
            omega
        rw [← Finset.sum_product', Finset.sum_sigma']
        refine Finset.sum_bij_ne_zero
          (fun q _ _ => (⟨(q.1 + q.2 + 2 - j), q.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
        · intro q hq hne
          obtain ⟨hc, hp⟩ := mul_ne_zero_iff.1 hne
          have h1 := hpt _ _ hp
          rw [pairCoeff] at hc
          have h2 := (ite_ne_right_iff.1 hc).1
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · intro q hq hne q' hq' hne' he
          obtain ⟨hc, -⟩ := mul_ne_zero_iff.1 hne
          obtain ⟨hc', -⟩ := mul_ne_zero_iff.1 hne'
          rw [pairCoeff] at hc hc'
          have h2 := (ite_ne_right_iff.1 hc).1
          have h2' := (ite_ne_right_iff.1 hc').1
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at he
          ext <;> omega
        · intro x hx hne
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          have h1 := hpt _ _ (mul_ne_zero_iff.1 hne).2
          refine ⟨(x.2, ((j : ℤ) + x.1 - 2 + 1).toNat - 1 - x.2), ?_, ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_range]
            omega
          · rw [pairCoeff, if_pos (by omega),
              show (((x.2 : ℕ) : ℤ) + ((((j : ℤ) + x.1 - 2 + 1).toNat - 1 - x.2 : ℕ) : ℤ) + 2 -
                j).toNat = x.1 by omega]
            exact hne
          · refine Sigma.ext ?_ (by simp)
            simp only
            omega
        · intro q hq hne
          obtain ⟨hc, -⟩ := mul_ne_zero_iff.1 hne
          rw [pairCoeff] at hc ⊢
          have h2 := (ite_ne_right_iff.1 hc).1
          rw [if_pos h2]
          simp only
          rw [show (((q.1 : ℕ) : ℤ) + (q.2 : ℤ) + 2 - j).toNat = q.1 + q.2 + 2 - j by omega,
            show ((j : ℤ) + ((q.1 + q.2 + 2 - j : ℕ) : ℤ) - 2 + 1).toNat - 1 - q.1 = q.2 by omega]
      · -- one derivative
        have hq : ∀ p : ℕ, (fun d : ℕ => if 0 ≤ (j : ℤ) + p - 2 + 1 + d then
            (2 * (-1 : ℂ) ^ d * levelCoeff r j p (-1 - d)) •
              twist S ((j : ℤ) + p - 2 + 1 + d).toNat 1 else 0) = fun d : ℕ =>
            (if 0 ≤ (j : ℤ) + p - 2 + 1 + d then 2 * (-1 : ℂ) ^ d * levelCoeff r j p (-1 - d)
              else 0) • twist S ((j : ℤ) + p - 2 + 1 + d).toNat 1 := fun p => funext fun d => by
          split_ifs <;> simp
        simp only [hq, coeffAt_qSum_twist]
        simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_bij_ne_zero (fun b _ _ => b - j) ?_ ?_ ?_ ?_
          · intro b hb hne
            obtain ⟨hc, hn⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2
            have hn' := hh.le_of_numbers_ne_zero hn
            simp [card_labels, sum_labels, ← hT] at hn'
            rw [Finset.mem_range]
            omega
          · intro b hb hne b' hb' hne' he
            obtain ⟨hc, -⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2
            obtain ⟨hc', -⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne').2
            rw [pairCoeff] at hc hc'
            have := (ite_ne_right_iff.1 hc).1
            have := (ite_ne_right_iff.1 hc').1
            omega
          · intro p hp hne
            rw [neg_ne_zero, mul_ne_zero_iff] at hne
            have hp' := Finset.mem_range.1 hp
            have hpos : (0 : ℤ) ≤ (j : ℤ) + p - 2 + 1 + (1 : ℕ) := by omega
            rw [if_pos hpos] at hne
            have hn := hne.2
            rw [eq_numbers_of_degree (by simp [card_labels, sum_labels, ← hT]; omega)] at hn
            have hn' := hh.le_of_numbers_ne_zero hn
            simp [card_labels, sum_labels, ← hT] at hn'
            refine ⟨j + p, Finset.mem_range.2 (by omega), ?_, by omega⟩
            rw [pairCoeff, if_pos (by omega)]
            rw [show (((-2 : ℤ) + ((j + p : ℕ) : ℤ) + 2 - j).toNat) = p by omega,
              show j + p = ((j : ℤ) + p - 2 + 1 + ((1 : ℕ) : ℤ)).toNat by omega]
            refine mul_ne_zero two_ne_zero (mul_ne_zero ?_ hn)
            have h1 := hne.1
            intro h0
            refine h1 ?_
            rw [show (-1 - ((1 : ℕ) : ℤ)) = -2 by norm_num, h0, mul_zero]
          · intro b hb hne
            obtain ⟨hc, hn⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2
            have hn' := hh.le_of_numbers_ne_zero hn
            simp [card_labels, sum_labels, ← hT] at hn'
            rw [pairCoeff] at hc ⊢
            have hbj := (ite_ne_right_iff.1 hc).1
            rw [if_pos hbj, if_pos (by omega),
              show ((-2 : ℤ) + (b : ℤ) + 2 - j).toNat = b - j by omega,
              show ((j : ℤ) + ((b - j : ℕ) : ℤ) - 2 + 1 + ((1 : ℕ) : ℤ)).toNat = b by omega,
              eq_numbers_of_degree (by simp [card_labels, sum_labels, ← hT]; omega),
              show (-1 - ((1 : ℕ) : ℤ)) = -2 by norm_num]
            ring
        · rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hs : K i + ∑ x ∈ Finset.univ.erase i, K x = T :=
            Finset.add_sum_erase _ K (Finset.mem_univ i)
          have hpos := i.pos
          set A := ∑ x ∈ Finset.univ.erase i, K x
          have hcA : Multiset.card (labels K (Finset.univ.erase i)) = n - 1 := by
            simp [card_labels]
          refine Finset.sum_bij_ne_zero (fun b _ _ => b + 1 - (j + K i)) ?_ ?_ ?_ ?_
          · intro b hb hne
            obtain ⟨hc, hn⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2
            have hn' := hh.le_of_numbers_ne_zero hn
            simp [card_labels, sum_labels] at hn'
            rw [Finset.mem_range]
            omega
          · intro b hb hne b' hb' hne' he
            obtain ⟨hc, -⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2
            obtain ⟨hc', -⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne').2
            rw [pairCoeff] at hc hc'
            have := (ite_ne_right_iff.1 (mul_ne_zero_iff.1 hc).2).1
            have := (ite_ne_right_iff.1 (mul_ne_zero_iff.1 hc').2).1
            omega
          · intro p hp hne
            rw [mul_ne_zero_iff] at hne
            have hp' := Finset.mem_range.1 hp
            have hpos' := (ite_ne_right_iff.1 hne.1).1
            rw [if_pos hpos'] at hne
            have hn := hne.2
            rw [eq_numbers_of_degree (by simp [card_labels, sum_labels]; omega)] at hn
            have hn' := hh.le_of_numbers_ne_zero hn
            simp [card_labels, sum_labels] at hn'
            refine ⟨((j : ℤ) + p - 2 + 1 + K i).toNat, Finset.mem_range.2 (by omega), ?_,
              by omega⟩
            rw [pairCoeff, if_pos (by omega),
              show ((-1 - (K i : ℤ)) + ((((j : ℤ) + p - 2 + 1 + K i).toNat : ℕ) : ℤ) + 2 -
                j).toNat = p by omega]
            have h1 := hne.1
            refine mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hn)
            · exact pow_ne_zero _ (by norm_num)
            · intro h0
              exact h1 (by rw [h0, mul_zero])
          · intro b hb hne
            obtain ⟨hc, hn⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2
            have hn' := hh.le_of_numbers_ne_zero hn
            simp [card_labels, sum_labels] at hn'
            rw [pairCoeff] at hc ⊢
            have hbj := (ite_ne_right_iff.1 (mul_ne_zero_iff.1 hc).2).1
            rw [if_pos hbj, if_pos (by omega),
              show ((-1 - (K i : ℤ)) + (b : ℤ) + 2 - j).toNat = b + 1 - (j + K i) by omega,
              show ((j : ℤ) + ((b + 1 - (j + K i) : ℕ) : ℤ) - 2 + 1 + (K i : ℤ)).toNat = b by omega,
              eq_numbers_of_degree (by simp [card_labels, sum_labels]; omega)]
            ring
      · -- the square of the time `t 0`
        rw [Finset.sum_eq_single 0 (fun x _ hx => by
            rw [if_neg (by omega), dTimes_zero_series, coeffAt_zero])
          (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos M)) h), Nat.sub_zero]
        by_cases hj : j = 0
        · subst hj
          rw [show ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 2 = -2 by norm_num, if_pos (rfl : (-2 : ℤ) = -2),
            dTimes_smul, coeffAt_smul, coeffAt_sq_time_zero]
          by_cases hc : g = 0 ∧ n = 2
          · obtain ⟨rfl, rfl⟩ := hc
            have hK : ∀ i, K i = 0 := fun i => by
              have := Finset.single_le_sum (fun x _ => Nat.zero_le (K x)) (Finset.mem_univ i)
              omega
            rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by omega, rfl⟩, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            simp [hK, pairCoeff]
          · rw [if_neg hc, if_neg fun h => hc ⟨h.1, h.2.2⟩, mul_zero]
        · rw [if_neg (show ¬((j : ℤ) + ((0 : ℕ) : ℤ) - 2 = -2) by omega), dTimes_zero_series,
            coeffAt_zero]
          refine ite_eq_right_iff.2 fun hc => ?_
          exfalso
          omega
      · -- the anomaly
        simp only [dTimes_labels_one, apply_ite (coeffAt (g - 1) _), coeffAt_one, coeffAt_zero]
        by_cases hc : g = 1 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := hc
          have hT0 : T = 0 := by simp [hT]
          rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single M (fun x hx hxM => by
              have := Finset.mem_range.1 hx
              simp [show M - x ≠ 0 by omega])
            (fun h => absurd (Finset.self_mem_range_succ M) h)]
          rcases (show (j = 1 ∧ M = 0) ∨ (j = 0 ∧ M = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [loopConst]
        · rw [if_neg hc]
          refine (Finset.sum_eq_zero fun x _ => ?_).symm
          split_ifs with hg h1 h2 <;> try simp
          exact absurd ⟨by omega, by
            simpa using congrArg Finset.card h1⟩ hc

end TopologicalRecursion.Local
