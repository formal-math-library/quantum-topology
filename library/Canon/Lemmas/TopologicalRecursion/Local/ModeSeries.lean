/-
Formal series in times, a genus variable and a deformation parameter.
-/
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic

/-!
# Formal series for the modes of a local spectral curve

The generating series of the correlators at one ramification point live in the power series in
the times `t k`, the genus variable `ħ` and a deformation parameter `u`.  The shifted times are
`q k = t k - δ k 1`.  Sums `∑ d, q d * Y d` over all `d` make sense coefficientwise, and so does
`∑ M, u ^ M * Y M`.

## Main definitions

* `TopologicalRecursion.Local.Series`: the ring of these series.
* `TopologicalRecursion.Local.qSum`: `∑ d, q d * Y d`.
* `TopologicalRecursion.Local.uSum`: `∑ M, u ^ M * Y M`.

## Main results

* `TopologicalRecursion.Local.qSum_comm`: two such sums commute.
* `TopologicalRecursion.Local.pderiv_qSum`, `TopologicalRecursion.Local.pderiv_uSum`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries Finsupp

/-- The variables: the times, the genus variable and the deformation parameter. -/
abbrev Var : Type := ℕ ⊕ Bool

/-- The power series in the times, the genus variable and the deformation parameter. -/
abbrev Series : Type := MvPowerSeries Var ℂ

/-- The index of the time `t k`. -/
abbrev timeVar (k : ℕ) : Var := Sum.inl k

/-- The index of the genus variable. -/
abbrev genusVar : Var := Sum.inr true

/-- The index of the deformation parameter. -/
abbrev flowVar : Var := Sum.inr false

/-- The genus variable `ħ`. -/
def hbar : Series := X genusVar

/-- The deformation parameter `u`. -/
def flow : Series := X flowVar

/-- The shifted time `q d = t d - δ d 1`. -/
def shiftedTime (d : ℕ) : Series := X (timeVar d) - if d = 1 then 1 else 0

/-- The derivative in the time `t k`. -/
abbrev dT (k : ℕ) : Derivation ℂ Series Series := pderiv ℂ (timeVar k)

/-- The derivative in the deformation parameter. -/
abbrev dU : Derivation ℂ Series Series := pderiv ℂ flowVar

/-- The times that occur in an exponent. -/
def timeSupport (n : Var →₀ ℕ) : Finset ℕ :=
  n.support.preimage Sum.inl Sum.inl_injective.injOn

theorem mem_timeSupport {n : Var →₀ ℕ} {d : ℕ} : d ∈ timeSupport n ↔ n (timeVar d) ≠ 0 := by
  simp [timeSupport, Finsupp.mem_support_iff]

/-- The coefficient of a multiple by a variable. -/
theorem coeff_X_mul' (v : Var) (F : Series) (n : Var →₀ ℕ) :
    coeff n (X v * F) = if 1 ≤ n v then coeff (n - single v 1) F else 0 := by
  classical
  rw [X, coeff_monomial_mul, one_mul]
  simp only [Finsupp.single_le_iff]

/-- The variable `X v` is not a zero divisor. -/
theorem eq_zero_of_X_mul_eq_zero {v : Var} {F : Series} (h : X v * F = 0) : F = 0 := by
  ext n
  have := congrArg (coeff (n + single v 1)) h
  rw [coeff_X_mul', if_pos (by simp)] at this
  simpa using this

/-- The derivative in a variable other than `v` commutes with `X v`. -/
theorem pderiv_X_mul_of_ne {v w : Var} (h : v ≠ w) (F : Series) :
    pderiv ℂ w (X v * F) = X v * pderiv ℂ w F := by
  rw [Derivation.leibniz, pderiv_X_of_ne h]
  simp

theorem dT_hbar_mul (k : ℕ) (F : Series) : dT k (hbar * F) = hbar * dT k F :=
  pderiv_X_mul_of_ne (by simp) F

theorem dU_hbar_mul (F : Series) : dU (hbar * F) = hbar * dU F :=
  pderiv_X_mul_of_ne (by simp) F

theorem dT_flow_mul (k : ℕ) (F : Series) : dT k (flow * F) = flow * dT k F :=
  pderiv_X_mul_of_ne (by simp) F

theorem dT_flow_pow_mul (k M : ℕ) (F : Series) : dT k (flow ^ M * F) = flow ^ M * dT k F := by
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ', mul_assoc, mul_assoc, dT_flow_mul, ih]

theorem dT_shiftedTime (k d : ℕ) : dT k (shiftedTime d) = if d = k then 1 else 0 := by
  rw [shiftedTime, map_sub]
  have h1 : dT k (if d = 1 then (1 : Series) else 0) = 0 := by
    split_ifs <;> simp [Derivation.map_one_eq_zero]
  rw [h1, sub_zero]
  rcases eq_or_ne d k with rfl | h
  · simp
  · rw [pderiv_X_of_ne (by simpa using h), if_neg h]

theorem dU_shiftedTime (d : ℕ) : dU (shiftedTime d) = 0 := by
  rw [shiftedTime, map_sub, pderiv_X_of_ne (by simp)]
  split_ifs <;> simp [Derivation.map_one_eq_zero]

/-- Derivatives commute. -/
theorem pderiv_comm (v w : Var) (F : Series) :
    pderiv ℂ v (pderiv ℂ w F) = pderiv ℂ w (pderiv ℂ v F) := by
  classical
  rcases eq_or_ne v w with rfl | h
  · rfl
  ext n
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h),
    add_zero]
  rw [add_right_comm n (single v 1) (single w 1)]
  ring

/-! ### Sums over the shifted times -/

/-- The sum `∑ d, q d * Y d` over all `d`, coefficientwise. -/
def qSum (Y : ℕ → Series) : Series := fun n =>
  (∑ d ∈ timeSupport n, coeff (n - single (timeVar d) 1) (Y d)) - coeff n (Y 1)

theorem coeff_qSum (Y : ℕ → Series) (n : Var →₀ ℕ) :
    coeff n (qSum Y) =
      (∑ d ∈ timeSupport n, coeff (n - single (timeVar d) 1) (Y d)) - coeff n (Y 1) := by
  rw [coeff_apply]
  rfl

/-- At one coefficient the sum is a finite sum. -/
theorem coeff_qSum_eq_sum (Y : ℕ → Series) {n : Var →₀ ℕ} {s : Finset ℕ}
    (hs : timeSupport n ⊆ s) (h1 : 1 ∈ s) :
    coeff n (qSum Y) = coeff n (∑ d ∈ s, shiftedTime d * Y d) := by
  classical
  have h : ∀ d, coeff n (shiftedTime d * Y d) =
      (if n (timeVar d) ≠ 0 then coeff (n - single (timeVar d) 1) (Y d) else 0) -
        if d = 1 then coeff n (Y d) else 0 := by
    intro d
    rw [shiftedTime, sub_mul, map_sub, coeff_X_mul']
    simp only [Nat.one_le_iff_ne_zero]
    split_ifs <;> simp
  simp only [coeff_qSum, map_sum, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos h1]
  congr 1
  refine Finset.sum_subset_zero_on_sdiff hs (fun d hd => ?_) fun d hd => ?_
  · simp [mem_timeSupport] at hd
    simp [hd.2]
  · simp [mem_timeSupport.1 hd]

/-- A bound for the times in an exponent. -/
theorem exists_timeSupport_subset (n : Var →₀ ℕ) :
    ∃ s : Finset ℕ, timeSupport n ⊆ s ∧ 1 ∈ s :=
  ⟨insert 1 (timeSupport n), Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩

theorem qSum_add (Y Z : ℕ → Series) : qSum (fun d => Y d + Z d) = qSum Y + qSum Z := by
  ext n
  simp only [coeff_qSum, map_add, Finset.sum_add_distrib]
  ring

theorem qSum_sub (Y Z : ℕ → Series) : qSum (fun d => Y d - Z d) = qSum Y - qSum Z := by
  ext n
  simp only [coeff_qSum, map_sub, Finset.sum_sub_distrib]
  ring

theorem qSum_zero : qSum (fun _ => 0) = 0 := by
  ext n
  simp [coeff_qSum]

theorem qSum_mul_left (F : Series) (Y : ℕ → Series) :
    qSum (fun d => F * Y d) = F * qSum Y := by
  classical
  ext n
  obtain ⟨s, hs, h1⟩ := exists_timeSupport_subset n
  have hsub : ∀ p ∈ Finset.antidiagonal n, timeSupport p.2 ⊆ s := by
    intro p hp d hd
    refine hs (mem_timeSupport.2 fun h => mem_timeSupport.1 hd ?_)
    rw [← Finset.mem_antidiagonal.1 hp, Finsupp.add_apply] at h
    omega
  rw [coeff_qSum_eq_sum _ hs h1, coeff_mul]
  simp only [mul_left_comm _ F, ← Finset.mul_sum, coeff_mul]
  exact Finset.sum_congr rfl fun p hp => by rw [coeff_qSum_eq_sum _ (hsub p hp) h1]

theorem qSum_smul (c : ℂ) (Y : ℕ → Series) : qSum (fun d => c • Y d) = c • qSum Y := by
  simp only [smul_eq_C_mul, qSum_mul_left]

theorem qSum_finset_sum {ι : Type*} (s : Finset ι) (Y : ι → ℕ → Series) :
    qSum (fun d => ∑ i ∈ s, Y i d) = ∑ i ∈ s, qSum (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qSum_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, qSum_add, ih]

/-- The derivative in a time. -/
theorem pderiv_qSum (k : ℕ) (Y : ℕ → Series) :
    dT k (qSum Y) = Y k + qSum fun d => dT k (Y d) := by
  classical
  ext n
  obtain ⟨s, hs, h1⟩ := exists_timeSupport_subset n
  set s' := insert k s
  have hs' : timeSupport n ⊆ s' := hs.trans (Finset.subset_insert _ _)
  have h1' : 1 ∈ s' := Finset.mem_insert_of_mem h1
  have hsk : timeSupport (n + single (timeVar k) 1) ⊆ s' := by
    intro d hd
    rcases eq_or_ne d k with rfl | hdk
    · exact Finset.mem_insert_self _ _
    · refine hs' (mem_timeSupport.2 ?_)
      have h := mem_timeSupport.1 hd
      simpa [Ne.symm hdk] using h
  have e : dT k (∑ d ∈ s', shiftedTime d * Y d) =
      Y k + ∑ d ∈ s', shiftedTime d * dT k (Y d) := by
    rw [map_sum]
    simp only [Derivation.leibniz, dT_shiftedTime, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_insert_self k s)]
    ring
  rw [map_add, coeff_qSum_eq_sum _ hs' h1', ← map_add, ← e, coeff_pderiv, coeff_pderiv,
    coeff_qSum_eq_sum _ hsk h1']

/-- The derivative in the deformation parameter. -/
theorem dU_qSum (Y : ℕ → Series) : dU (qSum Y) = qSum fun d => dU (Y d) := by
  classical
  ext n
  obtain ⟨s, hs, h1⟩ := exists_timeSupport_subset n
  have hs' : timeSupport (n + single flowVar 1) ⊆ s := by
    intro d hd
    refine hs (mem_timeSupport.2 ?_)
    have h := mem_timeSupport.1 hd
    simpa using h
  have e : dU (∑ d ∈ s, shiftedTime d * Y d) = ∑ d ∈ s, shiftedTime d * dU (Y d) := by
    rw [map_sum]
    simp [Derivation.leibniz, dU_shiftedTime]
  rw [coeff_qSum_eq_sum _ hs h1, ← e, coeff_pderiv, coeff_pderiv,
    coeff_qSum_eq_sum _ hs' h1]

/-- Two sums over the shifted times commute. -/
theorem qSum_comm (Y : ℕ → ℕ → Series) :
    qSum (fun d => qSum (Y d)) = qSum fun e => qSum fun d => Y d e := by
  classical
  ext n
  obtain ⟨s, hs, h1⟩ := exists_timeSupport_subset n
  have hmul : ∀ (d : ℕ) (Z : ℕ → Series),
      coeff n (shiftedTime d * qSum Z) = coeff n (shiftedTime d * ∑ e ∈ s, shiftedTime e * Z e) := by
    intro d Z
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_qSum_eq_sum _ ?_ h1]
    intro e he
    refine hs (mem_timeSupport.2 fun h => mem_timeSupport.1 he ?_)
    rw [← Finset.mem_antidiagonal.1 hp, Finsupp.add_apply] at h
    omega
  rw [coeff_qSum_eq_sum _ hs h1, coeff_qSum_eq_sum _ hs h1, map_sum, map_sum]
  simp only [hmul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by
    rw [mul_left_comm]

/-! ### Sums over the powers of the deformation parameter -/

/-- The sum `∑ M, u ^ M * Y M` over all `M`, coefficientwise. -/
def uSum (Y : ℕ → Series) : Series := fun n =>
  ∑ M ∈ Finset.range (n flowVar + 1), coeff (n - single flowVar M) (Y M)

theorem coeff_uSum (Y : ℕ → Series) (n : Var →₀ ℕ) :
    coeff n (uSum Y) =
      ∑ M ∈ Finset.range (n flowVar + 1), coeff (n - single flowVar M) (Y M) := by
  rw [coeff_apply]
  rfl

/-- At one coefficient the sum is a finite sum. -/
theorem coeff_uSum_eq_sum (Y : ℕ → Series) {n : Var →₀ ℕ} {N : ℕ} (hN : n flowVar < N) :
    coeff n (uSum Y) = coeff n (∑ M ∈ Finset.range N, flow ^ M * Y M) := by
  classical
  have h : ∀ M, coeff n (flow ^ M * Y M) =
      if M ∈ Finset.range (n flowVar + 1) then coeff (n - single flowVar M) (Y M) else 0 := by
    intro M
    rw [flow, X_pow_eq, coeff_monomial_mul, one_mul]
    simp only [Finsupp.single_le_iff, Finset.mem_range, Nat.lt_succ_iff]
  rw [coeff_uSum, map_sum]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.range_mono hN)]

theorem uSum_add (Y Z : ℕ → Series) : uSum (fun M => Y M + Z M) = uSum Y + uSum Z := by
  ext n
  simp only [coeff_uSum, map_add, Finset.sum_add_distrib]

theorem uSum_mul_left (F : Series) (Y : ℕ → Series) :
    uSum (fun M => F * Y M) = F * uSum Y := by
  classical
  ext n
  rw [coeff_uSum_eq_sum _ (Nat.lt_succ_self _), coeff_mul]
  simp only [mul_left_comm _ F, ← Finset.mul_sum, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_uSum_eq_sum Y (n := p.2) (N := (n flowVar).succ) (by
    rw [← Finset.mem_antidiagonal.1 hp, Finsupp.add_apply]; omega)]

/-- The derivative in a time. -/
theorem pderiv_uSum (k : ℕ) (Y : ℕ → Series) :
    dT k (uSum Y) = uSum fun M => dT k (Y M) := by
  classical
  ext n
  have e : dT k (∑ M ∈ Finset.range (n flowVar + 1), flow ^ M * Y M) =
      ∑ M ∈ Finset.range (n flowVar + 1), flow ^ M * dT k (Y M) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun M _ => dT_flow_pow_mul k M (Y M)
  rw [coeff_uSum_eq_sum _ (Nat.lt_succ_self _), ← e, coeff_pderiv, coeff_pderiv,
    coeff_uSum_eq_sum _ (N := n flowVar + 1) (by simp)]

/-- The derivative in the deformation parameter. -/
theorem dU_uSum (Y : ℕ → Series) :
    dU (uSum Y) = uSum (fun M => dU (Y M)) + uSum fun M => ((M : ℂ) + 1) • Y (M + 1) := by
  classical
  ext n
  set N := n flowVar + 1
  have hX : dU flow = 1 := pderiv_X_self
  have e : dU (∑ M ∈ Finset.range (N + 1), flow ^ M * Y M) =
      (∑ M ∈ Finset.range (N + 1), flow ^ M * dU (Y M)) +
        ∑ M ∈ Finset.range N, flow ^ M * (((M : ℂ) + 1) • Y (M + 1)) := by
    rw [map_sum]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hX, smul_eq_mul, nsmul_eq_mul,
      mul_one, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ' _ N]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [smul_eq_C_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  rw [map_add, coeff_uSum_eq_sum _ (N := N + 1) (by omega),
    coeff_uSum_eq_sum (fun M => ((M : ℂ) + 1) • Y (M + 1)) (N := N) (by omega), ← map_add, ← e,
    coeff_pderiv, coeff_pderiv,
    coeff_uSum_eq_sum _ (n := n + single flowVar 1) (N := N + 1) (by simp [N])]

end TopologicalRecursion.Local
