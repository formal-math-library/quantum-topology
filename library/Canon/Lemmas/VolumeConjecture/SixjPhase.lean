/-
The maximum of the exponent of a hyperbolic quantum 6j-symbol.
-/
import Canon.Geometry.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Cofactor
import Canon.Lemmas.VolumeConjecture.SixjPhaseIdentity

/-!
# The maximum of the exponent of a hyperbolic 6j-symbol

For signed angles `α` whose absolute values have sums below `π` at each vertex, write the exponent
`Real.quantumSixjExponent` at `2π - y`.  On its interval it increases up to the only zero of
`VolumeConjecture.phaseCrit` and decreases afterwards.

## Main results

* `VolumeConjecture.exists_phaseCrit_eq_zero`, `VolumeConjecture.phaseCrit_pos_iff`.
* `VolumeConjecture.sixjMax_eq`: the greatest value is the value at the critical point.
* `VolumeConjecture.isGreatest_quantumSixjExponent`: the same in the variable `x` of the sum.
* `VolumeConjecture.sixjTotal_zero`: at `α = 0` the total is `8 Λ(π/4)`.
-/

noncomputable section

open Real Set
open UpperHalfSpace.TruncatedTetrahedron (IsHyperidealAngles isHyperidealAngles_iff)

namespace VolumeConjecture

/-- Half the sums of the angles at the four vertices. -/
def triadHalfSum (α : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![(α 0 + α 1 + α 2) / 2, (α 0 + α 4 + α 5) / 2, (α 1 + α 3 + α 5) / 2, (α 2 + α 3 + α 4) / 2]

/-- Half the sums of the angles on the three quadrilaterals. -/
def quadHalfSum (α : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(α 0 + α 1 + α 3 + α 4) / 2, (α 0 + α 2 + α 3 + α 5) / 2, (α 1 + α 2 + α 4 + α 5) / 2]

/-- The exponent of the summands at `z = 2π - y`. -/
def sixjPhase (α : Fin 6 → ℝ) (y : ℝ) : ℝ :=
  ∑ j, Hyperbolic.lobachevsky (π / 2 - y - triadHalfSum α j) +
    ∑ i, Hyperbolic.lobachevsky (y + quadHalfSum α i) + Hyperbolic.lobachevsky y

/-- The function whose sign is that of the derivative of `sixjPhase`. -/
def phaseCrit (α : Fin 6 → ℝ) (y : ℝ) : ℝ :=
  critFun (α 0 / 2) (α 1 / 2) (α 2 / 2) (α 5 / 2) (α 4 / 2) (α 3 / 2) y

/-- The lower end of the interval of `y`. -/
def phaseLower (α : Fin 6 → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun i => -quadHalfSum α i)

/-- The upper end of the interval of `y`. -/
def phaseUpper (α : Fin 6 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => π / 2 - triadHalfSum α j

/-- The greatest value of `sixjPhase` on its interval. -/
def sixjMax (α : Fin 6 → ℝ) : ℝ := sSup (sixjPhase α '' Icc (phaseLower α) (phaseUpper α))

/-- The Lobachevsky terms of the four triangle coefficients. -/
def sixjVolumeSum (α : Fin 6 → ℝ) : ℝ :=
  let b := fun i => π / 2 + α i / 2
  quantumSixjVolumeTerm (b 0) (b 1) (b 2) + quantumSixjVolumeTerm (b 0) (b 4) (b 5) +
    quantumSixjVolumeTerm (b 3) (b 1) (b 5) + quantumSixjVolumeTerm (b 3) (b 4) (b 2)

/-- Half the exponential growth rate of the 6j-symbol. -/
def sixjTotal (α : Fin 6 → ℝ) : ℝ := sixjMax α + sixjVolumeSum α

/-- The critical function in cosines and sines. -/
theorem phaseCrit_eq (α : Fin 6 → ℝ) (y : ℝ) : phaseCrit α y =
    ∏ j, cos (y + triadHalfSum α j) - (∏ i, sin (y + quadHalfSum α i)) * sin y := by
  simp only [phaseCrit, critFun, triadHalfSum, quadHalfSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val]
  ring_nf

/-- The critical function is continuous. -/
theorem continuous_phaseCrit (α : Fin 6 → ℝ) : Continuous (phaseCrit α) := by
  unfold phaseCrit critFun
  fun_prop

/-- Hyperideal angles bound the half sums and their differences. -/
theorem phase_bounds {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) :
    (∀ j, |triadHalfSum α j| < π / 2) ∧
      ∀ i j, |quadHalfSum α i - triadHalfSum α j| < π / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 h
  have hl := fun i => neg_abs_le (α i)
  have hu := fun i => le_abs_self (α i)
  refine ⟨fun j => ?_, fun i j => ?_⟩ <;> rw [abs_lt] <;>
    [skip; fin_cases i] <;> fin_cases j <;> simp [triadHalfSum, quadHalfSum] <;> constructor <;>
    linarith [hl 0, hl 1, hl 2, hl 3, hl 4, hl 5, hu 0, hu 1, hu 2, hu 3, hu 4, hu 5]

/-- For hyperideal angles the interval is non-empty. -/
theorem phaseLower_lt_phaseUpper {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) :
    phaseLower α < phaseUpper α := by
  obtain ⟨hp, hs⟩ := phase_bounds h
  refine (Finset.lt_inf'_iff _).2 fun j _ => max_lt ?_ ((Finset.sup'_lt_iff _).2 fun i _ => ?_)
  · linarith [(abs_lt.1 (hp j)).2]
  · linarith [(abs_lt.1 (hs i j)).1]

/-- The closed interval is cut out by the linear bounds. -/
theorem mem_phaseIcc {α : Fin 6 → ℝ} {y : ℝ} : y ∈ Icc (phaseLower α) (phaseUpper α) ↔
    (0 ≤ y ∧ ∀ i, 0 ≤ y + quadHalfSum α i) ∧ ∀ j, y + triadHalfSum α j ≤ π / 2 := by
  simp only [mem_Icc, phaseLower, phaseUpper, max_le_iff, Finset.sup'_le_iff, Finset.le_inf'_iff,
    Finset.mem_univ, forall_const, neg_le_iff_add_nonneg, le_sub_iff_add_le]

/-- The open interval is cut out by the strict linear bounds. -/
theorem mem_phaseIoo {α : Fin 6 → ℝ} {y : ℝ} : y ∈ Ioo (phaseLower α) (phaseUpper α) ↔
    (0 < y ∧ ∀ i, 0 < y + quadHalfSum α i) ∧ ∀ j, y + triadHalfSum α j < π / 2 := by
  simp only [mem_Ioo, phaseLower, phaseUpper, max_lt_iff, Finset.sup'_lt_iff, Finset.lt_inf'_iff,
    Finset.mem_univ, forall_const, neg_lt_iff_pos_add, lt_sub_iff_add_lt]

/-- In the interval the sines and cosines are positive. -/
theorem phase_pos {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {y : ℝ}
    (hy : y ∈ Ioo (phaseLower α) (phaseUpper α)) :
    (∀ j, 0 < cos (y + triadHalfSum α j)) ∧ (∀ i, 0 < sin (y + quadHalfSum α i)) ∧
      0 < sin y := by
  obtain ⟨hp, hs⟩ := phase_bounds h
  obtain ⟨⟨hy0, hy1⟩, hy2⟩ := mem_phaseIoo.1 hy
  refine ⟨fun j => Real.cos_pos_of_mem_Ioo ⟨?_, hy2 j⟩,
    fun i => Real.sin_pos_of_pos_of_lt_pi (hy1 i) ?_, Real.sin_pos_of_pos_of_lt_pi hy0 ?_⟩
  · linarith [(abs_lt.1 (hp j)).1]
  · linarith [(abs_lt.1 (hs i 0)).2, hy2 0]
  · linarith [(abs_lt.1 (hp 0)).1, hy2 0, Real.pi_pos]

/-- The critical function is positive at the lower end. -/
theorem phaseCrit_lower_pos {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) :
    0 < phaseCrit α (phaseLower α) := by
  obtain ⟨hp, -⟩ := phase_bounds h
  have hlt := phaseLower_lt_phaseUpper h
  have hl0 : 0 ≤ phaseLower α := le_max_left _ _
  have hc : ∀ j, 0 < cos (phaseLower α + triadHalfSum α j) := fun j =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 (hp j)).1], by
      linarith [(Finset.lt_inf'_iff _).1 hlt j (Finset.mem_univ j)]⟩
  have hzero : (∏ i, sin (phaseLower α + quadHalfSum α i)) * sin (phaseLower α) = 0 := by
    rcases max_choice 0 (Finset.univ.sup' Finset.univ_nonempty fun i => -quadHalfSum α i) with
      h0 | h0
    · rw [show phaseLower α = 0 from h0, Real.sin_zero, mul_zero]
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun i => -quadHalfSum α i
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
      rw [show phaseLower α = -quadHalfSum α i from h0.trans hi, neg_add_cancel, Real.sin_zero]
  rw [phaseCrit_eq, hzero, sub_zero]
  exact Finset.prod_pos fun j _ => hc j

/-- The critical function is negative at the upper end. -/
theorem phaseCrit_upper_neg {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) :
    phaseCrit α (phaseUpper α) < 0 := by
  obtain ⟨hp, hs⟩ := phase_bounds h
  have hlt := phaseLower_lt_phaseUpper h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j => π / 2 - triadHalfSum α j
  have hu : phaseUpper α = π / 2 - triadHalfSum α j := hj
  have hlow := max_lt_iff.1 hlt
  have hsin : ∀ i, 0 < sin (phaseUpper α + quadHalfSum α i) := fun i =>
    Real.sin_pos_of_pos_of_lt_pi (by
      linarith [(Finset.sup'_lt_iff _).1 hlow.2 i (Finset.mem_univ i)]) (by
      rw [hu]; linarith [(abs_lt.1 (hs i j)).2])
  have hsin0 : 0 < sin (phaseUpper α) :=
    Real.sin_pos_of_pos_of_lt_pi hlow.1 (by rw [hu]; linarith [(abs_lt.1 (hp j)).1, Real.pi_pos])
  have hzero : ∏ j, cos (phaseUpper α + triadHalfSum α j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hu, sub_add_cancel, Real.cos_pi_div_two])
  rw [phaseCrit_eq, hzero, zero_sub, neg_lt_zero]
  exact mul_pos (Finset.prod_pos fun i _ => hsin i) hsin0

/-- A trigonometric polynomial of degree one in `2y` positive at `l` and negative at `r < l + π`
has at most one zero between them. -/
theorem eq_of_trig_eq_zero {A B C l r y₁ y₂ : ℝ} (hr : r < l + π) (h₁ : y₁ ∈ Ioo l r)
    (h₂ : y₂ ∈ Ioo l r) (hl : 0 < A * cos (2 * l) + B * sin (2 * l) + C)
    (hr' : A * cos (2 * r) + B * sin (2 * r) + C < 0)
    (e₁ : A * cos (2 * y₁) + B * sin (2 * y₁) + C = 0)
    (e₂ : A * cos (2 * y₂) + B * sin (2 * y₂) + C = 0) : y₁ = y₂ := by
  set R := fun y => A * cos (2 * y) + B * sin (2 * y) + C with hR
  have hquad : ∀ y, R y = (A + C) * cos y ^ 2 + 2 * B * cos y * sin y + (C - A) * sin y ^ 2 := by
    intro y
    simp only [hR, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (A - C) * Real.sin_sq_add_cos_sq y
  set K := (A + C) * (cos y₁ * cos y₂) + B * (cos y₁ * sin y₂ + sin y₁ * cos y₂) +
    (C - A) * (sin y₁ * sin y₂) with hK
  have key : ∀ v, R v * sin (y₂ - y₁) ^ 2 = 2 * sin (y₂ - v) * sin (v - y₁) * K := by
    intro v
    have f1 : R y₁ = 0 := e₁
    have f2 : R y₂ = 0 := e₂
    rw [hquad] at f1 f2 ⊢
    simp only [Real.sin_sub, hK]
    linear_combination (sin y₂ * cos v - cos y₂ * sin v) ^ 2 * f1 +
      (sin v * cos y₁ - cos v * sin y₁) ^ 2 * f2
  by_contra hne
  have hd : 0 < sin (y₂ - y₁) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 => hne ?_
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [h₁.1, h₁.2, h₂.1, h₂.2])
      (by linarith [h₁.1, h₁.2, h₂.1, h₂.2])).1 h0
    linarith
  have s1 : sin (y₂ - l) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith [h₂.1])
    (by linarith [h₂.2])
  have s2 : sin (l - y₁) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h₁.1])
    (by linarith [h₁.2])
  have s3 : sin (y₂ - r) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h₂.2])
    (by linarith [h₂.1])
  have s4 : sin (r - y₁) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith [h₁.2])
    (by linarith [h₁.1])
  have k1 := key l
  have k2 := key r
  have p1 : 0 < R l * sin (y₂ - y₁) ^ 2 := mul_pos hl hd
  have p2 : R r * sin (y₂ - y₁) ^ 2 < 0 := mul_neg_of_neg_of_pos hr' hd
  rw [k1] at p1; rw [k2] at p2
  have q1 : 2 * sin (y₂ - l) * sin (l - y₁) < 0 := mul_neg_of_pos_of_neg (by positivity) s2
  have q2 : 2 * sin (y₂ - r) * sin (r - y₁) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos s3) s4
  rcases le_or_gt 0 K with hK' | hK'
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg q1.le hK']
  · nlinarith [mul_pos_of_neg_of_neg q2 hK']

/-- The critical point is unique. -/
theorem phaseCrit_zero_unique {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {y₁ y₂ : ℝ}
    (h₁ : y₁ ∈ Ioo (phaseLower α) (phaseUpper α)) (h₂ : y₂ ∈ Ioo (phaseLower α) (phaseUpper α))
    (e₁ : phaseCrit α y₁ = 0) (e₂ : phaseCrit α y₂ = 0) : y₁ = y₂ := by
  have hlen : phaseUpper α < phaseLower α + π := by
    have h1 : 0 ≤ phaseLower α := le_max_left _ _
    have h2 : phaseUpper α ≤ π / 2 - triadHalfSum α 0 := Finset.inf'_le _ (Finset.mem_univ _)
    linarith [(abs_lt.1 ((phase_bounds h).1 0)).1]
  refine eq_of_trig_eq_zero hlen h₁ h₂ ((phaseCrit_lower_pos h).trans_eq (critFun_eq ..))
    ((critFun_eq ..).symm.trans_lt (phaseCrit_upper_neg h))
    ((critFun_eq ..).symm.trans e₁) ((critFun_eq ..).symm.trans e₂)

/-- **The critical point exists.** -/
theorem exists_phaseCrit_eq_zero {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) :
    ∃ y ∈ Ioo (phaseLower α) (phaseUpper α), phaseCrit α y = 0 :=
  intermediate_value_Ioo' (phaseLower_lt_phaseUpper h).le (continuous_phaseCrit α).continuousOn
    ⟨phaseCrit_upper_neg h, phaseCrit_lower_pos h⟩

/-- `phaseCrit` is positive exactly before the critical point. -/
theorem phaseCrit_pos_iff {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {c y : ℝ}
    (hc : c ∈ Ioo (phaseLower α) (phaseUpper α)) (hc0 : phaseCrit α c = 0)
    (hy : y ∈ Ioo (phaseLower α) (phaseUpper α)) : 0 < phaseCrit α y ↔ y < c := by
  constructor
  · intro hpos
    by_contra hle
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hy.2.le (continuous_phaseCrit α).continuousOn
      ⟨phaseCrit_upper_neg h, hpos⟩
    have := phaseCrit_zero_unique h ⟨hy.1.trans hz.1, hz.2⟩ hc hz0 hc0
    linarith [hz.1, not_lt.1 hle]
  · intro hlt
    by_contra hle
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Ioc (phaseLower α) y, phaseCrit α z = 0 :=
      intermediate_value_Ioc' hy.1.le (continuous_phaseCrit α).continuousOn
        ⟨not_lt.1 hle, phaseCrit_lower_pos h⟩
    have := phaseCrit_zero_unique h ⟨hz.1, hz.2.trans_lt hy.2⟩ hc hz0 hc0
    linarith [hz.2]

/-- The exponent is continuous. -/
theorem continuous_sixjPhase (α : Fin 6 → ℝ) : Continuous (sixjPhase α) := by
  have := Hyperbolic.lobachevsky_continuous
  unfold sixjPhase
  fun_prop

/-- The derivative of `sixjPhase` in `y`. -/
theorem hasDerivAt_sixjPhase {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {y : ℝ}
    (hy : y ∈ Ioo (phaseLower α) (phaseUpper α)) :
    HasDerivAt (sixjPhase α) (log (∏ j, cos (y + triadHalfSum α j)) -
      log ((∏ i, sin (y + quadHalfSum α i)) * sin y)) y := by
  obtain ⟨hc, hs, hy0⟩ := phase_pos h hy
  have d1 : ∀ j, HasDerivAt (fun u => Hyperbolic.lobachevsky (π / 2 - u - triadHalfSum α j))
      (log (2 * cos (y + triadHalfSum α j))) y := fun j => by
    have hsin : sin (π / 2 - id y - triadHalfSum α j) = cos (y + triadHalfSum α j) := by
      rw [id, sub_sub, Real.sin_pi_div_two_sub]
    have := (Hyperbolic.hasDerivAt_lobachevsky_log (by rw [hsin]; exact (hc j).ne')).comp y
      (((hasDerivAt_id y).const_sub (π / 2)).sub_const (triadHalfSum α j))
    rw [hsin, mul_neg_one, neg_neg] at this
    exact this
  have d2 : ∀ c, sin (y + c) ≠ 0 →
      HasDerivAt (fun u => Hyperbolic.lobachevsky (u + c)) (-log (2 * sin (y + c))) y :=
    fun c hc' => by
    have := (Hyperbolic.hasDerivAt_lobachevsky_log hc').comp y ((hasDerivAt_id y).add_const c)
    rw [mul_one] at this
    exact this
  have := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => d1 j).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => d2 _ (hs i).ne')).add
    (Hyperbolic.hasDerivAt_lobachevsky_log hy0.ne')
  refine this.congr_deriv ?_
  rw [Real.log_prod fun j _ => (hc j).ne',
    Real.log_mul (Finset.prod_pos fun i _ => hs i).ne' hy0.ne',
    Real.log_prod fun i _ => (hs i).ne', Real.log_mul two_ne_zero hy0.ne',
    Finset.sum_congr rfl fun j _ => Real.log_mul two_ne_zero (hc j).ne',
    Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ => Real.log_mul two_ne_zero (hs i).ne',
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The greatest value is at the critical point.** -/
theorem isGreatest_sixjPhase {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {c : ℝ}
    (hc : c ∈ Ioo (phaseLower α) (phaseUpper α)) (hc0 : phaseCrit α c = 0) :
    IsGreatest (sixjPhase α '' Icc (phaseLower α) (phaseUpper α)) (sixjPhase α c) := by
  have hsign : ∀ y ∈ Ioo (phaseLower α) (phaseUpper α), 0 < ∏ j, cos (y + triadHalfSum α j) ∧
      0 < (∏ i, sin (y + quadHalfSum α i)) * sin y := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := phase_pos h hy
    exact ⟨Finset.prod_pos fun j _ => h1 j, mul_pos (Finset.prod_pos fun i _ => h2 i) h3⟩
  have hmono : StrictMonoOn (sixjPhase α) (Icc (phaseLower α) c) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_sixjPhase α).continuousOn fun y hy => by
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (phaseLower α) (phaseUpper α) := ⟨hy.1, hy.2.trans hc.2⟩
      obtain ⟨h1, h2⟩ := hsign y hy'
      have hpos := (phaseCrit_pos_iff h hc hc0 hy').2 hy.2
      rw [phaseCrit_eq] at hpos
      rw [(hasDerivAt_sixjPhase h hy').deriv]
      exact sub_pos.2 (Real.log_lt_log h2 (by linarith))
  have hanti : StrictAntiOn (sixjPhase α) (Icc c (phaseUpper α)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_sixjPhase α).continuousOn fun y hy => by
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (phaseLower α) (phaseUpper α) := ⟨hc.1.trans hy.1, hy.2⟩
      obtain ⟨h1, h2⟩ := hsign y hy'
      have hle : phaseCrit α y < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun hp => ?_) fun he => ?_
        · linarith [(phaseCrit_pos_iff h hc hc0 hy').1 hp, hy.1]
        · linarith [phaseCrit_zero_unique h hy' hc he hc0, hy.1]
      rw [phaseCrit_eq] at hle
      rw [(hasDerivAt_sixjPhase h hy').deriv]
      exact sub_neg.2 (Real.log_lt_log h1 (by linarith))
  refine ⟨⟨c, Ioo_subset_Icc_self hc, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rcases le_total y c with hle | hle
  · exact hmono.monotoneOn ⟨hy.1, hle⟩ ⟨hc.1.le, le_rfl⟩ hle
  · exact hanti.antitoneOn ⟨le_rfl, hc.2.le⟩ ⟨hle, hy.2⟩ hle

/-- The greatest value is the value at the zero of the critical function. -/
theorem sixjMax_eq {α : Fin 6 → ℝ} (h : IsHyperidealAngles α) {c : ℝ}
    (hc : c ∈ Ioo (phaseLower α) (phaseUpper α)) (hc0 : phaseCrit α c = 0) :
    sixjMax α = sixjPhase α c :=
  (isGreatest_sixjPhase h hc hc0).csSup_eq

/-- **The greatest exponent of the summands**, in the variable of the sum. -/
theorem isGreatest_quantumSixjExponent {θ : Fin 6 → ℝ}
    (h : IsHyperidealAngles fun i => 2 * π * (θ i - 1 / 2)) {τ : Fin 4 → ℝ}
    (hτ : τ = ![θ 0 + θ 1 + θ 2, θ 0 + θ 4 + θ 5, θ 1 + θ 3 + θ 5, θ 2 + θ 3 + θ 4])
    {σ : Fin 3 → ℝ} (hσ : σ = ![θ 0 + θ 1 + θ 3 + θ 4, θ 0 + θ 2 + θ 3 + θ 5,
      θ 1 + θ 2 + θ 4 + θ 5]) :
    IsGreatest ((fun x => quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x)) ''
      {x | x ≤ 2 ∧ (∀ j, τ j ≤ x) ∧ ∀ i, x ≤ σ i})
      (sixjMax fun i => 2 * π * (θ i - 1 / 2)) := by
  set α : Fin 6 → ℝ := fun i => 2 * π * (θ i - 1 / 2) with hα
  obtain ⟨c, hc, hc0⟩ := exists_phaseCrit_eq_zero h
  have hpi := Real.pi_pos
  have ht : ∀ j, π * τ j = 3 * π / 2 + triadHalfSum α j := fun j => by
    subst hτ; fin_cases j <;> simp [triadHalfSum, hα] <;> ring
  have hs : ∀ i, π * σ i = 2 * π + quadHalfSum α i := fun i => by
    subst hσ; fin_cases i <;> simp [quadHalfSum, hα] <;> ring
  have hval : ∀ x, quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x) =
      sixjPhase α (2 * π - π * x) := fun x => by
    have e : ∀ u, Real.lobachevsky u = Hyperbolic.lobachevsky u := fun u => rfl
    have hper : Hyperbolic.lobachevsky (π * x) = -Hyperbolic.lobachevsky (2 * π - π * x) := by
      have h1 : Hyperbolic.lobachevsky (2 * π - π * x) = Hyperbolic.lobachevsky (-(π * x)) := by
        rw [show 2 * π - π * x = -(π * x) + π + π by ring, Hyperbolic.lobachevsky_add_pi,
          Hyperbolic.lobachevsky_add_pi]
      rw [Hyperbolic.lobachevsky_neg] at h1
      linarith
    simp only [quantumSixjExponent, sixjPhase, e, ht, hs, hper, sub_neg_eq_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)) rfl <;> congr 1 <;> ring
  have hdom : ∀ x, (x ≤ 2 ∧ (∀ j, τ j ≤ x) ∧ ∀ i, x ≤ σ i) ↔
      2 * π - π * x ∈ Icc (phaseLower α) (phaseUpper α) := fun x => by
    rw [mem_phaseIcc]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨?_, fun i => ?_⟩, fun j => ?_⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ => ⟨?_, fun j => ?_, fun i => ?_⟩⟩
    · nlinarith
    · nlinarith [hs i, h3 i]
    · nlinarith [ht j, h2 j]
    · nlinarith
    · nlinarith [ht j, h2 j]
    · nlinarith [hs i, h3 i]
  have hset : (fun x => quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x)) ''
      {x | x ≤ 2 ∧ (∀ j, τ j ≤ x) ∧ ∀ i, x ≤ σ i} =
        sixjPhase α '' Icc (phaseLower α) (phaseUpper α) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hdom x).1 hx, (hval x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hyx : 2 * π - π * ((2 * π - y) / π) = y := by field_simp; ring
      exact ⟨(2 * π - y) / π, (hdom _).2 (hyx.symm ▸ hy), by simp only [hval, hyx]⟩
  rw [hset, sixjMax_eq h hc hc0]
  exact isGreatest_sixjPhase h hc hc0

/-- The terms of the triangle coefficients in the variables `π θ i`. -/
theorem sixjVolumeSum_eq (θ : Fin 6 → ℝ) :
    sixjVolumeSum (fun i => 2 * π * (θ i - 1 / 2)) =
      quantumSixjVolumeTerm (π * θ 0) (π * θ 1) (π * θ 2) +
        quantumSixjVolumeTerm (π * θ 0) (π * θ 4) (π * θ 5) +
        quantumSixjVolumeTerm (π * θ 3) (π * θ 1) (π * θ 5) +
        quantumSixjVolumeTerm (π * θ 3) (π * θ 4) (π * θ 2) := by
  have hb : ∀ i, π / 2 + 2 * π * (θ i - 1 / 2) / 2 = π * θ i := fun i => by ring
  simp only [sixjVolumeSum, hb]

/-- **At zero the total is the volume of the regular ideal octahedron.** -/
theorem sixjTotal_zero : sixjTotal 0 = 8 * Hyperbolic.lobachevsky (π / 4) := by
  have h : IsHyperidealAngles (0 : Fin 6 → ℝ) := by
    rw [isHyperidealAngles_iff]
    simp [Real.pi_pos]
  have hc : π / 4 ∈ Ioo (phaseLower (0 : Fin 6 → ℝ)) (phaseUpper 0) := by
    rw [mem_phaseIoo]
    refine ⟨⟨by positivity, fun i => ?_⟩, fun j => ?_⟩
    · fin_cases i <;> simp [quadHalfSum, Real.pi_pos]
    · fin_cases j <;> simp [triadHalfSum] <;> linarith [Real.pi_pos]
  have hc0 : phaseCrit 0 (π / 4) = 0 := by
    simp [phaseCrit, critFun, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have e : ∀ u, Real.lobachevsky u = Hyperbolic.lobachevsky u := fun u => rfl
  have hhalf : Hyperbolic.lobachevsky (π / 2) = 0 := by
    have h1 := Hyperbolic.lobachevsky_add_pi (-(π / 2))
    rw [Hyperbolic.lobachevsky_neg, show -(π / 2) + π = π / 2 by ring] at h1
    linarith
  rw [sixjTotal, sixjMax_eq h hc hc0, sixjPhase, sixjVolumeSum]
  simp [triadHalfSum, quadHalfSum, Fin.sum_univ_four, Fin.sum_univ_three,
    quantumSixjVolumeTerm, e, show π / 2 - π / 4 = π / 4 by ring]
  ring_nf
  rw [show π * (3 / 2) = π / 2 + π by ring, Hyperbolic.lobachevsky_add_pi,
    show π * (1 / 2) = π / 2 by ring, hhalf]
  ring

end VolumeConjecture
