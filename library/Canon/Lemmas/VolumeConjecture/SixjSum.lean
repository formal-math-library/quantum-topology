/-
The exponential growth of the sum in a hyperbolic quantum 6j-symbol at a root of unity.
-/
import Canon.Geometry.Hyperbolic.Lobachevsky
import Canon.Lemmas.VolumeConjecture.QuantumFactorial

/-!
# The sum in a quantum 6j-symbol at a root of unity

Let the triangles `T n j` and the squares `Q n i` of colours grow like `n τ j` and `n σ i`, with
`τ j < 2` and `0 < σ i - τ j < 1`.  In Costantino's hyperbolic range the summands of the
6j-symbol have, at `exp (2πi/n)`, leading coefficients of one phase, and their absolute values
are up to powers of `n` the exponentials of `VolumeConjecture.sixjTermExponent`.  So the sum
grows like its greatest summand.

## Main results

* `VolumeConjecture.tendsto_log_sum_exp_sixjTermExponent`: `π/n` times the logarithm of the sum
  tends to the maximum of `Real.quantumSixjExponent` over the summation interval.
-/

open Real Filter Topology

namespace VolumeConjecture

/-- The logarithm of the absolute value of the `z`-th summand of a quantum 6j-symbol with
triangles `T` and squares `Q` at `exp (2πi/n)`, up to powers of `n`. -/
noncomputable def sixjTermExponent (n : ℕ) (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) (z : ℕ) : ℝ :=
  logSinFactorial n (z + 1) - ∑ j, logSinFactorial n (z - T j) -
    ∑ i, logSinFactorial n (Q i - z)

/-- The indices of the summands that vanish to first order at `exp (2πi/n)`. -/
def sixjRange (n : ℕ) (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) : Finset ℕ :=
  {z ∈ Finset.range (2 * n - 1) | (∀ j, T j ≤ z) ∧ ∀ i, z ≤ Q i}

/-- The range of the sum is cut out by the triangles and squares. -/
theorem mem_sixjRange {n z : ℕ} {T : Fin 4 → ℕ} {Q : Fin 3 → ℕ} :
    z ∈ sixjRange n T Q ↔ z + 1 < 2 * n ∧ (∀ j, T j ≤ z) ∧ ∀ i, z ≤ Q i := by
  simp only [sixjRange, Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- The exponent of a summand is `-(n/π)` times the Lobachevsky sum, uniformly. -/
theorem eventually_abs_sixjTermExponent_sub_le {T : ℕ → Fin 4 → ℕ} {Q : ℕ → Fin 3 → ℕ}
    {τ : Fin 4 → ℝ} {σ : Fin 3 → ℝ}
    (hT : ∀ j, Tendsto (fun n => (T n j : ℝ) / n) atTop (𝓝 (τ j)))
    (hQ : ∀ i, Tendsto (fun n => (Q n i : ℝ) / n) atTop (𝓝 (σ i)))
    (hgap : ∀ i j, σ i - τ j < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ sixjRange n (T n) (Q n), ∀ x : ℝ,
      |(z : ℝ) / n - x| ≤ η →
      |π / n * sixjTermExponent n (T n) (Q n) z -
        quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x)| ≤ ε := by
  have hpi := Real.pi_pos
  set R : ℝ := π * 6 with hR
  obtain ⟨d, hd0, hd⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
      Hyperbolic.FigureEightLongitude.continuous_lobachevsky.continuousOn)
    (ε / 20) (by positivity)
  set η : ℝ := min (1 / 3) (d / (4 * π)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 3 := min_le_left _ _
  have hηd : π * η ≤ d / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 3) (d / (4 * π))) hpi.le
    rwa [show π * (d / (4 * π)) = d / 4 by field_simp] at h1
  -- the Lobachevsky function at two nearby arguments
  have hΛ : ∀ u v : ℝ, |u| ≤ 5 → |u - v| ≤ 3 * η →
      |Hyperbolic.lobachevsky (π * u) - Hyperbolic.lobachevsky (π * v)| ≤ ε / 20 := by
    intro u v hu huv
    have hmem : ∀ w : ℝ, |w| ≤ 6 → π * w ∈ Set.Icc (-R) R := fun w hw => by
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hpi]
      exact mul_le_mul_of_nonneg_left hw hpi.le
    have hv : |v| ≤ 6 := by
      rw [abs_le] at hu huv ⊢
      constructor <;> linarith
    have h := hd _ (hmem u (hu.trans (by norm_num))) _ (hmem v hv) (by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hpi]
      have := mul_le_mul_of_nonneg_left huv hpi.le
      linarith)
    rw [Real.dist_eq] at h
    exact h.le
  refine ⟨η, hη0, ?_⟩
  have hTη : ∀ᶠ n : ℕ in atTop, ∀ j, |(T n j : ℝ) / n - τ j| ≤ η :=
    eventually_all.2 fun j => (Metric.tendsto_nhds.1 (hT j) η hη0).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  have hQη : ∀ᶠ n : ℕ in atTop, ∀ i, |(Q n i : ℝ) / n - σ i| ≤ η :=
    eventually_all.2 fun i => (Metric.tendsto_nhds.1 (hQ i) η hη0).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  have hQT : ∀ᶠ n : ℕ in atTop, ∀ i j, ((Q n i : ℝ) - T n j) / n < 1 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h := (hQ i).sub (hT j)
      exact ((tendsto_order.1 h).2 1 (hgap i j)).mono fun n hn => by rwa [sub_div]
  have hone : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ η :=
    ((tendsto_order.1 tendsto_one_div_atTop_nhds_zero_nat).2 η hη0).mono fun n hn => hn.le
  filter_upwards [eventually_abs_logSinFactorial_sub_le (show 0 < ε / 20 by positivity),
    hTη, hQη, hQT, hone, eventually_gt_atTop 0] with n hF hT' hQ' hQT' hone' hn
  intro z hz x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hz2, hzT, hzQ⟩ := mem_sixjRange.1 hz
  have hQT'' : ∀ i j, Q n i < n + T n j := fun i j => by
    have := hQT' i j
    rw [div_lt_one hn'] at this
    have h : (Q n i : ℝ) < ((n + T n j : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  -- one factorial
  have hone_term : ∀ (k : ℕ) (u : ℝ), k ≤ 2 * n → |(k : ℝ) / n - u| ≤ 3 * η →
      |π / n * logSinFactorial n k + Hyperbolic.lobachevsky (π * u)| ≤ ε / 10 := by
    intro k u hk hku
    have h1 := hF k hk
    have hk5 : |(k : ℝ) / n| ≤ 5 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hn']
      have : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
      linarith
    have h2 := hΛ _ u hk5 hku
    rw [show π * ((k : ℝ) / n) = k * (π / n) by ring] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hz0 := hone_term (z + 1) x (by omega) (by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    rw [abs_le] at hx ⊢
    constructor <;> linarith)
  have hzTj : ∀ j, |π / n * logSinFactorial n (z - T n j) +
      Hyperbolic.lobachevsky (π * x - π * τ j)| ≤ ε / 10 := fun j => by
    rw [← mul_sub]
    refine hone_term _ _ (by omega) ?_
    rw [Nat.cast_sub (hzT j), sub_div]
    have := hT' j
    rw [abs_le] at hx this ⊢
    constructor <;> linarith
  have hzQi : ∀ i, |π / n * logSinFactorial n (Q n i - z) +
      Hyperbolic.lobachevsky (π * σ i - π * x)| ≤ ε / 10 := fun i => by
    rw [← mul_sub]
    refine hone_term _ _ (by have := hQT'' i 0; have := hzT 0; omega) ?_
    rw [Nat.cast_sub (hzQ i), sub_div]
    have := hQ' i
    rw [abs_le] at hx this ⊢
    constructor <;> linarith
  have hg : quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x) =
      ∑ j, Hyperbolic.lobachevsky (π * x - π * τ j) +
        ∑ i, Hyperbolic.lobachevsky (π * σ i - π * x) - Hyperbolic.lobachevsky (π * x) := rfl
  rw [hg, sixjTermExponent, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_three, abs_le]
  have := abs_le.1 hz0
  have := abs_le.1 (hzTj 0); have := abs_le.1 (hzTj 1)
  have := abs_le.1 (hzTj 2); have := abs_le.1 (hzTj 3)
  have := abs_le.1 (hzQi 0); have := abs_le.1 (hzQi 1); have := abs_le.1 (hzQi 2)
  constructor <;> linarith

/-- **The growth of the sum in a hyperbolic 6j-symbol**: `π/n` times the logarithm of the sum of
the absolute values tends to the greatest value of the Lobachevsky sum for `τ j ≤ x ≤ σ i`,
`x ≤ 2`. -/
theorem tendsto_log_sum_exp_sixjTermExponent {T : ℕ → Fin 4 → ℕ} {Q : ℕ → Fin 3 → ℕ}
    {τ : Fin 4 → ℝ} {σ : Fin 3 → ℝ} {M : ℝ}
    (hT : ∀ j, Tendsto (fun n => (T n j : ℝ) / n) atTop (𝓝 (τ j)))
    (hQ : ∀ i, Tendsto (fun n => (Q n i : ℝ) / n) atTop (𝓝 (σ i)))
    (hlo : ∀ j, 0 ≤ τ j) (hhi : ∀ j, τ j < 2) (hlt : ∀ i j, τ j < σ i)
    (hgap : ∀ i j, σ i - τ j < 1)
    (hM : IsGreatest
      ((fun x => quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x)) ''
      {x | x ≤ 2 ∧ (∀ j, τ j ≤ x) ∧ ∀ i, x ≤ σ i}) M) :
    Tendsto (fun n : ℕ => π / n *
      log (∑ z ∈ sixjRange n (T n) (Q n), exp (sixjTermExponent n (T n) (Q n) z)))
      atTop (𝓝 M) := by
  have hpi := Real.pi_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη0, hη⟩ :=
    eventually_abs_sixjTermExponent_sub_le hT hQ hgap (show 0 < ε / 4 by positivity)
  obtain ⟨⟨x₀, ⟨hx₂, hxT, hxQ⟩, hx₀⟩, hmax⟩ := hM
  -- the ends of the interval
  set a : ℝ := Finset.univ.sup' Finset.univ_nonempty τ with ha
  set b : ℝ := min 2 (Finset.univ.inf' Finset.univ_nonempty σ) with hb
  have hab : a < b := (Finset.sup'_lt_iff _).2 fun j _ =>
    lt_min (hhi j) ((Finset.lt_inf'_iff _).2 fun i _ => hlt i j)
  have hK : ∀ x, (x ≤ 2 ∧ (∀ j, τ j ≤ x) ∧ ∀ i, x ≤ σ i) ↔ a ≤ x ∧ x ≤ b := fun x => by
    simp only [ha, hb, Finset.sup'_le_iff, le_min_iff, Finset.le_inf'_iff, Finset.mem_univ,
      forall_const]
    tauto
  obtain ⟨η', hη'0, hη'η, hη'ab⟩ : ∃ η' > 0, η' ≤ η / 4 ∧ 4 * η' < b - a :=
    ⟨min (η / 4) ((b - a) / 8), lt_min (by positivity) (by linarith), min_le_left _ _, by
      have := min_le_right (η / 4) ((b - a) / 8); linarith⟩
  have hTη : ∀ᶠ n : ℕ in atTop, ∀ j, |(T n j : ℝ) / n - τ j| ≤ η' :=
    eventually_all.2 fun j => (Metric.tendsto_nhds.1 (hT j) η' hη'0).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  have hQη : ∀ᶠ n : ℕ in atTop, ∀ i, |(Q n i : ℝ) / n - σ i| ≤ η' :=
    eventually_all.2 fun i => (Metric.tendsto_nhds.1 (hQ i) η' hη'0).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  have hone : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ η' :=
    ((tendsto_order.1 tendsto_one_div_atTop_nhds_zero_nat).2 η' hη'0).mono fun n hn => hn.le
  have hcount : ∀ᶠ n : ℕ in atTop, π / n * log (2 * n) < ε / 4 := by
    have h2 : Tendsto (fun n : ℕ => π / n * log (2 * n)) atTop (𝓝 0) := by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat π).mul_const (log 2)).add
        (((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop).const_mul π)
      simp only [zero_mul, mul_zero, add_zero, Function.comp_def, pow_one, one_mul] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.log_mul two_ne_zero (by positivity)]
      ring
    exact (tendsto_order.1 h2).2 _ (by positivity)
  filter_upwards [hη, hTη, hQη, hone, hcount, eventually_gt_atTop 0]
    with n hterm hT' hQ' hone' hcount' hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := sixjRange n (T n) (Q n) with hS
  set w : ℕ → ℝ := sixjTermExponent n (T n) (Q n) with hw
  -- each summand is at most the maximum
  have hupper : ∀ z ∈ S, π / n * w z ≤ M + ε / 4 := fun z hz => by
    obtain ⟨hz2, hzT, hzQ⟩ := mem_sixjRange.1 hz
    have h1 : a - η' ≤ (z : ℝ) / n := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty τ
      have := (abs_le.1 (hT' j)).1
      have h : (T n j : ℝ) / n ≤ (z : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hzT j) hn'.le
      rw [ha, hj]
      linarith
    have h2 : (z : ℝ) / n ≤ b + η' := by
      rw [hb, ← min_add_add_right]
      refine le_min ?_ ?_
      · have h : (z : ℝ) / n ≤ 2 := by
          rw [div_le_iff₀ hn']
          exact_mod_cast (show z ≤ 2 * n by omega)
        linarith
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
        have := (abs_le.1 (hQ' i)).2
        have h : (z : ℝ) / n ≤ (Q n i : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hzQ i) hn'.le
        rw [hi]
        linarith
    set x := max a (min b ((z : ℝ) / n)) with hx
    have hxK := (hK x).2 ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have hdist : |(z : ℝ) / n - x| ≤ η := by
      rw [hx, abs_le]
      rcases le_total b ((z : ℝ) / n) with h | h
      · rw [min_eq_left h, max_eq_right hab.le]; constructor <;> linarith
      · rw [min_eq_right h]
        rcases le_total a ((z : ℝ) / n) with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith
    have := (abs_le.1 (hterm z hz x hdist)).2
    have := hmax ⟨x, hxK, rfl⟩
    linarith
  -- one summand is near the maximum
  obtain ⟨hxa, hxb⟩ := (hK x₀).1 ⟨hx₂, hxT, hxQ⟩
  set y := max (a + η') (min (b - 2 * η') x₀) with hy
  have hy' : a + η' ≤ y ∧ y ≤ b - 2 * η' ∧ |y - x₀| ≤ 3 * η' := by
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _), ?_⟩
    rw [hy, abs_le]
    rcases le_total (b - 2 * η') x₀ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; constructor <;> linarith
    · rw [min_eq_right h]
      rcases le_total (a + η') x₀ with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith
  obtain ⟨hy1, hy2, hy3⟩ := hy'
  set z₀ := ⌈y * n⌉₊ with hz₀
  have hy0 : 0 ≤ y := le_trans (by
    have : 0 ≤ a := (hlo 0).trans (Finset.le_sup' τ (Finset.mem_univ 0))
    linarith) hy1
  have hz₀1 : y ≤ (z₀ : ℝ) / n := by rw [le_div_iff₀ hn']; exact Nat.le_ceil _
  have hz₀2 : (z₀ : ℝ) / n < y + 1 / n := by
    rw [div_lt_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    exact Nat.ceil_lt_add_one (by positivity)
  have hz₀mem : z₀ ∈ S := by
    refine mem_sixjRange.2 ⟨?_, fun j => ?_, fun i => ?_⟩
    · have h : ((z₀ + 1 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hz₀2 hn'
        rw [div_mul_cancel₀ _ hn'.ne', add_mul, one_div_mul_cancel hn'.ne'] at h1
        have h2 : y + 2 * η' ≤ 2 := by
          have : b ≤ 2 := min_le_left _ _
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hn'.le
        rw [div_le_iff₀ hn'] at hone'
        push_cast
        linarith
      exact_mod_cast h
    · have h1 := (abs_le.1 (hT' j)).2
      have h2 : τ j ≤ a := Finset.le_sup' τ (Finset.mem_univ j)
      have h : (T n j : ℝ) / n ≤ (z₀ : ℝ) / n := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right hn').1 h
    · have h1 := (abs_le.1 (hQ' i)).1
      have h2 : b ≤ σ i := (min_le_right _ _).trans (Finset.inf'_le σ (Finset.mem_univ i))
      have h : (z₀ : ℝ) / n ≤ (Q n i : ℝ) / n := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right hn').1 h
  have hlower : M - ε / 4 ≤ π / n * w z₀ := by
    have := (abs_le.1 (hterm z₀ hz₀mem x₀ (by
      rw [abs_le] at hy3 ⊢
      constructor <;> linarith [one_div_pos.2 hn']))).1
    linarith
  -- compare the sum with its greatest summand
  have hpos : 0 < ∑ z ∈ S, exp (w z) := Finset.sum_pos (fun z _ => exp_pos _) ⟨z₀, hz₀mem⟩
  have hlog1 : w z₀ ≤ log (∑ z ∈ S, exp (w z)) := by
    rw [Real.le_log_iff_exp_le hpos]
    exact Finset.single_le_sum (f := fun z => exp (w z)) (fun z _ => (exp_pos _).le) hz₀mem
  obtain ⟨z₁, hz₁, hz₁max⟩ := S.exists_max_image w ⟨z₀, hz₀mem⟩
  have hlog2 : log (∑ z ∈ S, exp (w z)) ≤ log (2 * n) + w z₁ := by
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log (by positivity)]
    have h1 := Finset.sum_le_card_nsmul S (fun z => exp (w z)) (exp (w z₁))
      fun z hz => exp_le_exp.2 (hz₁max z hz)
    rw [nsmul_eq_mul] at h1
    have h2 : (S.card : ℝ) ≤ 2 * n := by
      have : S.card ≤ 2 * n := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
      exact_mod_cast this
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
  have hc : 0 ≤ π / (n : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hlog1 hc
  have h3 := mul_le_mul_of_nonneg_left hlog2 hc
  rw [mul_add] at h3
  have := hupper z₁ hz₁
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end VolumeConjecture
