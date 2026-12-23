import Canon.GPPV.SurgerySum
import Canon.Lemmas.Analysis.QuadraticGaussSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# The surgery sums of the one-vertex graphs of weights `1`, `-1` and `0`

With `e(x) = exp (πix/k)` and `D = e(1) - e(-1)`, the square of the quantum integer `[n]` times the
twist at `±1` is a combination of translates of `exp (±πin²/2k)`, a function of period `2k`, and
is even in `n`.  So the sum over `1, …, k - 1` is half the sum over a period, a multiple of the
quadratic Gauss sum.

## Main results

* `Plumbing.surgerySum_singleVertex_one`, `Plumbing.surgerySum_singleVertex_neg_one`: the closed
  values of `F(±1)`.
* `Plumbing.surgerySum_singleVertex_zero`: `F(0) = k / (2 sin² (π/k))`.
* `Plumbing.surgerySum_singleVertex_one_ne_zero`,
  `Plumbing.surgerySum_singleVertex_neg_one_ne_zero`: `F(±1) ≠ 0`.
-/

open Complex Finset

namespace Plumbing

private theorem sum_range_succ_shift {m : ℕ} (h : ℤ → ℂ) (hper : ∀ n, h (n + m) = h n) :
    ∑ n ∈ range m, h (n + 1) = ∑ n ∈ range m, h n := by
  have h1 := Finset.sum_range_succ (fun n : ℕ => h n) m
  have h2 := Finset.sum_range_succ' (fun n : ℕ => h n) m
  have h0 : h (m : ℤ) = h 0 := by simpa using hper 0
  rw [h2] at h1
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, h0] at h1
  exact add_right_cancel h1

private theorem sum_range_add_two {m : ℕ} (h : ℤ → ℂ) (hper : ∀ n, h (n + m) = h n) :
    ∑ n ∈ range m, h (n + 2) = ∑ n ∈ range m, h n := by
  rw [← sum_range_succ_shift h hper]
  refine Eq.trans ?_ (sum_range_succ_shift (fun n => h (n + 1)) fun n => by
    rw [show n + (m : ℤ) + 1 = n + 1 + m by ring, hper])
  exact sum_congr rfl fun n _ => by rw [add_assoc]; norm_num

private theorem two_mul_sum_Icc {k : ℕ} (g : ℤ → ℂ) (h0 : g 0 = 0) (hk : g k = 0)
    (heven : ∀ n, g (-n) = g n) (hper : ∀ n, g (n + (2 * k : ℕ)) = g n) :
    2 * ∑ n ∈ Icc 1 (k - 1), g n = ∑ n ∈ range (2 * k), g n := by
  have hhalf : ∑ n ∈ Icc 1 (k - 1), g (n : ℤ) = ∑ n ∈ range k, g (n : ℤ) := by
    refine sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · simp only [mem_Icc, mem_range] at hn ⊢
      omega
    · simp only [mem_Icc, mem_range] at hn hn'
      rw [show n = 0 by omega]
      simpa using h0
  have hupper : ∑ j ∈ range k, g ((k + j : ℕ) : ℤ) = ∑ j ∈ range k, g (j : ℤ) := by
    have h1 := Finset.sum_range_succ (fun n : ℕ => g n) k
    have h2 := Finset.sum_range_succ' (fun n : ℕ => g n) k
    rw [h2] at h1
    simp only [Nat.cast_zero, h0, hk, add_zero] at h1
    rw [← h1, ← Finset.sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [← heven, ← hper]
    congr 1
    omega
  rw [two_mul k, sum_range_add, hupper, hhalf, two_mul]

private theorem surgerySum_vertex (w : ℤ) (k : ℕ) :
    (singleVertex w).surgerySum k = ∑ n ∈ Icc 1 (k - 1),
      qNumber k n ^ 2 * exp (2 * Real.pi * I * (w * ((n : ℤ) ^ 2 - 1) : ℤ) / (4 * k)) := by
  have hdeg : ∀ v, (singleVertex w).degree v = 0 := fun v => by
    simp [Graph.degree, singleVertex, SimpleGraph.neighborSet]
  rw [Graph.surgerySum]
  refine Finset.sum_nbij' (fun n => n 0) (fun a _ => a) (fun n hn => ?_) (fun a ha => ?_)
    (fun n _ => funext fun i => by rw [Subsingleton.elim i 0]) (fun a _ => rfl) fun n _ => ?_
  · exact (Fintype.mem_piFinset.1 hn) 0
  · exact Fintype.mem_piFinset.2 fun _ => ha
  · simp [hdeg, zpow_ofNat]
    simp [singleVertex]

private noncomputable abbrev phase (k : ℕ) (x : ℤ) : ℂ :=
  exp (Real.pi * I * x / k)

private noncomputable abbrev quad (w : ℤ) (k : ℕ) (x : ℤ) : ℂ :=
  exp (w * (Real.pi * I * (x : ℂ) ^ 2 / (2 * k : ℕ)))

/-- Twice the square of `D` times the sum of one vertex is a sum over a period. -/
private theorem two_mul_sq_mul_surgerySum (w : ℤ) {k : ℕ} (hk : 2 ≤ k) :
    2 * ((phase k 1 - phase k (-1)) ^ 2 * (singleVertex w).surgerySum k) *
        exp (w * (Real.pi * I / (2 * k : ℕ))) =
      ∑ n ∈ range (2 * k), (phase k n - phase k (-n)) ^ 2 * quad w k n := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hper : ∀ x : ℤ, phase k (x + (2 * k : ℕ)) = phase k x := fun x =>
    exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; field_simp⟩
  have hper' : ∀ x : ℤ, phase k (-(x + (2 * k : ℕ))) = phase k (-x) := fun x =>
    exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; field_simp; ring⟩
  have hquad : ∀ x : ℤ, quad w k (x + (2 * k : ℕ)) = quad w k x := fun x =>
    exp_eq_exp_iff_exists_int.2 ⟨w * (x + k), by push_cast; field_simp; ring⟩
  have hhalf : phase k (k : ℤ) = phase k (-(k : ℤ)) :=
    exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; field_simp; ring⟩
  rw [← two_mul_sum_Icc (fun n => (phase k n - phase k (-n)) ^ 2 * quad w k n)
    (by simp) (by simp [hhalf])
    (fun n => by simp only [quad, neg_neg, Int.cast_neg, neg_sq]; ring)
    (fun n => by simp only [hper, hper', hquad]), mul_assoc, surgerySum_vertex, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have hD : phase k 1 - phase k (-1) ≠ 0 := by
    rw [sub_ne_zero, ne_eq, phase, phase, exp_eq_exp_iff_exists_int]
    rintro ⟨m, hm⟩
    field_simp at hm
    push_cast at hm
    have h1 : (1 : ℂ) = ((m * k : ℤ) : ℂ) := by
      push_cast
      linear_combination hm / 2
    have h2 : (1 : ℤ) = m * k := by exact_mod_cast h1
    have := Int.eq_one_of_mul_eq_one_left (by positivity) h2.symm
    omega
  have hq : qNumber k n = (phase k n - phase k (-(n : ℤ))) / (phase k 1 - phase k (-1)) := by
    simp [qNumber, phase, neg_div]
  rw [hq, div_pow, mul_assoc, mul_assoc, ← exp_add, ← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero 2 hD)]
  congr 2
  push_cast
  field_simp
  ring

private theorem phase_mul_neg (k : ℕ) (n : ℤ) : phase k n * phase k (-n) = 1 := by
  simp only [phase, ← exp_add]
  push_cast
  rw [show (Real.pi : ℂ) * I * n / k + Real.pi * I * -n / k = 0 by ring, exp_zero]

private theorem sq_mul_quad_one (k : ℕ) (hk : 2 ≤ k) (n : ℤ) :
    (phase k n - phase k (-n)) ^ 2 * quad 1 k n =
      phase k (-2) * (quad 1 k (n + 2) + quad 1 k (n - 2)) - 2 * quad 1 k n := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h1 : phase k n * phase k n * quad 1 k n = phase k (-2) * quad 1 k (n + 2) := by
    simp only [phase, quad, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : phase k (-n) * phase k (-n) * quad 1 k n = phase k (-2) * quad 1 k (n - 2) := by
    simp only [phase, quad, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  linear_combination h1 + h2 - 2 * quad 1 k n * phase_mul_neg k n

private theorem sq_mul_quad_neg_one (k : ℕ) (hk : 2 ≤ k) (n : ℤ) :
    (phase k n - phase k (-n)) ^ 2 * quad (-1) k n =
      phase k 2 * (quad (-1) k (n + 2) + quad (-1) k (n - 2)) - 2 * quad (-1) k n := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h1 : phase k n * phase k n * quad (-1) k n = phase k 2 * quad (-1) k (n - 2) := by
    simp only [phase, quad, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : phase k (-n) * phase k (-n) * quad (-1) k n = phase k 2 * quad (-1) k (n + 2) := by
    simp only [phase, quad, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  linear_combination h1 + h2 - 2 * quad (-1) k n * phase_mul_neg k n

private theorem sum_period (w : ℤ) (k : ℕ) (hk : 2 ≤ k) (c : ℂ)
    (h : ∀ n : ℤ, (phase k n - phase k (-n)) ^ 2 * quad w k n =
      c * (quad w k (n + 2) + quad w k (n - 2)) - 2 * quad w k n) :
    ∑ n ∈ range (2 * k), (phase k n - phase k (-n)) ^ 2 * quad w k n =
      2 * (c - 1) * ∑ n ∈ range (2 * k), quad w k n := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hper : ∀ x : ℤ, quad w k (x + (2 * k : ℕ)) = quad w k x := fun x =>
    exp_eq_exp_iff_exists_int.2 ⟨w * (x + k), by push_cast; field_simp; ring⟩
  have h1 := sum_range_add_two (quad w k) hper
  have h2 := sum_range_add_two (fun n => quad w k (n - 2)) fun n => by
    rw [show n + ((2 * k : ℕ) : ℤ) - 2 = n - 2 + (2 * k : ℕ) by ring, hper]
  simp only [add_sub_cancel_right] at h2
  simp only [h, sum_sub_distrib, ← mul_sum, sum_add_distrib, h1, ← h2]
  ring

private theorem phase_sub_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    exp (Real.pi * I / k) - exp (-(Real.pi * I / k)) ≠ 0 := by
  have h : exp ((Real.pi : ℂ) * I / k) - exp (-((Real.pi : ℂ) * I / k)) =
      2 * I * ((Real.sin (Real.pi / k) : ℝ) : ℂ) := by
    rw [ofReal_sin, show (Real.pi : ℂ) * I / k = ((Real.pi / k : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h]
  refine mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 ?_)
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < k))

/-- The sum of the one-vertex graph of weight `1` is
`-√(2k) exp (πi/4) exp (-3πi/2k) / (exp (πi/k) - exp (-πi/k))`, for `k ≥ 2`. -/
theorem surgerySum_singleVertex_one {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex 1).surgerySum k =
      -((Real.sqrt (2 * k) : ℂ) * exp (Real.pi * I / 4) * exp (-(3 * Real.pi * I / (2 * k)))) /
        (exp (Real.pi * I / k) - exp (-(Real.pi * I / k))) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hD := phase_sub_ne_zero hk
  have h := two_mul_sq_mul_surgerySum 1 hk
  rw [sum_period 1 k hk _ (sq_mul_quad_one k hk)] at h
  simp only [quad, phase, Int.cast_one, one_mul, mul_one, Int.cast_natCast, Int.cast_neg,
    Int.cast_ofNat, sum_range_exp_pi_I_sq_div k (by omega)] at h
  rw [show (Real.pi : ℂ) * I * -1 / k = -(Real.pi * I / k) by ring,
    show (Real.pi : ℂ) * I * -2 / k = -(Real.pi * I / k) + -(Real.pi * I / k) by ring,
    exp_add] at h
  have hkey : exp (-(3 * Real.pi * I / (2 * k)) : ℂ) * exp (Real.pi * I / (2 * k : ℕ)) =
      exp (-(Real.pi * I / k)) := by
    rw [← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [eq_div_iff hD]
  refine mul_right_cancel₀ (mul_ne_zero hD
    (exp_ne_zero (Real.pi * I / (2 * k : ℕ)))) ?_
  have h1 : exp (Real.pi * I / k) * exp (-(Real.pi * I / k)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination h / 2 + (Real.sqrt (2 * k) : ℂ) * exp (Real.pi * I / 4) *
    (exp (Real.pi * I / k) - exp (-(Real.pi * I / k))) * hkey +
    (Real.sqrt (2 * k) : ℂ) * exp (Real.pi * I / 4) * h1

/-- The sum of the one-vertex graph of weight `-1` is
`√(2k) exp (-πi/4) exp (3πi/2k) / (exp (πi/k) - exp (-πi/k))`, for `k ≥ 2`. -/
theorem surgerySum_singleVertex_neg_one {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex (-1)).surgerySum k =
      (Real.sqrt (2 * k) : ℂ) * exp (-(Real.pi * I / 4)) * exp (3 * Real.pi * I / (2 * k)) /
        (exp (Real.pi * I / k) - exp (-(Real.pi * I / k))) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hD := phase_sub_ne_zero hk
  have h := two_mul_sq_mul_surgerySum (-1) hk
  rw [sum_period (-1) k hk _ (sq_mul_quad_neg_one k hk)] at h
  have hG : ∑ n ∈ range (2 * k), quad (-1) k n =
      (Real.sqrt (2 * k) : ℂ) * exp (-(Real.pi * I / 4)) := by
    have hc := congrArg (starRingEnd ℂ) (sum_range_exp_pi_I_sq_div k (by omega))
    rw [map_sum, map_mul, conj_ofReal] at hc
    simp only [← exp_conj, map_div₀, map_mul, map_pow, map_natCast, conj_ofReal, conj_I,
      map_ofNat] at hc
    rw [show (Real.pi : ℂ) * -I / 4 = -(Real.pi * I / 4) by ring] at hc
    rw [← hc]
    exact sum_congr rfl fun n _ => congrArg exp (by push_cast; ring)
  rw [hG] at h
  simp only [phase, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul, Int.cast_ofNat] at h
  rw [show (Real.pi : ℂ) * I * -1 / k = -(Real.pi * I / k) by ring,
    show (Real.pi : ℂ) * I * 2 / k = Real.pi * I / k + Real.pi * I / k by ring, exp_add] at h
  have hkey : exp (3 * Real.pi * I / (2 * k) : ℂ) * exp (-(Real.pi * I / (2 * k : ℕ))) =
      exp (Real.pi * I / k) := by
    rw [← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [eq_div_iff hD]
  refine mul_right_cancel₀ (mul_ne_zero hD
    (exp_ne_zero (-(Real.pi * I / (2 * k : ℕ))))) ?_
  have h1 : exp (Real.pi * I / k) * exp (-(Real.pi * I / k)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination h / 2 - (Real.sqrt (2 * k) : ℂ) * exp (-(Real.pi * I / 4)) *
    (exp (Real.pi * I / k) - exp (-(Real.pi * I / k))) * hkey +
    (Real.sqrt (2 * k) : ℂ) * exp (-(Real.pi * I / 4)) * h1

/-- The sum of the one-vertex graph of weight `0` is `k / (2 sin² (π/k))`, for `k ≥ 2`. -/
theorem surgerySum_singleVertex_zero {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex 0).surgerySum k = k / (2 * sin (Real.pi / k : ℂ) ^ 2) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hD := phase_sub_ne_zero hk
  have h := two_mul_sq_mul_surgerySum 0 hk
  have hne : ∀ s : ℤ, (s = 2 ∨ s = -2) → phase k s ≠ 1 := by
    intro s hs he
    rw [phase, exp_eq_one_iff] at he
    obtain ⟨m, hm⟩ := he
    field_simp at hm
    have h1 : (s : ℂ) = ((2 * (m * k) : ℤ) : ℂ) := by
      push_cast
      linear_combination hm
    have h2 : s = 2 * (m * k) := by exact_mod_cast h1
    obtain ⟨m', h3⟩ : ∃ m', 1 = m' * (k : ℤ) := by
      rcases hs with rfl | rfl
      · exact ⟨m, by linarith⟩
      · exact ⟨-m, by linarith⟩
    have := Int.eq_one_of_mul_eq_one_left (by positivity) h3.symm
    omega
  have hgeom : ∀ s : ℤ, phase k s ≠ 1 → ∑ n ∈ range (2 * k), phase k (s * n) = 0 := by
    intro s hs
    have h1 : ∀ n : ℕ, phase k (s * n) = phase k s ^ n := fun n => by
      rw [phase, phase, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl fun n _ => h1 n, geom_sum_eq hs, sub_eq_zero.2, zero_div]
    rw [phase, ← exp_nat_mul, exp_eq_one_iff]
    exact ⟨s, by push_cast; field_simp⟩
  have hsum : ∑ n ∈ range (2 * k), (phase k n - phase k (-n)) ^ 2 * quad 0 k n = -(4 * k) := by
    have h1 : ∀ n : ℕ, (phase k n - phase k (-(n : ℤ))) ^ 2 * quad 0 k n =
        phase k (2 * n) + phase k (-2 * n) - 2 := fun n => by
      have e1 : phase k n * phase k n = phase k (2 * n) := by
        simp only [phase, ← exp_add]
        congr 1
        push_cast
        ring
      have e2 : phase k (-(n : ℤ)) * phase k (-(n : ℤ)) = phase k (-2 * n) := by
        simp only [phase, ← exp_add]
        congr 1
        push_cast
        ring
      simp only [quad, Int.cast_zero, zero_mul, exp_zero, mul_one]
      linear_combination e1 + e2 - 2 * phase_mul_neg k n
    rw [sum_congr rfl fun n _ => h1 n, sum_sub_distrib, sum_add_distrib,
      hgeom 2 (hne 2 (Or.inl rfl)), hgeom (-2) (hne (-2) (Or.inr rfl))]
    simp
    ring
  rw [hsum] at h
  simp only [phase, Int.cast_zero, zero_mul, exp_zero, mul_one, Int.cast_one, Int.cast_neg] at h
  have hsin : exp (Real.pi * I / k) - exp (Real.pi * I * -1 / k) = 2 * I * sin (Real.pi / k) := by
    rw [show (Real.pi : ℂ) * I / k = (Real.pi / k : ℂ) * I by ring,
      show (Real.pi : ℂ) * I * -1 / k = -(Real.pi / k : ℂ) * I by ring, exp_mul_I, exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin] at h
  have hsin0 : sin (Real.pi / k : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at h
    simp [hk0] at h
  rw [eq_div_iff (by simp [hsin0])]
  linear_combination -(1 / 4 : ℂ) * h + 2 * (singleVertex 0).surgerySum k *
    sin (Real.pi / k : ℂ) ^ 2 * I_sq

/-- The normalising sum at the weight `1` is not zero. -/
theorem surgerySum_singleVertex_one_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex 1).surgerySum k ≠ 0 := by
  rw [surgerySum_singleVertex_one hk]
  simp [phase_sub_ne_zero hk, show k ≠ 0 by omega]

/-- The normalising sum at the weight `-1` is not zero. -/
theorem surgerySum_singleVertex_neg_one_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (singleVertex (-1)).surgerySum k ≠ 0 := by
  rw [surgerySum_singleVertex_neg_one hk]
  simp [phase_sub_ne_zero hk, show k ≠ 0 by omega]

end Plumbing
