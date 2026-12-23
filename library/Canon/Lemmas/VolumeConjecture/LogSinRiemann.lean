import Canon.Lemmas.Hyperbolic.FigureEightClosedForm
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Riemann sums of the integrand of the Lobachevsky function

The function `t ↦ log |2 sin t|` is unbounded near the multiples of `π`, so that its Riemann sums
need not converge to its integral.  They do when the sample points keep a distance from the zero
of the sine that is not exponentially small in the number of points.  This file proves such a
statement for sample points `u + h, u + 2h, …` in an interval `(u, v]` with `-π/2 < u < π/2` and
`π/2 < v < π`, which contains at most the zero `0` of the sine.

The proof cuts the sample points into three blocks on which the function is monotone, compares
the sum over each block with an integral, and bounds what is left over by the modulus of
continuity of the Lobachevsky function and the values of the function at the sample points.

## Main results

* `VolumeConjecture.abs_sum_Icc_sub_integral_le_of_antitoneOn`,
  `VolumeConjecture.abs_sum_Icc_sub_integral_le_of_monotoneOn`: a sum of values of a monotone
  function at consecutive integers differs from its integral by at most the larger of the
  absolute values at the two ends.
* `VolumeConjecture.abs_mul_sum_log_abs_two_mul_sin_sub_le`: the estimate for a fixed step.
* `VolumeConjecture.tendsto_sum_log_abs_two_mul_sin`: the limit of the Riemann sums.
-/

open Real Filter Topology MeasureTheory intervalIntegral

namespace VolumeConjecture

/-! ### Monotonicity of `log |2 sin t|` -/

/-- The function `t ↦ log |2 sin t|` is nonincreasing on `[-π/2, 0)`. -/
theorem antitoneOn_log_abs_two_mul_sin_neg :
    AntitoneOn (fun t : ℝ => log |2 * sin t|) (Set.Ico (-(π / 2)) 0) := by
  intro x hx y hy hxy
  have hy0 : sin y < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hy.2 (by linarith [hy.1, Real.pi_pos])
  have hxy' : sin x ≤ sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two hx.1 (by linarith [hy.2, Real.pi_pos]) hxy
  have h1 : |2 * sin y| = -(2 * sin y) := abs_of_neg (by linarith)
  have h2 : |2 * sin x| = -(2 * sin x) := abs_of_neg (by linarith)
  simp only
  rw [h1, h2]
  exact Real.log_le_log (by linarith) (by linarith)

/-- The function `t ↦ log |2 sin t|` is nondecreasing on `(0, π/2]`. -/
theorem monotoneOn_log_abs_two_mul_sin :
    MonotoneOn (fun t : ℝ => log |2 * sin t|) (Set.Ioc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hx0 : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hxy' : sin x ≤ sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hy.2 hxy
  have h1 : |2 * sin y| = 2 * sin y := abs_of_pos (by linarith)
  have h2 : |2 * sin x| = 2 * sin x := abs_of_pos (by linarith)
  simp only
  rw [h1, h2]
  exact Real.log_le_log (by linarith) (by linarith)

/-- The function `t ↦ log |2 sin t|` is nonincreasing on `[π/2, π)`. -/
theorem antitoneOn_log_abs_two_mul_sin :
    AntitoneOn (fun t : ℝ => log |2 * sin t|) (Set.Ico (π / 2) π) := by
  intro x hx y hy hxy
  have hy0 : 0 < sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1, Real.pi_pos]) hy.2
  have hxy' : sin y ≤ sin x := by
    rw [← Real.sin_pi_sub y, ← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy.2, Real.pi_pos])
      (by linarith [hx.1]) (by linarith)
  have h1 : |2 * sin y| = 2 * sin y := abs_of_pos (by linarith)
  have h2 : |2 * sin x| = 2 * sin x := abs_of_pos (by linarith)
  simp only
  rw [h1, h2]
  exact Real.log_le_log (by linarith) (by linarith)

/-! ### Sums and integrals of monotone functions -/

/-- For a nonincreasing function on `[s, t]`, the sum of its values at the integers `s, …, t`
differs from its integral over `[s, t]` by at most the larger of `|f s|` and `|f t|`. -/
theorem abs_sum_Icc_sub_integral_le_of_antitoneOn {f : ℝ → ℝ} {s t : ℕ} (hst : s ≤ t)
    (hf : AntitoneOn f (Set.Icc (s : ℝ) t)) :
    |∑ i ∈ Finset.Icc s t, f i - ∫ x in (s : ℝ)..t, f x| ≤ max |f s| |f t| := by
  have h1 := AntitoneOn.integral_le_sum_Ico hst hf
  have h2 := AntitoneOn.sum_le_integral_Ico hst hf
  have e1 : ∑ i ∈ Finset.Icc s t, f i = ∑ i ∈ Finset.Ico s t, f i + f t := by
    rw [← Finset.Ico_insert_right hst, Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  have e2 : ∑ i ∈ Finset.Icc s t, f i = f s + ∑ i ∈ Finset.Ico s t, f (i + 1 : ℕ) := by
    have e3 : Finset.Icc s t = insert s (Finset.Ico (s + 1) (t + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [e3, Finset.sum_insert (by simp), Finset.sum_Ico_add' (fun i : ℕ => f i) s t 1]
  rw [abs_le]
  constructor
  · have : -max |f s| |f t| ≤ f t := by
      have := neg_abs_le (f t)
      have := le_max_right |f s| |f t|
      linarith
    linarith
  · have : f s ≤ max |f s| |f t| := (le_abs_self _).trans (le_max_left _ _)
    linarith

/-- For a nondecreasing function on `[s, t]`, the sum of its values at the integers `s, …, t`
differs from its integral over `[s, t]` by at most the larger of `|f s|` and `|f t|`. -/
theorem abs_sum_Icc_sub_integral_le_of_monotoneOn {f : ℝ → ℝ} {s t : ℕ} (hst : s ≤ t)
    (hf : MonotoneOn f (Set.Icc (s : ℝ) t)) :
    |∑ i ∈ Finset.Icc s t, f i - ∫ x in (s : ℝ)..t, f x| ≤ max |f s| |f t| := by
  have h := abs_sum_Icc_sub_integral_le_of_antitoneOn (f := fun x => -f x) hst hf.neg
  simp only [Finset.sum_neg_distrib, intervalIntegral.integral_neg, abs_neg] at h
  rwa [← neg_sub', abs_neg] at h

/-! ### One block of sample points -/

/-- The sample points `u + (i + 1) h`, `s ≤ i < t`, of a block on which `log |2 sin|` is monotone:
`h` times the sum of the values differs from the integral over `[u + s h, u + t h]`, written with
the Lobachevsky function, by at most `h B + ω`, where `B` bounds the values at the sample points
and `ω` the change of the Lobachevsky function over the first step. -/
theorem abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le {h u B ω : ℝ} (hh : 0 < h) {s t : ℕ}
    (hst : s ≤ t)
    (hmono : s < t →
      AntitoneOn (fun x : ℝ => log |2 * sin x|) (Set.Icc (u + (s + 1) * h) (u + t * h)) ∨
      MonotoneOn (fun x : ℝ => log |2 * sin x|) (Set.Icc (u + (s + 1) * h) (u + t * h)))
    (hB : ∀ i ∈ Finset.Ico s t, abs (log |2 * sin (u + (i + 1) * h)|) ≤ B)
    (hω : s < t →
      |Hyperbolic.lobachevsky (u + s * h) - Hyperbolic.lobachevsky (u + (s + 1) * h)| ≤ ω)
    (hB0 : 0 ≤ B) (hω0 : 0 ≤ ω) :
    abs (h * ∑ i ∈ Finset.Ico s t, log |2 * sin (u + (i + 1) * h)| -
        (Hyperbolic.lobachevsky (u + s * h) - Hyperbolic.lobachevsky (u + t * h))) ≤
      h * B + ω := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_self, abs_zero]
    positivity
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hst' : s ≤ t' := by omega
  have hcast : ((t' + 1 : ℕ) : ℝ) = (t' : ℝ) + 1 := by push_cast; ring
  replace hω := hω hlt
  rw [hcast] at hmono ⊢
  have hmap : ∀ x ∈ Set.Icc (s : ℝ) t',
      h * x + (u + h) ∈ Set.Icc (u + (s + 1) * h) (u + ((t' : ℝ) + 1) * h) := by
    intro x hx
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  have hFi : ∀ i : ℕ, (fun x : ℝ => log |2 * sin (h * x + (u + h))|) i =
      log |2 * sin (u + (i + 1) * h)| := by
    intro i
    have e : h * (i : ℝ) + (u + h) = u + (i + 1) * h := by ring
    simp only [e]
  -- the sum is a sum of values of a function at integers
  have hsum : ∑ i ∈ Finset.Ico s (t' + 1), log |2 * sin (u + (i + 1) * h)| =
      ∑ i ∈ Finset.Icc s t', (fun x : ℝ => log |2 * sin (h * x + (u + h))|) i := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact Finset.sum_congr rfl fun i _ => (hFi i).symm
  -- the integral of that function
  have hint : ∫ x in (s : ℝ)..t', (fun x : ℝ => log |2 * sin (h * x + (u + h))|) x =
      h⁻¹ * (Hyperbolic.lobachevsky (u + (s + 1) * h) -
        Hyperbolic.lobachevsky (u + ((t' : ℝ) + 1) * h)) := by
    have e1 := intervalIntegral.integral_comp_mul_add (a := (s : ℝ)) (b := (t' : ℝ))
      (fun x => log |2 * sin x|) hh.ne' (u + h)
    rw [Hyperbolic.integral_log_abs_two_mul_sin_eq_sub, smul_eq_mul] at e1
    rw [e1]
    have e2 : h * (s : ℝ) + (u + h) = u + (s + 1) * h := by ring
    have e3 : h * (t' : ℝ) + (u + h) = u + ((t' : ℝ) + 1) * h := by ring
    rw [e2, e3]
  -- the comparison of the sum and the integral
  have hcmp : abs (∑ i ∈ Finset.Icc s t', (fun x : ℝ => log |2 * sin (h * x + (u + h))|) i -
      ∫ x in (s : ℝ)..t', (fun x : ℝ => log |2 * sin (h * x + (u + h))|) x) ≤ B := by
    have hends : max |(fun x : ℝ => log |2 * sin (h * x + (u + h))|) s|
        |(fun x : ℝ => log |2 * sin (h * x + (u + h))|) t'| ≤ B := by
      rw [hFi, hFi]
      exact max_le (hB s (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
        (hB t' (Finset.mem_Ico.2 ⟨hst', by omega⟩))
    rcases hmono hlt with hanti | hmon
    · refine (abs_sum_Icc_sub_integral_le_of_antitoneOn
        (f := fun x : ℝ => log |2 * sin (h * x + (u + h))|) hst' ?_).trans hends
      intro x hx y hy hxy
      exact hanti (hmap x hx) (hmap y hy) (by nlinarith)
    · refine (abs_sum_Icc_sub_integral_le_of_monotoneOn
        (f := fun x : ℝ => log |2 * sin (h * x + (u + h))|) hst' ?_).trans hends
      intro x hx y hy hxy
      exact hmon (hmap x hx) (hmap y hy) (by nlinarith)
  rw [hsum]
  rw [hint] at hcmp
  generalize ∑ i ∈ Finset.Icc s t', (fun x : ℝ => log |2 * sin (h * x + (u + h))|) i = S at hcmp ⊢
  generalize Hyperbolic.lobachevsky (u + s * h) = L0 at hω ⊢
  generalize Hyperbolic.lobachevsky (u + (s + 1) * h) = L1 at hω hcmp ⊢
  generalize Hyperbolic.lobachevsky (u + ((t' : ℝ) + 1) * h) = L2 at hcmp ⊢
  have e : h * S - (L0 - L2) = h * (S - h⁻¹ * (L1 - L2)) - (L0 - L1) := by
    field_simp
    ring
  rw [e]
  calc abs (h * (S - h⁻¹ * (L1 - L2)) - (L0 - L1))
      ≤ abs (h * (S - h⁻¹ * (L1 - L2))) + abs (L0 - L1) := abs_sub _ _
    _ ≤ h * B + ω := by
        rw [abs_mul, abs_of_pos hh]
        exact add_le_add (mul_le_mul_of_nonneg_left hcmp hh.le) hω

/-! ### The estimate for a fixed step -/

/-- The Riemann sum of `log |2 sin|` with step `h` at the sample points `u + h, u + 2h, …` of
`(u, v]`, where `-π/2 < u < π/2 < v < π` and no sample point is `0`: it differs from the integral
`Λ(u) - Λ(v)` by at most `3 h B + 4 ω`, where `B` bounds the absolute values of the function at
the sample points and `ω` the change of the Lobachevsky function `Λ` over steps of length at most
`h` inside `[u, v]`. -/
theorem abs_mul_sum_log_abs_two_mul_sin_sub_le {h u v B ω : ℝ} (hh : 0 < h)
    (hu : -(π / 2) < u) (hu' : u < π / 2) (hv : π / 2 < v) (hv' : v < π)
    (hne : ∀ i : ℕ, u + (i + 1) * h ≠ 0)
    (hB : ∀ i ∈ Finset.range ⌊(v - u) / h⌋₊, abs (log |2 * sin (u + (i + 1) * h)|) ≤ B)
    (hB0 : 0 ≤ B)
    (hω : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, |x - y| ≤ h →
      |Hyperbolic.lobachevsky x - Hyperbolic.lobachevsky y| ≤ ω) :
    abs (h * ∑ i ∈ Finset.range ⌊(v - u) / h⌋₊, log |2 * sin (u + (i + 1) * h)| -
        (Hyperbolic.lobachevsky u - Hyperbolic.lobachevsky v)) ≤ 3 * (h * B) + 4 * ω := by
  have hpi := Real.pi_pos
  have huv : u ≤ v := by linarith
  have hω0 : 0 ≤ ω := by
    have := hω u ⟨le_rfl, huv⟩ u ⟨le_rfl, huv⟩ (by simpa using hh.le)
    simpa using this
  set n := ⌊(v - u) / h⌋₊ with hn
  set a := ⌊(0 - u) / h⌋₊ with ha
  set b := ⌊(π / 2 - u) / h⌋₊ with hb
  have hab : a ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  have hbn : b ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  -- the positions of the cuts
  have ha1 : 0 < a → u + a * h ≤ 0 := by
    intro h0
    have h1 : (1 : ℝ) ≤ (0 - u) / h := (Nat.floor_pos).1 h0
    have h2 : (a : ℝ) ≤ (0 - u) / h := Nat.floor_le (by linarith)
    rw [le_div_iff₀ hh] at h2
    linarith
  have ha2 : 0 < u + (a + 1) * h := by
    have h1 : (0 - u) / h < a + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h1
    linarith
  have hb1 : u + b * h ≤ π / 2 := by
    have h2 : (b : ℝ) ≤ (π / 2 - u) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at h2
    linarith
  have hb2 : π / 2 < u + (b + 1) * h := by
    have h1 : (π / 2 - u) / h < b + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h1
    linarith
  have hn1 : u + n * h ≤ v := by
    have h2 : (n : ℝ) ≤ (v - u) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at h2
    linarith
  have hn2 : v < u + (n + 1) * h := by
    have h1 : (v - u) / h < n + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h1
    linarith
  have hmem : ∀ k : ℕ, k ≤ n → u + k * h ∈ Set.Icc u v := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    constructor
    · have : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    · nlinarith
  have hstep : ∀ k : ℕ, k < n → |Hyperbolic.lobachevsky (u + k * h) -
      Hyperbolic.lobachevsky (u + (k + 1) * h)| ≤ ω := by
    intro k hk
    have h1 := hmem k hk.le
    have h2 := hmem (k + 1) hk
    push_cast at h2
    refine hω _ h1 _ h2 ?_
    rw [show u + k * h - (u + (k + 1) * h) = -h by ring, abs_neg, abs_of_pos hh]
  -- the three blocks
  have hB' : ∀ s t : ℕ, t ≤ n →
      ∀ i ∈ Finset.Ico s t, abs (log |2 * sin (u + (i + 1) * h)|) ≤ B := by
    intro s t ht i hi
    exact hB i (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 ht))
  have h1 := abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le (u := u) (B := B) (ω := ω) hh
    (Nat.zero_le a)
    (fun h0 => Or.inl (antitoneOn_log_abs_two_mul_sin_neg.mono (by
      intro x hx
      have h3 := ha1 h0
      have h4 : u + a * h ≠ 0 := by
        obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have := hne a'
        rw [ha']
        push_cast
        exact this
      have h5 : u + a * h < 0 := lt_of_le_of_ne h3 h4
      simp only [Nat.cast_zero, zero_add, one_mul] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    (hB' 0 a (hab.trans hbn))
    (fun h0 => hstep 0 (lt_of_lt_of_le h0 (hab.trans hbn))) hB0 hω0
  have h2 := abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le (u := u) (B := B) (ω := ω) hh hab
    (fun _ => Or.inr (monotoneOn_log_abs_two_mul_sin.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    (hB' a b hbn) (fun h0 => hstep a (lt_of_lt_of_le h0 hbn)) hB0 hω0
  have h3 := abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le (u := u) (B := B) (ω := ω) hh hbn
    (fun _ => Or.inl (antitoneOn_log_abs_two_mul_sin.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
    (hB' b n le_rfl) (fun h0 => hstep b h0) hB0 hω0
  -- the end of the interval
  have h4 : |Hyperbolic.lobachevsky (u + n * h) - Hyperbolic.lobachevsky v| ≤ ω := by
    refine hω _ (hmem n le_rfl) _ ⟨huv, le_rfl⟩ ?_
    rw [abs_le]
    constructor <;> linarith
  -- the sum of the blocks
  have hsplit : ∑ i ∈ Finset.range n, log |2 * sin (u + (i + 1) * h)| =
      ∑ i ∈ Finset.Ico 0 a, log |2 * sin (u + (i + 1) * h)| +
        ∑ i ∈ Finset.Ico a b, log |2 * sin (u + (i + 1) * h)| +
          ∑ i ∈ Finset.Ico b n, log |2 * sin (u + (i + 1) * h)| := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab,
      Finset.sum_Ico_consecutive _ (Nat.zero_le b) hbn]
  rw [hsplit]
  simp only [Nat.cast_zero, zero_mul, add_zero] at h1
  generalize ∑ i ∈ Finset.Ico 0 a, log |2 * sin (u + (i + 1) * h)| = S1 at h1 ⊢
  generalize ∑ i ∈ Finset.Ico a b, log |2 * sin (u + (i + 1) * h)| = S2 at h2 ⊢
  generalize ∑ i ∈ Finset.Ico b n, log |2 * sin (u + (i + 1) * h)| = S3 at h3 ⊢
  generalize Hyperbolic.lobachevsky (u + a * h) = La at h1 h2
  generalize Hyperbolic.lobachevsky (u + b * h) = Lb at h2 h3
  generalize Hyperbolic.lobachevsky (u + n * h) = Ln at h3 h4
  generalize Hyperbolic.lobachevsky u = Lu at h1 ⊢
  generalize Hyperbolic.lobachevsky v = Lv at h4 ⊢
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ### The values at the sample points -/

/-- A bound for `log |2 sin p|` at a point `p` of `(-π/2, v]`, `π/2 < v < π`, whose distance to
`0` is at least `d`, where `0 < d ≤ π/2`: its absolute value is at most
`log 2 + |log (4 d sin v / π)|`. -/
theorem abs_log_abs_two_mul_sin_le {p v d : ℝ} (hp : -(π / 2) < p) (hpv : p ≤ v)
    (hv : π / 2 < v) (hv' : v < π) (hd0 : 0 < d) (hd1 : d ≤ π / 2) (hd : d ≤ |p|) :
    abs (log |2 * sin p|) ≤ log 2 + |log (4 / π * d * sin v)| := by
  have hpi := Real.pi_pos
  have hsv : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi (by linarith) hv'
  have hsv1 : sin v ≤ 1 := Real.sin_le_one v
  have hm0 : 0 < 4 / π * d * sin v := by positivity
  -- the lower bound for `|2 sin p|`
  have hlow : 4 / π * d * sin v ≤ |2 * sin p| := by
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rcases le_or_gt p (π / 2) with hp2 | hp2
    · -- `|p| ≤ π/2`: Jordan's inequality
      have h1 : 2 / π * |p| ≤ |sin p| := by
        rcases le_or_gt 0 p with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
          exact Real.mul_le_sin h0 hp2
        · rw [abs_of_neg h0, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith)),
            ← Real.sin_neg]
          exact Real.mul_le_sin (by linarith) (by linarith)
      have h2 : 2 / π * d ≤ 2 / π * |p| := mul_le_mul_of_nonneg_left hd (by positivity)
      have h3 : 4 / π * d * sin v ≤ 4 / π * d := by
        have : 0 ≤ 4 / π * d := by positivity
        nlinarith
      have h4 : 4 / π * d = 2 * (2 / π * d) := by ring
      linarith
    · -- `π/2 < p ≤ v`: the sine decreases
      have h1 : sin v ≤ sin p := by
        rw [← Real.sin_pi_sub v, ← Real.sin_pi_sub p]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      rw [abs_of_pos (lt_of_lt_of_le hsv h1)]
      have h2 : 4 / π * d ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
        linarith
      nlinarith
  have hup : |2 * sin p| ≤ 2 := by
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := Real.abs_sin_le_one p
    linarith
  have hx0 : 0 < |2 * sin p| := lt_of_lt_of_le hm0 hlow
  have h1 : log |2 * sin p| ≤ log 2 := Real.log_le_log hx0 hup
  have h2 : log (4 / π * d * sin v) ≤ log |2 * sin p| := Real.log_le_log hm0 hlow
  have h3 : 0 ≤ log 2 := Real.log_nonneg one_le_two
  rw [abs_le]
  constructor
  · have := neg_abs_le (log (4 / π * d * sin v))
    linarith
  · have := abs_nonneg (log (4 / π * d * sin v))
    linarith

/-! ### The limit -/

/-- The bound for the values at the sample points, times the step, tends to `0` when the step is
`c / N` and the distance to `0` is at least `c / N * δ N` with `log (δ N) / N → 0`. -/
theorem tendsto_step_mul_bound {c v : ℝ} (hc : 0 < c) (hv : π / 2 < v) (hv' : v < π)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ N in atTop, 0 < δ N)
    (hδ : Tendsto (fun N : ℕ => Real.log (δ N) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => c / N * (log 2 + |log (4 / π * (c / N * δ N) * sin v)|)) atTop
      (𝓝 0) := by
  have hpi := Real.pi_pos
  have hsv : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi (by linarith) hv'
  have hK : 0 < 4 / π * c * sin v := by positivity
  have h1 : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have h2 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun N => ?_
    simp
  have h3 : Tendsto (fun N : ℕ => |Real.log (δ N) / (N : ℝ)|) atTop (𝓝 0) := by
    simpa using hδ.abs
  have hup : Tendsto (fun N : ℕ => c / (N : ℝ) * (log 2 + |log (4 / π * c * sin v)|) +
      c * (Real.log N / (N : ℝ)) + c * |Real.log (δ N) / (N : ℝ)|) atTop (𝓝 0) := by
    have := ((h1.mul_const (log 2 + |log (4 / π * c * sin v)|)).add (h2.const_mul c)).add
      (h3.const_mul c)
    simpa using this
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards with N
    have : 0 ≤ log 2 := Real.log_nonneg one_le_two
    positivity
  · filter_upwards [eventually_gt_atTop 0, hδ0] with N hN hδN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have e : 4 / π * (c / N * δ N) * sin v = 4 / π * c * sin v * δ N / N := by ring
    have hlog : log (4 / π * (c / N * δ N) * sin v) =
        log (4 / π * c * sin v) + log (δ N) - log N := by
      rw [e, Real.log_div (by positivity) hN'.ne', Real.log_mul hK.ne' hδN.ne']
    have habs : |log (4 / π * (c / N * δ N) * sin v)| ≤
        |log (4 / π * c * sin v)| + |log (δ N)| + log N := by
      rw [hlog]
      have hlN : 0 ≤ log (N : ℝ) := Real.log_nonneg hN1
      calc |log (4 / π * c * sin v) + log (δ N) - log N|
          ≤ |log (4 / π * c * sin v) + log (δ N)| + |log (N : ℝ)| := abs_sub _ _
        _ ≤ |log (4 / π * c * sin v)| + |log (δ N)| + log N := by
            rw [abs_of_nonneg hlN]
            linarith [abs_add_le (log (4 / π * c * sin v)) (log (δ N))]
    have hcN : 0 < c / (N : ℝ) := by positivity
    have e2 : c * |Real.log (δ N) / (N : ℝ)| = c / N * |log (δ N)| := by
      rw [abs_div, abs_of_pos hN']
      ring
    have e3 : c * (Real.log N / (N : ℝ)) = c / N * log N := by ring
    rw [e2, e3]
    have := mul_le_mul_of_nonneg_left habs hcN.le
    nlinarith

/-- Riemann sums of the integrand of the Lobachevsky function.  Let `-π/2 < u < π/2 < v < π` and
`c > 0`.  If, for all large `N`, the sample points `u + (i + 1) c / N` keep a distance at least
`(c / N) δ N` from `0`, where `0 < δ N ≤ 1` and `log (δ N) / N → 0`, then `c / N` times the sum
of `log |2 sin|` over the sample points in `(u, v]` tends to `Λ(u) - Λ(v)`, the integral of
`log |2 sin|` over `[u, v]`. -/
theorem tendsto_sum_log_abs_two_mul_sin {c u v : ℝ} (hc : 0 < c)
    (hu : -(π / 2) < u) (hu' : u < π / 2) (hv : π / 2 < v) (hv' : v < π)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ N in atTop, 0 < δ N) (hδ1 : ∀ᶠ N in atTop, δ N ≤ 1)
    (hδ : Tendsto (fun N : ℕ => Real.log (δ N) / N) atTop (𝓝 0))
    (hdist : ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, c / N * δ N ≤ |u + (i + 1) * (c / N)|) :
    Tendsto (fun N : ℕ => c / N * ∑ i ∈ Finset.range ⌊(v - u) / (c / N)⌋₊,
        Real.log |2 * Real.sin (u + (i + 1) * (c / N))|) atTop
      (𝓝 (Hyperbolic.lobachevsky u - Hyperbolic.lobachevsky v)) := by
  have hpi := Real.pi_pos
  have hstep : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have hbound := tendsto_step_mul_bound hc hv hv' hδ0 hδ
  have huc : UniformContinuousOn Hyperbolic.lobachevsky (Set.Icc u v) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      Hyperbolic.FigureEightLongitude.continuous_lobachevsky.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd0, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 8) (by positivity)
  filter_upwards [eventually_gt_atTop 0, hδ0, hδ1, hdist,
    (tendsto_order.1 hstep).2 d hd0, (tendsto_order.1 hstep).2 (π / 2) (by positivity),
    (tendsto_order.1 hbound).2 (ε / 6) (by positivity)] with N hN hδN hδN1 hdN hNd hNpi hBN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < c / (N : ℝ) := by positivity
  have hhδ : 0 < c / (N : ℝ) * δ N := by positivity
  have hhδ1 : c / (N : ℝ) * δ N ≤ π / 2 := by
    have : c / (N : ℝ) * δ N ≤ c / (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hδN1 hh.le
    linarith
  have key := abs_mul_sum_log_abs_two_mul_sin_sub_le (h := c / (N : ℝ)) (u := u) (v := v)
    (B := log 2 + |log (4 / π * (c / N * δ N) * sin v)|) (ω := ε / 8) hh hu hu' hv hv'
    (fun i h0 => by
      have := hdN i
      rw [h0, abs_zero] at this
      linarith)
    (fun i hi => by
      have hi' : ((i : ℝ) + 1) ≤ (v - u) / (c / (N : ℝ)) := by
        have h1 : i + 1 ≤ ⌊(v - u) / (c / (N : ℝ))⌋₊ := Finset.mem_range.1 hi
        have h2 : ((i + 1 : ℕ) : ℝ) ≤ (v - u) / (c / (N : ℝ)) :=
          (Nat.le_floor_iff (div_nonneg (by linarith) hh.le)).1 h1
        exact_mod_cast h2
      rw [le_div_iff₀ hh] at hi'
      have hpos : 0 < ((i : ℝ) + 1) * (c / (N : ℝ)) := by positivity
      exact abs_log_abs_two_mul_sin_le (by linarith) (by linarith) hv hv' hhδ hhδ1 (hdN i))
    (by
      have : 0 ≤ log 2 := Real.log_nonneg one_le_two
      positivity)
    (fun x hx y hy hxy => by
      have := hd x hx y hy (by rw [Real.dist_eq]; exact lt_of_le_of_lt hxy hNd)
      rw [Real.dist_eq] at this
      exact this.le)
  rw [Real.dist_eq]
  have hB' : c / (N : ℝ) * (log 2 + |log (4 / π * (c / N * δ N) * sin v)|) < ε / 6 := hBN
  linarith

end VolumeConjecture
