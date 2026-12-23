/-
An obstruction to continuous logarithms from two angle functions.
-/
import Canon.Lemmas.Topology.PuncturedPlaneLoop

/-!
# Two angle functions and a loop that winds around their common zero

Let `A` and `B` be continuous complex functions without zeros on a space `S` that are never both
positive real numbers.  If `S` has continuous logarithms (every continuous complex function
without zeros on `S` is the exponential of a continuous function), then the arguments of `A` and
`B` are defined on `S` up to constants, and `arg B + i arg A` is a continuous function without
zeros.  A loop in `S` along which `A` and `B` stay in the right half plane and
`(Im B, Im A)` runs once around the origin winds once around the zero of this function, so there
is no such loop.

This is how one sees, without the fundamental group, that the boundary of a punctured torus is
not the boundary of a disc: `A` and `B` are the two angles of the torus.

* `Complex.arg_mul_im_pos`: the argument of a complex number has the sign of its imaginary part.
* `Complex.false_of_log_of_loop`: the obstruction.
-/

open scoped Real

namespace Complex

/-- The argument of a complex number and its imaginary part have the same sign. -/
theorem arg_mul_im_pos {z : ℂ} (h : z.im ≠ 0) : 0 < arg z * z.im := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact mul_pos_of_neg_of_neg (arg_neg_iff.2 h') h'
  · have h1 : 0 ≤ arg z := arg_nonneg_iff.2 h'.le
    have h2 : arg z ≠ 0 := fun h0 => h (arg_eq_zero_iff.1 h0).2
    exact mul_pos (lt_of_le_of_ne h1 (Ne.symm h2)) h'

/-- If the imaginary part of `z` is a positive multiple of `c`, then `arg z * c` is nonnegative,
and positive unless `c = 0`. -/
theorem arg_mul_pos_of_im_eq {z : ℂ} {r c : ℝ} (hr : 0 < r) (h : z.im = r * c) :
    0 ≤ arg z * c ∧ (c ≠ 0 → 0 < arg z * c) := by
  by_cases hc : c = 0
  · exact ⟨by rw [hc, mul_zero], fun h' => absurd hc h'⟩
  · have h1 : z.im ≠ 0 := by
      rw [h]
      exact mul_ne_zero hr.ne' hc
    have h2 := arg_mul_im_pos h1
    rw [h, mul_left_comm] at h2
    have h3 : 0 < arg z * c := (mul_pos_iff_of_pos_left hr).1 h2
    exact ⟨h3.le, fun _ => h3⟩

/-- Let `S` be a space with continuous logarithms, and `A`, `B` continuous complex functions
without zeros on `S` that are nowhere both positive real.  Then there is no closed curve `γ` in
`S` along which `A` and `B` have positive real part while `Im B` is a positive multiple of
`cos t` and `Im A` a positive multiple of `sin t`. -/
theorem false_of_log_of_loop {S : Type*} [TopologicalSpace S]
    (hlog : ∀ f : S → ℂ, Continuous f → (∀ s, f s ≠ 0) →
      ∃ l : S → ℂ, Continuous l ∧ ∀ s, exp (l s) = f s)
    {A B : S → ℂ} (hA : Continuous A) (hB : Continuous B) (hA0 : ∀ s, A s ≠ 0)
    (hB0 : ∀ s, B s ≠ 0)
    (hAB : ∀ s, (A s).im ≠ 0 ∨ (A s).re < 0 ∨ (B s).im ≠ 0 ∨ (B s).re < 0)
    {γ : ℝ → S} (hγ : Continuous γ) (hγ0 : γ (2 * π) = γ 0)
    (hAre : ∀ t, 0 < (A (γ t)).re) (hBre : ∀ t, 0 < (B (γ t)).re)
    (hAim : ∀ t, ∃ r : ℝ, 0 < r ∧ (A (γ t)).im = r * Real.sin t)
    (hBim : ∀ t, ∃ r : ℝ, 0 < r ∧ (B (γ t)).im = r * Real.cos t) : False := by
  obtain ⟨LA, hLA, hLAe⟩ := hlog A hA hA0
  obtain ⟨LB, hLB, hLBe⟩ := hlog B hB hB0
  -- along `γ`, a logarithm of a function with values in the right half plane is the principal
  -- one up to a constant
  have key : ∀ F L : S → ℂ, Continuous F → Continuous L → (∀ s, exp (L s) = F s) →
      (∀ t, 0 < (F (γ t)).re) → ∃ m : ℤ, ∀ t, L (γ t) = log (F (γ t)) + m * (2 * π * I) := by
    intro F L hF hL hLe hre
    have hne : ∀ t, F (γ t) ≠ 0 := fun t h0 => by
      have := hre t
      rw [h0] at this
      simp at this
    have hc : Continuous fun t => L (γ t) - log (F (γ t)) := by
      refine (hL.comp hγ).sub (continuous_iff_continuousAt.2 fun t => ?_)
      exact ContinuousAt.comp (g := log) (continuousAt_clog (Or.inl (hre t)))
        (hF.comp hγ).continuousAt
    have hint : ∀ t, ∃ k : ℤ, L (γ t) - log (F (γ t)) = k * (2 * π * I) := by
      intro t
      apply exp_eq_one_iff.1
      rw [exp_sub, hLe, exp_log (hne t), div_self (hne t)]
    obtain ⟨m, hm⟩ := hint 0
    refine ⟨m, fun t => ?_⟩
    have h1 := eq_of_continuous_of_forall_exists_int_mul hc hint t 0
    rw [hm] at h1
    linear_combination h1
  obtain ⟨m, hm⟩ := key A LA hA hLA hLAe hAre
  obtain ⟨n, hn⟩ := key B LB hB hLB hLBe hBre
  -- the function `arg B + i arg A`, with the arguments read off from the logarithms
  set G : S → ℂ := fun s =>
    (((LB s).im - n * (2 * π) : ℝ) : ℂ) + (((LA s).im - m * (2 * π) : ℝ) : ℂ) * I with hG
  have hGc : Continuous G := by
    have h1 : Continuous fun s => (LB s).im - n * (2 * π) :=
      (continuous_im.comp hLB).sub continuous_const
    have h2 : Continuous fun s => (LA s).im - m * (2 * π) :=
      (continuous_im.comp hLA).sub continuous_const
    exact (continuous_ofReal.comp h1).add ((continuous_ofReal.comp h2).mul continuous_const)
  have hpos : ∀ (F L : S → ℂ) (k : ℤ) (s : S), exp (L s) = F s → (L s).im - k * (2 * π) = 0 →
      (F s).im = 0 ∧ 0 < (F s).re := by
    intro F L k s hLe h0
    have h1 : (L s).im = k * (2 * π) := by linarith
    have hs : Real.sin (k * (2 * π)) = 0 := by
      have h2 := Real.sin_int_mul_pi (2 * k)
      rw [← h2]
      congr 1
      push_cast
      ring
    rw [← hLe, exp_im, exp_re, h1, hs, Real.cos_int_mul_two_pi]
    exact ⟨by ring, by simpa using Real.exp_pos _⟩
  have hG0 : ∀ s, G s ≠ 0 := by
    intro s hs
    have h1 : (LB s).im - n * (2 * π) = 0 := by
      have := congrArg re hs
      simpa [hG] using this
    have h2 : (LA s).im - m * (2 * π) = 0 := by
      have := congrArg im hs
      simpa [hG] using this
    obtain ⟨ha1, ha2⟩ := hpos A LA m s (hLAe s) h2
    obtain ⟨hb1, hb2⟩ := hpos B LB n s (hLBe s) h1
    rcases hAB s with h | h | h | h
    · exact h ha1
    · exact absurd ha2 (not_lt.2 h.le)
    · exact h hb1
    · exact absurd hb2 (not_lt.2 h.le)
  obtain ⟨LG, hLG, hLGe⟩ := hlog G hGc hG0
  -- along `γ` the function is `arg B + i arg A` with the principal arguments
  have hGγ : ∀ t, G (γ t) = (arg (B (γ t)) : ℂ) + (arg (A (γ t)) : ℂ) * I := by
    intro t
    simp only [hG, hm t, hn t, add_im, log_im, mul_im, intCast_re, intCast_im, mul_re, ofReal_re,
      ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
    congr 2 <;> · congr 1; ring
  -- turned back by the angle `t`, the function has positive real part along `γ`
  have hw : ∀ t : ℝ, 0 < (G (γ t) * exp (((-t : ℝ) : ℂ) * I)).re := by
    intro t
    obtain ⟨r, hr, hrA⟩ := hAim t
    obtain ⟨r', hr', hrB⟩ := hBim t
    have h1 : (G (γ t) * exp (((-t : ℝ) : ℂ) * I)).re =
        arg (B (γ t)) * Real.cos t + arg (A (γ t)) * Real.sin t := by
      rw [hGγ, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      ring
    rw [h1]
    obtain ⟨hb, hb'⟩ := arg_mul_pos_of_im_eq hr' hrB
    obtain ⟨ha, ha'⟩ := arg_mul_pos_of_im_eq hr hrA
    by_cases hc : Real.cos t = 0
    · have hs : Real.sin t ≠ 0 := fun hs => by
        have := Real.sin_sq_add_cos_sq t
        rw [hs, hc] at this
        norm_num at this
      linarith [ha' hs]
    · linarith [hb' hc]
  -- so `LG (γ t) - i t` is the principal logarithm up to a constant, which is absurd after a
  -- full turn
  have hc : Continuous fun t : ℝ =>
      LG (γ t) + ((-t : ℝ) : ℂ) * I - log (G (γ t) * exp (((-t : ℝ) : ℂ) * I)) := by
    have h1 : Continuous fun t : ℝ => ((-t : ℝ) : ℂ) * I :=
      (continuous_ofReal.comp continuous_neg).mul continuous_const
    refine ((hLG.comp hγ).add h1).sub (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (g := log) (continuousAt_clog (Or.inl (hw t)))
      (((hGc.comp hγ).mul (continuous_exp.comp h1)).continuousAt)
  have hint : ∀ t : ℝ, ∃ k : ℤ,
      LG (γ t) + ((-t : ℝ) : ℂ) * I - log (G (γ t) * exp (((-t : ℝ) : ℂ) * I)) =
        k * (2 * π * I) := by
    intro t
    have hne : G (γ t) * exp (((-t : ℝ) : ℂ) * I) ≠ 0 := mul_ne_zero (hG0 _) (exp_ne_zero _)
    apply exp_eq_one_iff.1
    rw [exp_sub, exp_add, hLGe, exp_log hne, div_self hne]
  have h1 := eq_of_continuous_of_forall_exists_int_mul hc hint (2 * π) 0
  have h2 : exp (((-(2 * π) : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_neg, neg_mul, exp_neg]
    push_cast
    rw [exp_two_pi_mul_I, inv_one]
  simp only [hγ0, h2, mul_one, neg_zero, ofReal_zero, zero_mul, exp_zero, add_zero] at h1
  have h3 : ((-(2 * π) : ℝ) : ℂ) * I = 0 := by linear_combination h1
  have h4 := congrArg im h3
  simp [Real.pi_ne_zero] at h4
