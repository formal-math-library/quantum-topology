/-
A two-to-one map of the cylinder onto the plane, branched at the centres of the two holes, in
which the figure-eight curve lifts to a sine curve.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The fold of the cylinder onto the plane

The map `fold (μ, ϑ) = (10/3 · nrm μ · sin ϑ / nrm (sin ϑ), 10/3 · nrm μ · μ · cos ϑ / nrm (sin ϑ))`,
with `nrm x = √(1 + 16/9 x²)`, sends the sine curve `μ = sin ϑ` to Gerono's lemniscate
`(10/3 sin ϑ, 10/3 sin ϑ cos ϑ)`.  It is invariant under `(μ, ϑ) ↦ (-μ, π - ϑ)` and has no other
coincidences, and it is a local diffeomorphism away from the two points `(0, ± π/2)`, which it
sends to `(± 2, 0)`.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.foldX_sin`, `Skein.TwicePuncturedDisc.Plumbing.foldY_sin`:
  the sine curve goes to the lemniscate.
* `Skein.TwicePuncturedDisc.Plumbing.fold_eq_fold`: the fibres of the fold.
-/

open Real
open scoped ContDiff Real

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The function `x ↦ √(1 + 16/9 x²)`. -/
def nrm (x : ℝ) : ℝ := √(1 + 16 / 9 * x ^ 2)

/-- The quantity `1 + 16/9 * x ^ 2` under the square root of `nrm` is positive. -/
theorem nrm_arg_pos (x : ℝ) : 0 < 1 + 16 / 9 * x ^ 2 := by positivity

/-- The function `nrm` is positive. -/
theorem nrm_pos (x : ℝ) : 0 < nrm x := Real.sqrt_pos.2 (nrm_arg_pos x)

/-- The function `nrm` does not vanish. -/
theorem nrm_ne_zero (x : ℝ) : nrm x ≠ 0 := (nrm_pos x).ne'

/-- The square of `nrm x` is `1 + 16/9 * x ^ 2`. -/
theorem nrm_sq (x : ℝ) : nrm x ^ 2 = 1 + 16 / 9 * x ^ 2 :=
  Real.sq_sqrt (nrm_arg_pos x).le

/-- The function `nrm` is at least `1`. -/
theorem one_le_nrm (x : ℝ) : 1 ≤ nrm x := by
  have h := nrm_sq x
  have hp := nrm_pos x
  nlinarith [sq_nonneg x]

/-- The function `nrm` is even. -/
@[simp] theorem nrm_neg (x : ℝ) : nrm (-x) = nrm x := by simp [nrm]

/-- The value of `nrm` at `0` is `1`. -/
@[simp] theorem nrm_zero : nrm 0 = 1 := by simp [nrm]

/-- The value of `nrm` at `1` is `5/3`. -/
theorem nrm_one : nrm 1 = 5 / 3 := by
  have h : (1 : ℝ) + 16 / 9 * 1 ^ 2 = (5 / 3) ^ 2 := by norm_num
  rw [nrm, h, Real.sqrt_sq (by norm_num)]

/-- The function `nrm` is smooth. -/
theorem contDiff_nrm : ContDiff ℝ ∞ nrm := by
  unfold nrm
  exact ContDiff.sqrt (by fun_prop) fun x => (nrm_arg_pos x).ne'

/-- The derivative of `nrm`. -/
theorem hasDerivAt_nrm (x : ℝ) : HasDerivAt nrm (16 / 9 * x / nrm x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + 16 / 9 * x ^ 2) (16 / 9 * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (16 / 9 : ℝ)).const_add 1
    simpa using this
  have h2 := h1.sqrt (nrm_arg_pos x).ne'
  refine h2.congr_deriv ?_
  change 16 / 9 * (2 * x) / (2 * nrm x) = 16 / 9 * x / nrm x
  have := nrm_ne_zero x
  field_simp

/-- The first coordinate of the fold. -/
def foldX (μ ϑ : ℝ) : ℝ := 10 / 3 * nrm μ * sin ϑ / nrm (sin ϑ)

/-- The second coordinate of the fold. -/
def foldY (μ ϑ : ℝ) : ℝ := 10 / 3 * nrm μ * μ * cos ϑ / nrm (sin ϑ)

/-- The sine curve goes to Gerono's lemniscate. -/
theorem foldX_sin (ϑ : ℝ) : foldX (sin ϑ) ϑ = 10 / 3 * sin ϑ := by
  unfold foldX
  have := nrm_ne_zero (sin ϑ)
  field_simp

/-- On the sine curve `μ = sin ϑ` the second coordinate of the fold is `10/3 * sin ϑ * cos ϑ`. -/
theorem foldY_sin (ϑ : ℝ) : foldY (sin ϑ) ϑ = 10 / 3 * sin ϑ * cos ϑ := by
  unfold foldY
  have := nrm_ne_zero (sin ϑ)
  field_simp

/-- The fold is invariant under `(μ, ϑ) ↦ (-μ, π - ϑ)`. -/
theorem foldX_neg_pi_sub (μ ϑ : ℝ) : foldX (-μ) (π - ϑ) = foldX μ ϑ := by
  simp [foldX]

/-- The second coordinate of the fold is invariant under `(μ, ϑ) ↦ (-μ, π - ϑ)`. -/
theorem foldY_neg_pi_sub (μ ϑ : ℝ) : foldY (-μ) (π - ϑ) = foldY μ ϑ := by
  simp [foldY]

/-- The first coordinate of the fold is `2π`-periodic in the angle. -/
theorem foldX_add_two_pi (μ ϑ : ℝ) : foldX μ (ϑ + 2 * π) = foldX μ ϑ := by
  simp [foldX]

/-- The second coordinate of the fold is `2π`-periodic in the angle. -/
theorem foldY_add_two_pi (μ ϑ : ℝ) : foldY μ (ϑ + 2 * π) = foldY μ ϑ := by
  simp [foldY]

/-- The first coordinate of the fold changes sign under `(μ, ϑ) ↦ (-μ, ϑ + π)`. -/
theorem foldX_add_pi_neg (μ ϑ : ℝ) : foldX (-μ) (ϑ + π) = -foldX μ ϑ := by
  simp [foldX]
  ring

/-- The second coordinate of the fold is invariant under `(μ, ϑ) ↦ (-μ, ϑ + π)`. -/
theorem foldY_add_pi_neg (μ ϑ : ℝ) : foldY (-μ) (ϑ + π) = foldY μ ϑ := by
  simp [foldY]

/-- The first coordinate of the fold is a smooth function of the pair `(μ, ϑ)`. -/
theorem contDiff_foldX : ContDiff ℝ ∞ fun p : ℝ × ℝ => foldX p.1 p.2 := by
  unfold foldX
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => nrm p.1 := contDiff_nrm.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => nrm (sin p.2) :=
    contDiff_nrm.comp (contDiff_sin.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  exact ((contDiff_const.mul h1).mul h3).div h2 fun p => nrm_ne_zero _

/-- The second coordinate of the fold is a smooth function of the pair `(μ, ϑ)`. -/
theorem contDiff_foldY : ContDiff ℝ ∞ fun p : ℝ × ℝ => foldY p.1 p.2 := by
  unfold foldY
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => nrm p.1 := contDiff_nrm.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => nrm (sin p.2) :=
    contDiff_nrm.comp (contDiff_sin.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  exact (((contDiff_const.mul h1).mul contDiff_fst).mul h3).div h2 fun p => nrm_ne_zero _

/-! ### The fibres -/

/-- The algebra behind the fibres of the fold. -/
theorem fold_fibre_aux {μ μ' s c s' c' N N' n n' : ℝ} (hsc : s ^ 2 + c ^ 2 = 1)
    (hsc' : s' ^ 2 + c' ^ 2 = 1) (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hN' : N' ^ 2 = 1 + 16 / 9 * μ' ^ 2) (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hn' : n' ^ 2 = 1 + 16 / 9 * s' ^ 2) (hNp : 0 < N) (hNp' : 0 < N') (hnp : 0 < n)
    (hnp' : 0 < n') (hp : N * s * n' = N' * s' * n) (hq : N * μ * c * n' = N' * μ' * c' * n) :
    (μ' = μ ∧ s' = s ∧ c' = c) ∨ (μ' = -μ ∧ s' = s ∧ c' = -c) := by
  have hK : 0 < n ^ 2 * n' ^ 2 := by positivity
  have e1 : 25 / 9 * (N * s * n') ^ 2 * μ ^ 2 + (N * μ * c * n') ^ 2 =
      μ ^ 2 * (1 + 16 / 9 * μ ^ 2) * (n ^ 2 * n' ^ 2) := by
    linear_combination (μ ^ 2 * n' ^ 2 * (1 + 16 / 9 * s ^ 2)) * hN +
      (μ ^ 2 * n' ^ 2 * N ^ 2) * hsc - (μ ^ 2 * n' ^ 2 * (1 + 16 / 9 * μ ^ 2)) * hn
  have e1' : 25 / 9 * (N' * s' * n) ^ 2 * μ' ^ 2 + (N' * μ' * c' * n) ^ 2 =
      μ' ^ 2 * (1 + 16 / 9 * μ' ^ 2) * (n ^ 2 * n' ^ 2) := by
    linear_combination (μ' ^ 2 * n ^ 2 * (1 + 16 / 9 * s' ^ 2)) * hN' +
      (μ' ^ 2 * n ^ 2 * N' ^ 2) * hsc' - (μ' ^ 2 * n ^ 2 * (1 + 16 / 9 * μ' ^ 2)) * hn'
  have b1 : 25 / 9 * (N * s * n') ^ 2 = N ^ 2 * (n ^ 2 * n' ^ 2) - N ^ 2 * n' ^ 2 * c ^ 2 := by
    linear_combination (N ^ 2 * n' ^ 2) * hsc - (N ^ 2 * n' ^ 2) * hn
  have b1' : 25 / 9 * (N' * s' * n) ^ 2 =
      N' ^ 2 * (n ^ 2 * n' ^ 2) - N' ^ 2 * n ^ 2 * c' ^ 2 := by
    linear_combination (N' ^ 2 * n ^ 2) * hsc' - (N' ^ 2 * n ^ 2) * hn'
  rw [← hp, ← hq] at e1'
  rw [← hp] at b1'
  generalize N * s * n' = P at e1 e1' b1 b1'
  generalize N * μ * c * n' = Q at e1 e1'
  generalize n ^ 2 * n' ^ 2 = K at e1 e1' b1 b1' hK
  have hc2 : 0 ≤ N ^ 2 * n' ^ 2 * c ^ 2 := by positivity
  have hc2' : 0 ≤ N' ^ 2 * n ^ 2 * c' ^ 2 := by positivity
  -- the squares of the first coordinates agree
  have hm : μ' ^ 2 = μ ^ 2 := by
    by_contra hne
    have h1 : (μ ^ 2 - μ' ^ 2) * (25 / 9 * P ^ 2 - K * (1 + 16 / 9 * (μ ^ 2 + μ' ^ 2))) = 0 := by
      linear_combination e1 - e1'
    have h2 : 25 / 9 * P ^ 2 = K * (1 + 16 / 9 * (μ ^ 2 + μ' ^ 2)) := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd (by linarith) hne
      · linarith
    have h3 : Q ^ 2 = -(16 / 9) * K * (μ ^ 2 * μ' ^ 2) := by
      linear_combination e1 - μ ^ 2 * h2
    have h5 : 0 ≤ K * (μ ^ 2 * μ' ^ 2) := by positivity
    have h4 : μ ^ 2 * μ' ^ 2 = 0 := by
      have h6 : K * (μ ^ 2 * μ' ^ 2) = 0 := by
        have hQ := sq_nonneg Q
        rw [h3] at hQ
        linarith
      rcases mul_eq_zero.1 h6 with h | h
      · exact absurd h hK.ne'
      · exact h
    rcases mul_eq_zero.1 h4 with h | h
    · have h7 : 0 < μ' ^ 2 := lt_of_le_of_ne (sq_nonneg _) (fun e => hne (by rw [h, ← e]))
      have hN1 : N ^ 2 = 1 := by rw [hN, h]; ring
      have h8 : 25 / 9 * P ^ 2 ≤ K := by
        rw [b1]
        rw [hN1] at hc2 ⊢
        linarith
      have h9 : 0 < K * μ' ^ 2 := by positivity
      rw [h] at h2
      linarith
    · have h7 : 0 < μ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (fun e => hne (by rw [h, ← e]))
      have hN1 : N' ^ 2 = 1 := by rw [hN', h]; ring
      have h8 : 25 / 9 * P ^ 2 ≤ K := by
        rw [b1']
        rw [hN1] at hc2' ⊢
        linarith
      have h9 : 0 < K * μ ^ 2 := by positivity
      rw [h] at h2
      linarith
  clear e1 e1' b1 b1' hc2 hc2' hK
  have hNN : N' = N := by
    have h1 : N' ^ 2 = N ^ 2 := by rw [hN, hN', hm]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact h
    · linarith
  subst hNN
  -- the sines agree
  have hxs : s * n' = s' * n := by
    have h1 : N' * (s * n') = N' * (s' * n) := by linarith
    exact mul_left_cancel₀ hNp.ne' h1
  have hss : s' = s := by
    have h1 : s ^ 2 * (1 + 16 / 9 * s' ^ 2) = s' ^ 2 * (1 + 16 / 9 * s ^ 2) := by
      rw [← hn, ← hn']
      linear_combination (s * n' + s' * n) * hxs
    have h2 : s ^ 2 = s' ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact h.symm
    · rw [h] at hxs
      have h3 : s' * (n + n') = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [h, h4, neg_zero]
      · exact absurd h4 (by positivity)
  subst hss
  have hnn : n' = n := by
    have h1 : n' ^ 2 = n ^ 2 := by rw [hn, hn']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact h
    · linarith
  subst hnn
  have hyc : μ * c = μ' * c' := by
    have h1 : N' * n' * (μ * c) = N' * n' * (μ' * c') := by linarith
    exact mul_left_cancel₀ (by positivity) h1
  have hcc : c' ^ 2 = c ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hm with h | h
  · rcases eq_or_ne μ 0 with h0 | h0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcc with h1 | h1
      · exact Or.inl ⟨h, rfl, h1⟩
      · exact Or.inr ⟨by rw [h, h0, neg_zero], rfl, h1⟩
    · refine Or.inl ⟨h, rfl, ?_⟩
      rw [h] at hyc
      exact (mul_left_cancel₀ h0 hyc).symm
  · rcases eq_or_ne μ 0 with h0 | h0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcc with h1 | h1
      · exact Or.inl ⟨by rw [h, h0, neg_zero], rfl, h1⟩
      · exact Or.inr ⟨h, rfl, h1⟩
    · refine Or.inr ⟨h, rfl, ?_⟩
      rw [h] at hyc
      have h1 : μ * c = μ * (-c') := by linarith
      have := mul_left_cancel₀ h0 h1
      linarith

/-- **The fibres of the fold.**  Two points of the cylinder with the same image differ by the
involution `(μ, ϑ) ↦ (-μ, π - ϑ)`. -/
theorem fold_eq_fold {μ ϑ μ' ϑ' : ℝ} (hX : foldX μ ϑ = foldX μ' ϑ')
    (hY : foldY μ ϑ = foldY μ' ϑ') :
    (μ' = μ ∧ sin ϑ' = sin ϑ ∧ cos ϑ' = cos ϑ) ∨
      (μ' = -μ ∧ sin ϑ' = sin ϑ ∧ cos ϑ' = -cos ϑ) := by
  have hnp := nrm_pos (sin ϑ)
  have hnp' := nrm_pos (sin ϑ')
  refine fold_fibre_aux (sin_sq_add_cos_sq ϑ) (sin_sq_add_cos_sq ϑ') (nrm_sq μ) (nrm_sq μ')
    (nrm_sq (sin ϑ)) (nrm_sq (sin ϑ')) (nrm_pos μ) (nrm_pos μ') hnp hnp' ?_ ?_
  · unfold foldX at hX
    rw [div_eq_div_iff hnp.ne' hnp'.ne'] at hX
    linarith
  · unfold foldY at hY
    rw [div_eq_div_iff hnp.ne' hnp'.ne'] at hY
    linarith

end Skein.TwicePuncturedDisc.Plumbing
