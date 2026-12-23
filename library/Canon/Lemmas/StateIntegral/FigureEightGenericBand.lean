import Canon.Lemmas.StateIntegral.GenericBandEvaluation
import Canon.Lemmas.StateIntegral.RootSums

/-!
# The figure-eight state integral through the saddles of any generic band

At `(A, B) = (1, 2)` the evaluation by saddles holds in the band at every generic height. Each
summand carries, besides the principal powers, the power of `g (z) = 1` along the lift
`2πsw` of `log z`; this power is `1` in the bands at heights between `-1/6` and `0`.

## Main results

* `StateIntegral.value_one_two_eq_of_generic`: the evaluation in any generic band.
* `StateIntegral.two_mul_log_one_sub_saddle`: the branch fits in the bands next to the axis.
* `StateIntegral.im_sub_ne_intCast_of_mem_Ioo`: those bands are generic.
-/

noncomputable section

open Complex MeasureTheory

attribute [local instance 10000] NormedField.toNormedCommRing

namespace StateIntegral

/-- The integral `I_{1,2}` at a rational point is the sum of the summands at the saddles of any
generic band, the last exponential being the branch factor. -/
theorem value_one_two_eq_of_generic {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    {P Q : ℤ} (hPQ : (M : ℤ) * P + N * Q = 1) {h : ℝ}
    (hgen : ∀ w : ℂ, gluingFunction 1 2 (exp (2 * Real.pi * (√((M : ℝ) * N) : ℝ) * w)) = 1 →
      ∀ k : ℤ, √((M : ℝ) * N) * w.im - h ≠ k)
    {ε : ℝ} (hε : 0 < ε) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    ε < (b + b⁻¹) / 2 →
      value 1 2 b ε =
        exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
          (s : ℂ)⁻¹ *
          ∑ᶠ w ∈ saddles 1 2 s h,
            let z : ℂ := exp (2 * Real.pi * s * w)
            let θp : ℂ := exp (2 * Real.pi * b * w)
            let θm : ℂ := exp (2 * Real.pi * w / b)
            exp (I * rogersDilogAt z (2 * Real.pi * s * w) / (Real.pi * M * N)) *
                (1 - z) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N)) *
                exp ((2 * Real.pi * s * w - Real.pi * I - 2 * log (1 - z)) *
                  (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N)) /
              ((1 + 2 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 2 *
                cyclicDilogFull M θm (rootOfUnity N M) ^ 2) *
              stateSum 1 2 M N P Q θp θm := by
  intro b s hε'
  rw [show value 1 2 b ε = _ from value_eq_finsum_rogers one_pos one_lt_two (by decide) hM hN
    hMN hPQ hgen hε hε', show ratS M N = s from rfl]
  have hs : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos hM hN).ne'
  have hsq : (s : ℂ) * s = M * N := by
    rw [← ofReal_mul, show s * s = _ from ratS_mul_self M N]; push_cast; rfl
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hb : (b : ℂ) = s / N := by
    rw [show b = (M : ℝ) / s from ratB_eq_div hM hN, ofReal_div, ofReal_natCast,
      div_eq_div_iff hs hN', hsq]
  have hb' : (b : ℂ)⁻¹ = s / M := by rw [hb]; field_simp; linear_combination -hsq
  refine congrArg₂ (· * ·) (by norm_num) (finsum_congr fun w => finsum_congr fun hw => ?_)
  simp only []
  rw [show 2 * (Real.pi : ℂ) * b * w = 2 * Real.pi * s * w / N by rw [hb]; ring,
    show 2 * (Real.pi : ℂ) * w / b = 2 * Real.pi * s * w / M by
      rw [div_eq_mul_inv, hb']; ring,
    cpow_def_of_ne_zero (slitPlane_ne_zero
      (one_sub_mem_slitPlane_of_gluingFunction_eq_one two_pos (by decide) hw.1))]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize hX : 2 * (Real.pi : ℂ) * s * w = X
  have harg : -((2 * log (1 - exp X) - (X - I * Real.pi)) / (2 * Real.pi * I)) *
      (X + I * Real.pi * (2 * ((M : ℂ) + N) + 1)) / (2 * M * N) =
      (X - Real.pi * I - 2 * log (1 - exp X)) *
        (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N) := by
    generalize log (1 - exp X) = l
    rw [← hX]
    field_simp
    ring_nf
    linear_combination (-8 * Real.pi * s * w * I + 16 * Real.pi * (s : ℂ) ^ 2 * w ^ 2 -
      16 * s * w * l) * I_sq
  push_cast
  rw [one_mul, harg]
  ring_nf

/-- In a band at a height between `-1/6` and `0` the principal logarithm of `1 - z` fits the lift
`2πsw` of `log z`, so the branch factor is `1`. -/
theorem two_mul_log_one_sub_saddle {s h : ℝ} {w : ℂ} (hs : 0 < s) (h0 : -(1 / 6 : ℝ) < h)
    (h1 : h < 0) (hw : w ∈ saddles 1 2 s h) :
    2 * log (1 - exp (2 * Real.pi * s * w)) = 2 * Real.pi * s * w - Real.pi * I := by
  rw [saddles_one_two hs h0 h1] at hw
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have key : ∀ c : ℝ, 2 * (Real.pi : ℂ) * s * w = (c : ℂ) * I → c ∈ Set.Ioo 0 (2 * Real.pi) →
      2 * Real.cos (c / 2) ^ 2 - 1 = 1 / 2 →
      2 * log (1 - exp (2 * Real.pi * s * w)) = 2 * Real.pi * s * w - Real.pi * I := by
    intro c hc hmem hcos
    have e : 1 - exp ((c : ℂ) * I) = exp ((((c - Real.pi) / 2 : ℝ) : ℂ) * I) := by
      have hsq : Real.sin (c / 2) ^ 2 = 1 / 4 := by
        linarith [Real.sin_sq_add_cos_sq (c / 2)]
      have hsin : Real.sin (c / 2) = 1 / 2 := by
        nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := c / 2) (by linarith [hmem.1])
          (by linarith [hmem.2])]
      rw [exp_ofReal_mul_I c, exp_ofReal_mul_I ((c - Real.pi) / 2),
        show c = 2 * (c / 2) by ring, Real.cos_two_mul, Real.sin_two_mul,
        show (2 * (c / 2) - Real.pi) / 2 = c / 2 - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hsin, hcos]
      push_cast
      ring
    rw [hc, e, log_exp (by simp; linarith [hmem.1, Real.pi_pos])
      (by simp; linarith [hmem.2, Real.pi_pos])]
    push_cast
    ring
  rcases hw with rfl | rfl
  · refine key (Real.pi / 3) (by push_cast; field_simp; norm_num)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sq_cos_pi_div_six]
    norm_num
  · refine key (5 * Real.pi / 3) (by push_cast; field_simp; norm_num)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    rw [show 5 * Real.pi / 3 / 2 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, neg_sq,
      Real.sq_cos_pi_div_six]
    norm_num

/-- Every height between `-1/6` and `0` is generic: no lift of a root lies on an edge of a
translate of its band. -/
theorem im_sub_ne_intCast_of_mem_Ioo {s h : ℝ} {w : ℂ} (h0 : -(1 / 6 : ℝ) < h)
    (h1 : h < 0) (hw : gluingFunction 1 2 (exp (2 * Real.pi * s * w)) = 1) (k : ℤ) :
    s * w.im - h ≠ k := by
  intro hk
  have key : ∀ (d : ℝ) (c : ℂ), c = ((2 * Real.pi * d : ℝ) : ℂ) * I →
      exp (2 * Real.pi * s * w) = exp c → d = 1 / 6 ∨ d = -(1 / 6) → False := by
    intro d c hc he hd
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [hc] at him
    have e : s * w.im = d + n :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linear_combination him)
    rcases hd with rfl | rfl
    · have hlo : (0 : ℝ) < (k : ℝ) - n := by linarith
      have hhi : (k : ℝ) - n < 1 := by linarith
      norm_cast at hlo hhi
      omega
    · have hlo : (-1 : ℝ) < (k : ℝ) - n := by linarith
      have hhi : (k : ℝ) - n < 0 := by linarith
      norm_cast at hlo hhi
      omega
  rcases (gluingFunction_one_two_eq_one_iff _).1 hw with e | e
  · exact key (1 / 6) _ (by push_cast; ring) e (Or.inl rfl)
  · exact key (-(1 / 6)) _ (by push_cast; ring) e (Or.inr rfl)

end StateIntegral

end
