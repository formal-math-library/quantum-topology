import Canon.Lemmas.StateIntegral.Band
import Canon.Lemmas.StateIntegral.Growth
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.SaddlePhase

/-!
# The value of the figure-eight state integral

The state integral `I_{1,2}` at a rational point is the sum of its two saddle summands, and at
`b = 1` this gives the state integral of the figure-eight knot in closed form.
-/

noncomputable section

open Complex MeasureTheory

attribute [local instance 10000] NormedField.toNormedCommRing

namespace StateIntegral

/-- The integral `I_{1,2}` at a rational point is the sum of the summands at its two saddles. -/
theorem value_one_two_eq (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {h : ℝ}
    (h0 : -(1 / 6 : ℝ) < h) (h1 : h < 0) {P Q : ℤ} (hPQ : (M : ℤ) * P + N * Q = 1) {ε : ℝ}
    (hε : 0 < ε) :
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
                (1 - z) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N)) /
              ((1 + 2 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 2 *
                cyclicDilogFull M θm (rootOfUnity N M) ^ 2) *
              stateSum 1 2 M N P Q θp θm := by
  intro b s hε'
  have hπ := Real.pi_pos
  have hs : 0 < ratS M N := ratS_pos hM hN
  have hb : 0 < ratB M N := ratB_pos hM hN
  have hsc : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hbc : (ratB M N : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsb : (ratS M N : ℂ) * ratB M N = M := by exact_mod_cast ratS_mul_ratB hN
  have hss : (ratS M N : ℂ) * ratS M N = (M : ℂ) * N := by exact_mod_cast ratS_mul_self M N
  have hgen : ∀ w : ℂ, ratS M N * w.im = h →
      gluingFunction 1 2 (exp (2 * Real.pi * ratS M N * w)) ≠ 1 := by
    intro w hw hg
    have key (c : ℝ) (hc : c = Real.pi / 3 ∨ c = -(Real.pi / 3))
        (he : exp (2 * Real.pi * ratS M N * w) = exp ((c : ℂ) * I)) : False := by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
      have him := congrArg Complex.im hn
      simp at him
      rw [mul_assoc, hw] at him
      rcases hc with rfl | rfl
      · have e : h = 1 / 6 + (n : ℝ) :=
          mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ.ne') (by linear_combination him)
        have hlo : (-1 : ℝ) < n := by linarith
        have hhi : (n : ℝ) < 0 := by linarith
        norm_cast at hlo hhi
        omega
      · have e : h = -(1 / 6) + (n : ℝ) :=
          mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ.ne') (by linear_combination him)
        have hlo : (0 : ℝ) < n := by linarith
        have hhi : (n : ℝ) < 1 := by linarith
        norm_cast at hlo hhi
        omega
    rcases (gluingFunction_one_two_eq_one_iff _).1 hg with e | e
    · exact key _ (Or.inl rfl) (e.trans (congrArg exp (by push_cast; ring)))
    · exact key _ (Or.inr rfl) (e.trans (congrArg exp (by push_cast; ring)))
  rw [show value 1 2 b ε = value 1 2 (ratB M N) ε from rfl,
    value_eq_finsum_saddles one_pos one_lt_two hM hN hMN hPQ (by linarith) h1 hgen hε hε',
    show b = ratB M N from rfl, show s = ratS M N from rfl, saddles_one_two hs h0 h1]
  have hne : (I / (6 * ratS M N) : ℂ) ≠ 5 * I / (6 * ratS M N) := by
    intro e
    have h4 : 4 * I / (6 * (ratS M N : ℂ)) = 0 := by linear_combination -e
    simp [hs.ne'] at h4
  rw [finsum_mem_pair hne, finsum_mem_pair hne]
  have key (w : ℂ) (c : ℝ) (hc : c = Real.pi / 3 ∨ c = 5 * Real.pi / 3)
      (hw : 2 * Real.pi * ratS M N * w = (c : ℂ) * I) :
      bandIntegrand 1 2 M N (2 * Real.pi * ratS M N * w) * bandSum 1 2 M N P Q (ratS M N) w /
          (((1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ) * exp (2 * Real.pi * ratS M N * w) /
            (1 - exp (2 * Real.pi * ratS M N * w))) =
        I * exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
          (exp (I * rogersDilogAt (exp (2 * Real.pi * ratS M N * w))
                (2 * Real.pi * ratS M N * w) / (Real.pi * M * N)) *
              (1 - exp (2 * Real.pi * ratS M N * w)) ^
                ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N)) /
            ((1 + 2 * exp (2 * Real.pi * ratS M N * w) /
                (1 - exp (2 * Real.pi * ratS M N * w))) *
              cyclicDilogFull N (exp (2 * Real.pi * ratB M N * w)) (rootOfUnity M N) ^ 2 *
              cyclicDilogFull M (exp (2 * Real.pi * w / ratB M N)) (rootOfUnity N M) ^ 2) *
            stateSum 1 2 M N P Q (exp (2 * Real.pi * ratB M N * w))
              (exp (2 * Real.pi * w / ratB M N))) := by
    have hp : 2 * Real.pi * ratB M N * w = 2 * Real.pi * ratS M N * w / N := by
      field_simp
      refine mul_left_cancel₀ hsc ?_
      linear_combination (w * N) * hsb - w * hss
    have hm : 2 * Real.pi * w / ratB M N = 2 * Real.pi * ratS M N * w / M := by
      field_simp
      linear_combination -w * hsb
    have e₁ : (c : ℂ) * I / N = ((c / N : ℝ) : ℂ) * I := by push_cast; ring
    have e₂ : (c : ℂ) * I / M = ((c / M : ℝ) : ℂ) * I := by push_cast; ring
    rw [bandSum, hp, hm, hw, e₁, e₂]
    have hc01 : 0 < c ∧ c < 2 * Real.pi := by rcases hc with rfl | rfl <;> constructor <;> linarith
    have hkey := exp_leftExponent_eq_saddleSummand hM hN hMN hc
    rw [bandIntegrand_eq_of_re_nonpos hM hN hMN (by simp)
      (by simp [abs_of_pos hc01.1]; linarith [hc01.2])
      (by simp [hc01.1.ne'])]
    rw [show ((2 : ℕ) : ℂ) * leftExponent M N (c * I) -
        ((1 : ℕ) : ℂ) * I * bandArg M N (c * I) ^ 2 / (4 * Real.pi * M * N) =
      2 * leftExponent M N (c * I) - I * bandArg M N (c * I) ^ 2 / (4 * Real.pi * M * N) by
        push_cast; ring]
    have hE : exp (2 * leftExponent M N (c * I) -
        I * bandArg M N (c * I) ^ 2 / (4 * Real.pi * M * N)) =
        I * (exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
          (exp (I * rogersDilogAt (exp (c * I)) (c * I) / (Real.pi * M * N)) *
            (1 - exp (c * I)) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N))) /
          (cyclicDilogFull N (exp ((c / N : ℝ) * I)) (rootOfUnity M N) ^ 2 *
            cyclicDilogFull M (exp ((c / M : ℝ) * I)) (rootOfUnity N M) ^ 2)) := by
      rw [← hkey, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    rw [hE, Nat.cast_one, Nat.cast_ofNat]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [key (I / (6 * ratS M N)) (Real.pi / 3) (Or.inl rfl) (by push_cast; field_simp; norm_num),
    key (5 * I / (6 * ratS M N)) (5 * Real.pi / 3) (Or.inr rfl)
      (by push_cast; field_simp; norm_num)]
  rw [mul_inv, inv_I]
  ring_nf
  simp only [I_sq]
  ring

/-- The value of `I_{1,2}` at `b = 1`. -/
theorem value_one_two_one (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    value 1 2 1 ε = exp (Real.pi * I / 6) *
      (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) := by
  intro V
  have hPQ : ((1 : ℕ) : ℤ) * 1 + ((1 : ℕ) : ℤ) * 0 = 1 := by simp
  have h := value_one_two_eq 1 1 one_pos one_pos (Nat.coprime_one_left 1)
    (h := -(1 / 12)) (by norm_num) (by norm_num) hPQ hε
  have hS := saddleSum_eq_rootSums (M := 1) (N := 1) one_pos one_pos (Nat.coprime_one_left 1)
    hPQ (h := -(1 / 12)) (by norm_num) (by norm_num)
  dsimp only at h hS
  rw [← h (by norm_num; linarith), rootSums_one_one,
    show √(((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 1 by simp] at hS
  rw [← hS, ← mul_assoc, ← exp_add, ofReal_one,
    show (Real.pi : ℂ) * I / 6 + -(Real.pi * I * ((1 : ℂ) ^ 2 + ((1 : ℂ) ^ 2)⁻¹) / 12) = 0 by
      norm_num; ring, exp_zero, one_mul]

/-- The state integral of the figure-eight knot at `b = 1`. -/
theorem dilogRatioIntegral_one (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    dilogRatioIntegral 1 ε =
      (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) := by
  intro V
  rw [dilogRatioIntegral_eq one_pos hε (by norm_num; linarith), value_one_two_one ε hε hε',
    ← mul_assoc, ← exp_add, ofReal_one,
    show -(Real.pi * I * ((1 : ℂ) ^ 2 + ((1 : ℂ) ^ 2)⁻¹) / 12) + (Real.pi : ℂ) * I / 6 = 0 by
      norm_num; ring, exp_zero, one_mul]

/-- The state integral of the figure-eight knot at `b = 1` is a positive real number. -/
theorem dilogRatioIntegral_one_pos (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ r : ℝ, 0 < r ∧ dilogRatioIntegral 1 ε = r := by
  refine ⟨_, ?_, dilogRatioIntegral_one ε hε hε'⟩
  have hV : 0 < 2 * (dilog (exp (Real.pi * I / 3))).im := by
    rw [two_mul_im_dilog_eq_figureEightVolume]
    linarith [Hyperbolic.figureEightVolume_zero_bounds.1]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  refine div_pos (sub_pos.2 (Real.exp_lt_exp.2 ?_)) (by positivity)
  linarith [div_pos hV hπ]

end StateIntegral

end
