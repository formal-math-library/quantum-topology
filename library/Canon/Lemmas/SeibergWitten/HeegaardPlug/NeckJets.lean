/-
The derivatives of the functions that describe a guide in the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JetLE
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckCurve

/-!
# Functions in the neck

The factor by which the curve is brought to the line `0` changes slowly if the neck is long. The
stretch of a handle and its derivatives are comparable.

## Main results

* `SeibergWitten.HeegaardPlug.exists_jetLE_neckFade`: the factor.
* `SeibergWitten.HeegaardPlug.Handle.exists_jetLE_stretch`: the stretch.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivatives of the smooth transition are bounded. -/
theorem exists_abs_iteratedDeriv_smoothTransition_le (n : ℕ) :
    ∃ B, ∀ x, |iteratedDeriv n Real.smoothTransition x| ≤ B := by
  have h1 : Continuous (iteratedDeriv n Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv n
      (by norm_cast; exact le_top)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.continuousOn (s := Icc 0 1))
  have h2 (c : ℝ) (hc : |c| ≤ 1) (x : ℝ) (hx : Real.smoothTransition =ᶠ[𝓝 x] fun _ => c) :
      |iteratedDeriv n Real.smoothTransition x| ≤ 1 := by
    rw [hx.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp [hc]
  refine ⟨max B 1, fun x => ?_⟩
  rcases lt_or_ge x 0 with h3 | h3
  · refine (h2 0 (by simp) x ?_).trans (le_max_right _ _)
    filter_upwards [Iio_mem_nhds h3] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · rcases le_or_gt x 1 with h4 | h4
    · exact (hB x ⟨h3, h4⟩).trans (le_max_left _ _)
    · refine (h2 1 (by simp) x ?_).trans (le_max_right _ _)
      filter_upwards [Ioi_mem_nhds h4] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le

/-- The derivatives of the factor in the neck. -/
theorem exists_jetLE_neckFade : ∃ B : ℝ, 1 ≤ B ∧ (∀ x, |deriv Real.smoothTransition x| ≤ B) ∧
    ∀ d ≥ 3, ∀ y : ℝ × ℝ, JetLE B (fun y : ℝ × ℝ => neckFade d y.2) y ∧
      JetLE (B / (d - 2)) (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y := by
  choose B hB using exists_abs_iteratedDeriv_smoothTransition_le
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hT1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 hT).2
  have hT2 : ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) :=
    (contDiff_infty_iff_deriv.1 hT1).2
  have hB1 (x : ℝ) : |deriv Real.smoothTransition x| ≤ B 1 := by
    simpa [iteratedDeriv_one] using hB 1 x
  have hB2 (x : ℝ) : |deriv (deriv Real.smoothTransition) x| ≤ B 2 := by
    simpa [iteratedDeriv_succ] using hB 2 x
  have hB3 (x : ℝ) : |deriv (deriv (deriv Real.smoothTransition)) x| ≤ B 3 := by
    simpa [iteratedDeriv_succ] using hB 3 x
  have h1 := (abs_nonneg _).trans (hB1 0)
  have h2 := (abs_nonneg _).trans (hB2 0)
  have h3 := (abs_nonneg _).trans (hB3 0)
  refine ⟨1 + B 1 + B 2 + B 3, by linarith, fun x => (hB1 x).trans (by linarith), fun d hd y => ?_⟩
  have hd0 : 1 ≤ d - 2 := by linarith
  have hd1 : (d - 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd0
  have h {g : ℝ → ℝ} (hg : Differentiable ℝ g) : deriv (fun r => g ((r - 1) / (d - 2))) =
      fun r => deriv g ((r - 1) / (d - 2)) * (d - 2)⁻¹ := by
    funext r
    have h4 : HasDerivAt (fun r : ℝ => (r - 1) / (d - 2)) (d - 2)⁻¹ r := by
      simpa using ((hasDerivAt_id r).sub_const 1).div_const (d - 2)
    exact ((hg _).hasDerivAt.comp r h4).deriv
  have e1 : deriv (neckFade d) = fun r => deriv Real.smoothTransition ((r - 1) / (d - 2)) *
      (d - 2)⁻¹ := h (hT.differentiable (by simp))
  have e2 : deriv (deriv (neckFade d)) = fun r => deriv (deriv Real.smoothTransition)
      ((r - 1) / (d - 2)) * (d - 2)⁻¹ * (d - 2)⁻¹ := by
    rw [e1]
    funext r
    rw [deriv_mul_const_field, h (hT1.differentiable (by simp))]
  have e3 : deriv (deriv (deriv (neckFade d))) = fun r =>
      deriv (deriv (deriv Real.smoothTransition)) ((r - 1) / (d - 2)) *
        (d - 2)⁻¹ * (d - 2)⁻¹ * (d - 2)⁻¹ := by
    rw [e2]
    funext r
    rw [deriv_mul_const_field, deriv_mul_const_field, h (hT2.differentiable (by simp))]
  have hi : 0 < (d - 2)⁻¹ := inv_pos.2 (by linarith)
  have g1 {x a : ℝ} (hx : |x| ≤ a) : |x * (d - 2)⁻¹| ≤ a := by
    rw [abs_mul, abs_of_pos hi]
    exact (mul_le_of_le_one_right (abs_nonneg x) hd1).trans hx
  have g2 {x a : ℝ} (hx : |x| ≤ a) (ha : a ≤ 1 + B 1 + B 2 + B 3) :
      |x * (d - 2)⁻¹| ≤ (1 + B 1 + B 2 + B 3) / (d - 2) := by
    rw [abs_mul, abs_of_pos hi, div_eq_mul_inv]
    gcongr
    exact hx.trans ha
  have hc := contDiff_neckFade d
  refine ⟨JetLE.comp_snd hc.contDiffAt ?_ ?_ ?_,
    JetLE.comp_snd (contDiff_infty_iff_deriv.1 hc).2.contDiffAt ?_ ?_ ?_⟩
  · rw [neckFade, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (by linarith)
  · rw [e1]
    exact (g1 (hB1 _)).trans (by linarith)
  · rw [e2]
    exact (g1 (g1 (hB2 _))).trans (by linarith)
  · rw [e1]
    exact g2 (hB1 _) (by linarith)
  · rw [e2]
    exact g2 (g1 (hB2 _)) (by linarith)
  · rw [e3]
    exact g2 (g1 (g1 (hB3 _))) (by linarith)

variable {w d : ℝ}

/-- The factor is between zero and one. -/
theorem neckFade_mem_Icc (d r : ℝ) : neckFade d r ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Far from the handle the factor is one. -/
theorem neckFade_eq_one (hd : 2 < d) {r : ℝ} (hr : d - 1 ≤ r) : neckFade d r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The neck of a handle grows exponentially. -/
theorem Handle.exists_deriv_stretch_le (hd : 2 < d) (H : Handle w d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r, 0 ≤ r →
    |deriv H.stretch r| ≤ K * H.stretch r ∧ |deriv (deriv H.stretch) r| ≤ K * H.stretch r ∧
      |neckArea H.stretch d r| ≤ K * H.stretch r ^ 2 := by
  have hS := H.contDiff_stretch
  have hS1 : ContDiff ℝ ∞ (deriv H.stretch) := (contDiff_infty_iff_deriv.1 hS).2
  have hS2 : ContDiff ℝ ∞ (deriv (deriv H.stretch)) := (contDiff_infty_iff_deriv.1 hS1).2
  have h0 (r : ℝ) : H.stretch r ≠ 0 := (H.stretch_pos r).ne'
  have hc : Continuous fun r => (deriv H.stretch r / H.stretch r,
      deriv (deriv H.stretch) r / H.stretch r, neckArea H.stretch d r / H.stretch r ^ 2) :=
    (hS1.continuous.div hS.continuous h0).prodMk ((hS2.continuous.div hS.continuous h0).prodMk
      ((contDiff_neckArea hS d).continuous.div (hS.continuous.pow 2) fun r => pow_ne_zero 2 (h0 r)))
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := 0) (b := d + 1)).exists_bound_of_continuousOn hc.continuousOn
  have h1 (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ d + 1) : |deriv H.stretch r| ≤ max K 1 * H.stretch r ∧
      |deriv (deriv H.stretch) r| ≤ max K 1 * H.stretch r ∧
        |neckArea H.stretch d r| ≤ max K 1 * H.stretch r ^ 2 := by
    have h2 := (hK r ⟨hr, hr1⟩).trans (le_max_left K 1)
    have h3 := H.stretch_pos r
    have h4 (a b : ℝ) (hb : 0 < b) (h : ‖a / b‖ ≤ max K 1) : |a| ≤ max K 1 * b := by
      rwa [Real.norm_eq_abs, abs_div, abs_of_pos hb, div_le_iff₀ hb] at h
    exact ⟨h4 _ _ h3 ((norm_fst_le _).trans h2),
      h4 _ _ h3 (((norm_fst_le _).trans (norm_snd_le _)).trans h2),
      h4 _ _ (pow_pos h3 2) (((norm_snd_le _).trans (norm_snd_le _)).trans h2)⟩
  refine ⟨max K 1, le_max_right _ _, fun r hr => ?_⟩
  rcases le_or_gt r (d + 1) with h2 | h2
  · exact h1 r hr h2
  have h3 : deriv H.stretch =ᶠ[𝓝 r] H.stretch := by
    filter_upwards [Ioi_mem_nhds h2] with x hx
    exact H.deriv_stretch x hx.le
  have h4 := H.stretch_pos r
  have h5 : |H.stretch r| ≤ max K 1 * H.stretch r := by
    rw [abs_of_pos h4]
    exact le_mul_of_one_le_left h4.le (le_max_right _ _)
  refine ⟨by rwa [h3.eq_of_nhds], by rwa [h3.deriv_eq, h3.eq_of_nhds], ?_⟩
  have h6 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ neckArea H.stretch d r :=
    intervalIntegral.integral_nonneg hr fun x _ => mul_nonneg (neckFade_mem_Icc d x).1 (sq_nonneg _)
  have h7 (r : ℝ) : HasDerivAt (fun r => max K 1 * H.stretch r ^ 2 - neckArea H.stretch d r)
      (max K 1 * (2 * H.stretch r * deriv H.stretch r) - neckFade d r * H.stretch r ^ 2) r := by
    refine HasDerivAt.fun_sub ?_ (hasDerivAt_neckArea hS d r)
    simpa using (((hS.differentiable (by simp) r).hasDerivAt.pow 2).const_mul (max K 1))
  have h8 : MonotoneOn (fun r => max K 1 * H.stretch r ^ 2 - neckArea H.stretch d r)
      (Ici (d + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (h7 x).continuousAt.continuousWithinAt)
      (fun x _ => (h7 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(h7 x).deriv, H.deriv_stretch x (le_of_lt hx)]
    have h9 := (neckFade_mem_Icc d x).2
    have h10 : 1 ≤ max K 1 := le_max_right _ _
    nlinarith [sq_nonneg (H.stretch x)]
  have h9 := h8 self_mem_Ici h2.le h2.le
  have h10 := (h1 (d + 1) (by linarith) le_rfl).2.2
  rw [abs_of_nonneg (h6 _ (by linarith))] at h10
  rw [abs_of_nonneg (h6 r hr)]
  simp only at h9
  linarith

/-- **The stretch of a handle** and its derivatives are comparable. -/
theorem Handle.exists_jetLE_stretch (hd : 3 ≤ d) (H : Handle w d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ × ℝ, 0 ≤ y.2 → |deriv H.stretch y.2| ≤ K * H.stretch y.2 ∧
      JetLE (K * H.stretch y.2) (fun y : ℝ × ℝ => H.stretch y.2) y ∧
      JetLE (K / H.stretch y.2) (fun y : ℝ × ℝ => (H.stretch y.2)⁻¹) y ∧
      JetLE (K * H.stretch y.2 ^ 2) (fun y : ℝ × ℝ => neckArea H.stretch d y.2) y := by
  obtain ⟨K, hK1, hK⟩ := H.exists_deriv_stretch_le (by linarith)
  obtain ⟨B, hB1, -, hB⟩ := exists_jetLE_neckFade
  have hS := H.contDiff_stretch
  have hS1 : ContDiff ℝ ∞ (deriv H.stretch) := (contDiff_infty_iff_deriv.1 hS).2
  have h0 (r : ℝ) : H.stretch r ≠ 0 := (H.stretch_pos r).ne'
  have e1 : deriv (fun r => (H.stretch r)⁻¹) = fun r => -deriv H.stretch r / H.stretch r ^ 2 :=
    funext fun r => ((hS.differentiable (by simp) r).hasDerivAt.fun_inv (h0 r)).deriv
  have e2 (r : ℝ) := ((hS1.differentiable (by simp) r).hasDerivAt.fun_neg.fun_div
    ((hS.differentiable (by simp) r).hasDerivAt.fun_pow 2) (pow_ne_zero 2 (h0 r))).deriv
  have e3 : deriv (neckArea H.stretch d) = fun r => neckFade d r * H.stretch r ^ 2 :=
    funext fun r => (hasDerivAt_neckArea hS d r).deriv
  have e4 (r : ℝ) := (((contDiff_neckFade d).differentiable (by simp) r).hasDerivAt.fun_mul
    ((hS.differentiable (by simp) r).hasDerivAt.fun_pow 2)).deriv
  have hi : ContDiff ℝ ∞ fun r => (H.stretch r)⁻¹ := hS.inv h0
  refine ⟨2 * K ^ 2 + 3 * K + B, by nlinarith, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK y.2 hy
  have h4 := H.stretch_pos y.2
  have h5 : K ≤ 2 * K ^ 2 + 3 * K + B := by nlinarith
  have h6 {a : ℝ} (h : |a| ≤ K * H.stretch y.2) :
      |a| ≤ (2 * K ^ 2 + 3 * K + B) * H.stretch y.2 := h.trans (by gcongr)
  refine ⟨h6 h1, JetLE.comp_snd hS.contDiffAt (h6 ?_) (h6 h1) (h6 h2),
    JetLE.comp_snd hi.contDiffAt ?_ ?_ ?_,
    JetLE.comp_snd (contDiff_neckArea hS d).contDiffAt (h3.trans (by gcongr)) ?_ ?_⟩
  · rw [abs_of_pos h4]
    exact le_mul_of_one_le_left h4.le hK1
  · rw [abs_inv, abs_of_pos h4, ← one_div]
    gcongr
    linarith
  · rw [e1, abs_div, abs_neg, abs_of_pos (pow_pos h4 2)]
    calc _ ≤ K * H.stretch y.2 / H.stretch y.2 ^ 2 := by gcongr
      _ = K / H.stretch y.2 := by field_simp
      _ ≤ _ := by gcongr
  · rw [e1, e2, abs_div, abs_of_pos (pow_pos (pow_pos h4 2) 2)]
    have h7 : |-deriv (deriv H.stretch) y.2 * H.stretch y.2 ^ 2 - -deriv H.stretch y.2 *
        ((2 : ℕ) * H.stretch y.2 ^ (2 - 1) * deriv H.stretch y.2)| ≤
          K * H.stretch y.2 * H.stretch y.2 ^ 2 +
            K * H.stretch y.2 * (2 * H.stretch y.2 * (K * H.stretch y.2)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (pow_pos h4 2)]
      norm_num
      rw [abs_of_pos h4]
      gcongr
    calc _ ≤ (K * H.stretch y.2 * H.stretch y.2 ^ 2 +
            K * H.stretch y.2 * (2 * H.stretch y.2 * (K * H.stretch y.2))) /
              (H.stretch y.2 ^ 2) ^ 2 := by gcongr
      _ = (K + 2 * K ^ 2) / H.stretch y.2 := by
          field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) h4.le
  · rw [e3, abs_mul, abs_of_pos (pow_pos h4 2), abs_of_nonneg (neckFade_mem_Icc d _).1]
    gcongr
    have := (neckFade_mem_Icc d y.2).2
    linarith
  · rw [e3, e4]
    have h7 : |deriv (neckFade d) y.2| ≤ B :=
      ((hB d hd y).2.abs_le).trans (div_le_self (by linarith) (by linarith))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos h4 2),
      abs_of_nonneg (neckFade_mem_Icc d _).1]
    norm_num
    rw [abs_of_pos h4]
    calc _ ≤ B * H.stretch y.2 ^ 2 + 1 * (2 * H.stretch y.2 * (K * H.stretch y.2)) := by
          gcongr
          exact (neckFade_mem_Icc d _).2
      _ ≤ _ := by nlinarith [sq_nonneg (H.stretch y.2), sq_nonneg K]

end SeibergWitten.HeegaardPlug
