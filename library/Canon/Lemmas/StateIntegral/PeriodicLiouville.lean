import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Liouville

/-!
# A Liouville theorem for periodic functions on a strip

A holomorphic function on a horizontal strip which is invariant under a vertical translation shorter
than the width of the strip, and grows more slowly than the first non-constant exponential of that
period, is constant.

## Main results

* `StateIntegral.eqOn_strip_of_periodic_of_growth`
-/

open Filter Topology Complex Set Function
open scoped Real

noncomputable section

namespace StateIntegral

/-- A holomorphic function on the punctured plane of growth less than linear at infinity and at
the origin is constant. -/
theorem eq_of_punctured_sublinear {G : ℂ → ℂ} {K s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1)
    (hd : ∀ q : ℂ, q ≠ 0 → DifferentiableAt ℂ G q)
    (hbd : ∀ q : ℂ, q ≠ 0 → ‖G q‖ ≤ K * (‖q‖ ^ s + ‖q‖ ^ (-s))) :
    ∀ q q' : ℂ, q ≠ 0 → q' ≠ 0 → G q = G q' := by
  set P : ℂ → ℂ := fun q => q * G q with hP
  have hP0 : P 0 = 0 := zero_mul _
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hbd 1 one_ne_zero)
  have hPle : ∀ q : ℂ, q ≠ 0 → ‖P q‖ ≤ K * (‖q‖ ^ (1 + s) + ‖q‖ ^ (1 - s)) := fun q hq => by
    have h0 : 0 < ‖q‖ := norm_pos_iff.2 hq
    rw [hP, norm_mul, Real.rpow_add h0, Real.rpow_one, sub_eq_add_neg, Real.rpow_add h0,
      Real.rpow_one, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hbd q hq) h0.le
  have hcont : ContinuousAt P 0 := by
    rw [ContinuousAt, hP0]
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun q : ℂ => K * (‖q‖ ^ (1 + s) + ‖q‖ ^ (1 - s))) (fun q => ?_) ?_)
    · rcases eq_or_ne q 0 with rfl | hq
      · rw [hP0, norm_zero]; positivity
      · exact hPle q hq
    · have h : ContinuousAt (fun q : ℂ => K * (‖q‖ ^ (1 + s) + ‖q‖ ^ (1 - s))) 0 :=
        continuousAt_const.mul ((continuous_norm.continuousAt.rpow_const (Or.inr (by linarith))).add
          (continuous_norm.continuousAt.rpow_const (Or.inr (by linarith))))
      simpa [ContinuousAt, Real.zero_rpow (by linarith : 1 + s ≠ 0),
        Real.zero_rpow (by linarith : 1 - s ≠ 0)] using h
  have hPd : Differentiable ℂ P := fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall fun q hq => differentiableAt_id.mul (hd q hq))
        hcont).differentiableAt
    · exact differentiableAt_id.mul (hd q hq)
  set H : ℂ → ℂ := dslope P 0 with hH
  have hHd : Differentiable ℂ H := by
    have := (Complex.differentiableOn_dslope (f := P) (univ_mem : (univ : Set ℂ) ∈ 𝓝 0)).2
      hPd.differentiableOn
    rwa [differentiableOn_univ] at this
  have hHG : ∀ q : ℂ, q ≠ 0 → H q = G q := fun q hq => by
    rw [hH, dslope_of_ne _ hq, slope_def_field, hP0, sub_zero, sub_zero, hP,
      mul_div_cancel_left₀ _ hq]
  set J : ℂ → ℂ := dslope H 0
  have hJd : Differentiable ℂ J := by
    have := (Complex.differentiableOn_dslope (f := H) (univ_mem : (univ : Set ℂ) ∈ 𝓝 0)).2
      hHd.differentiableOn
    rwa [differentiableOn_univ] at this
  have hlim : Tendsto J (cocompact ℂ) (𝓝 0) := by
    have hn : Tendsto (fun q : ℂ => ‖q‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have he : ∀ᶠ q in cocompact ℂ, 1 ≤ ‖q‖ := hn.eventually_ge_atTop 1
    refine squeeze_zero_norm' (a := fun q : ℂ => (2 * K + ‖H 0‖) * ‖q‖ ^ (-(1 - s))) ?_ ?_
    · filter_upwards [he] with q hq
      have h0 : 0 < ‖q‖ := by linarith
      have hq0 : q ≠ 0 := norm_pos_iff.1 h0
      rw [show J q = (H q - H 0) / (q - 0) by
        rw [← slope_def_field]; exact dslope_of_ne _ hq0, sub_zero, norm_div,
        div_le_iff₀ h0, mul_assoc, ← Real.rpow_add_one h0.ne', show -(1 - s) + 1 = s by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul, hHG q hq0]
      refine add_le_add ((hbd q hq0).trans ?_)
        (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow hq hs0))
      rw [mul_comm 2 K, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      linarith [Real.rpow_le_rpow_of_exponent_le hq (by linarith : -s ≤ s)]
    · simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - s)).comp hn).const_mul
        (2 * K + ‖H 0‖)
  have hJ : J = Function.const ℂ 0 := hJd.eq_const_of_tendsto_cocompact hlim
  intro q q' hq hq'
  have key : ∀ q : ℂ, q ≠ 0 → G q = H 0 := fun q hq => by
    have h := congrFun hJ q
    rw [show J q = (H q - H 0) / (q - 0) by
      rw [← slope_def_field]; exact dslope_of_ne _ hq, Function.const_apply, div_eq_zero_iff,
      sub_eq_zero, sub_zero] at h
    rw [← hHG q hq]
    exact h.resolve_right hq
  rw [key q hq, key q' hq']

/-- An entire function with period `ib` of growth less than `exp (2π|Re w| / b)` is constant. -/
theorem eq_of_periodic_of_growth {F : ℂ → ℂ} {b τ K : ℝ} (hb : 0 < b) (hτ0 : 0 ≤ τ)
    (hτ : τ < 2 * π / b)
    (hd : Differentiable ℂ F) (hper : ∀ w, F (w + b * I) = F w)
    (hbd : ∀ w : ℂ, ‖F w‖ ≤ K * Real.exp (τ * |w.re|)) : ∀ w w' : ℂ, F w = F w' := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hbd 0)
  set f : ℂ → ℂ := fun z => F (I * z) with hf
  have hfper : Periodic f (b : ℂ) := fun z => by
    rw [hf]; simp only
    rw [mul_add, mul_comm I (b : ℂ)]
    exact hper _
  have key : ∀ z z' : ℂ, f z = f z' := fun z z' => by
    rw [← Periodic.eq_cuspFunction hb.ne' hfper z, ← Periodic.eq_cuspFunction hb.ne' hfper z']
    refine eq_of_punctured_sublinear (K := K) (s := τ * b / (2 * π)) (by positivity)
      (by rw [div_lt_one (by positivity)]; rwa [lt_div_iff₀ hb] at hτ) (fun q hq => ?_)
      (fun q hq => ?_) _ _ (Periodic.qParam_ne_zero _) (Periodic.qParam_ne_zero _)
    · rw [← Periodic.qParam_right_inv (h := b) hb.ne' hq]
      exact Periodic.differentiableAt_cuspFunction hb.ne' hfper
        ((hd _).comp _ (differentiableAt_id.const_mul I))
    · rw [Periodic.cuspFunction_eq_of_nonzero _ _ hq]
      refine (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have h0 : 0 < ‖q‖ := norm_pos_iff.2 hq
      have e : (I * Periodic.invQParam b q).re = b / (2 * π) * Real.log ‖q‖ := by
        rw [I_mul_re, Periodic.im_invQParam]; ring
      rw [e, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h0, abs_mul,
        abs_of_pos (by positivity : 0 < b / (2 * π))]
      rcases le_total 0 (Real.log ‖q‖) with h | h
      · rw [abs_of_nonneg h]
        refine le_add_of_le_of_nonneg (le_of_eq ?_) (Real.exp_pos _).le
        congr 1; ring
      · rw [abs_of_nonpos h]
        refine le_add_of_nonneg_of_le (Real.exp_pos _).le (le_of_eq ?_)
        congr 1; ring
  intro w w'
  have := key (-I * w) (-I * w')
  simpa [hf, ← mul_assoc] using this

/-- Periodicity propagates to all translations which stay in the strip. -/
theorem eq_sub_natCast_mul {f : ℂ → ℂ} {b lo hi : ℝ} (hb : 0 < b)
    (hper : ∀ w : ℂ, w.im < hi → lo < w.im - b → f (w - b * I) = f w) :
    ∀ (n : ℕ) (w : ℂ), w.im < hi → lo < w.im - n * b → f (w - n * b * I) = f w
  | 0, w, _, _ => by simp
  | n + 1, w, h1, h2 => by
    have h3 : w.im - ((n + 1 : ℕ) : ℝ) * b ≤ w.im - b := by push_cast; nlinarith [n.cast_nonneg (α := ℝ)]
    rw [show w - ((n + 1 : ℕ) : ℂ) * b * I = w - b * I - n * b * I by push_cast; ring,
      eq_sub_natCast_mul hb hper n (w - b * I) (by simp; linarith)
        (by simp; push_cast at h2; linarith), hper w h1 (lt_of_lt_of_le h2 h3)]

/-- A function on a strip with a vertical period shorter than the width and of slow growth is
constant there. -/
theorem eqOn_strip_of_periodic_of_growth {f : ℂ → ℂ} {b lo hi l τ : ℝ} (hb : 0 < b)
    (hl : lo < l) (hl' : l + b < hi) (hτ0 : 0 ≤ τ) (hτ : τ < 2 * π / b)
    (hd : ∀ w : ℂ, lo < w.im → w.im < hi → DifferentiableAt ℂ f w)
    (hper : ∀ w : ℂ, w.im < hi → lo < w.im - b → f (w - b * I) = f w)
    (hbd : ∃ K : ℝ, ∀ w : ℂ, l ≤ w.im → w.im ≤ l + b → ‖f w‖ ≤ K * Real.exp (τ * |w.re|)) :
    ∀ w w' : ℂ, lo < w.im → w.im < hi → lo < w'.im → w'.im < hi → f w = f w' := by
  obtain ⟨K, hK⟩ := hbd
  set n : ℂ → ℤ := fun w => ⌊(w.im - l) / b⌋
  set F : ℂ → ℂ := fun w => f (w - n w * b * I) with hF
  have him : ∀ (w : ℂ) (k : ℤ), (w - k * b * I).im = w.im - k * b := fun w k => by simp
  have hmem : ∀ w : ℂ, l ≤ w.im - n w * b ∧ w.im - n w * b < l + b := fun w => by
    have h1 := Int.floor_le ((w.im - l) / b)
    have h2 := Int.lt_floor_add_one ((w.im - l) / b)
    rw [le_div_iff₀ hb] at h1
    rw [div_lt_iff₀ hb] at h2
    exact ⟨by linarith, by linarith⟩
  have hFk : ∀ (w : ℂ) (k : ℤ), lo < w.im - k * b → w.im - k * b < hi →
      F w = f (w - k * b * I) := fun w k h1 h2 => by
    obtain ⟨hn1, hn2⟩ := hmem w
    rcases le_total (n w) k with h | h
    · obtain ⟨j, hj⟩ := Int.le.dest h
      have e := eq_sub_natCast_mul hb hper j (w - n w * b * I) (by rw [him]; linarith)
        (by rw [him]; rw [← hj] at h1; push_cast at h1; linarith)
      rw [hF, ← hj]
      simp only
      rw [← e]
      congr 1; push_cast; ring
    · obtain ⟨j, hj⟩ := Int.le.dest h
      have e := eq_sub_natCast_mul hb hper j (w - k * b * I) (by rw [him]; exact h2)
        (by rw [him]; rw [← hj] at hn1; push_cast at hn1; linarith)
      rw [hF, ← e]
      simp only
      congr 1; rw [← hj]; push_cast; ring
  have hFd : Differentiable ℂ F := fun w => by
    obtain ⟨hn1, hn2⟩ := hmem w
    have hev : ∀ᶠ v in 𝓝 w, F v = f (v - n w * b * I) := by
      have ho : IsOpen {v : ℂ | lo < v.im - n w * b ∧ v.im - n w * b < hi} :=
        IsOpen.and (isOpen_lt continuous_const (continuous_im.sub continuous_const))
          (isOpen_lt (continuous_im.sub continuous_const) continuous_const)
      filter_upwards [ho.mem_nhds ⟨by linarith, by linarith⟩] with v hv using hFk v _ hv.1 hv.2
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (hd _ (by rw [him]; linarith) (by rw [him]; linarith)).comp w
      (differentiableAt_id.sub_const _)
  have hFper : ∀ w, F (w + b * I) = F w := fun w => by
    obtain ⟨hn1, hn2⟩ := hmem w
    have him' : (w + b * I).im = w.im + b := by simp
    rw [hFk (w + b * I) (n w + 1) (by rw [him']; push_cast; linarith)
      (by rw [him']; push_cast; linarith), hF]
    simp only
    congr 1; push_cast; ring
  have hFbd : ∀ w : ℂ, ‖F w‖ ≤ K * Real.exp (τ * |w.re|) := fun w => by
    obtain ⟨hn1, hn2⟩ := hmem w
    refine (hK _ (by rw [him]; exact hn1) (by rw [him]; exact hn2.le)).trans ?_
    simp
  have hconst := eq_of_periodic_of_growth hb hτ0 hτ hFd hFper hFbd
  intro w w' h1 h2 h1' h2'
  have e : ∀ v : ℂ, lo < v.im → v.im < hi → F v = f v := fun v hv hv' => by
    simpa using hFk v 0 (by simpa using hv) (by simpa using hv')
  rw [← e w h1 h2, ← e w' h1' h2', hconst]

end StateIntegral
