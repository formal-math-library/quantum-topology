/-
Functions that are real on a line are continued behind it by real functions.
-/
import Canon.Lemmas.Calculus.SmoothTransition
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Real continuations

## Main results

* `SeibergWitten.DiscSurface.exists_real_extension`: a function on the right of a line that is real
  on the line is changed near the line and continued behind it by a real function. The new function
  and its derivatives are bounded near and behind the line, however near the change is to it.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- A smooth function with values at least `1 / 4` that is the identity from `1 / 2` on. -/
private theorem exists_smooth_max : ∃ c : ℝ, 0 ≤ c ∧ (∀ x, |deriv Real.smoothTransition x| ≤ c) ∧
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y, 1 / 2 ≤ y → φ y = y) ∧
      (∀ y, 1 / 4 ≤ φ y ∧ φ y ≤ max (1 / 4) y) ∧ ∀ y, |deriv φ y| ≤ 1 + c := by
  obtain ⟨c, hc⟩ := Real.smoothTransition.exists_norm_iteratedFDeriv_le 1
  have hc' (x : ℝ) : |deriv Real.smoothTransition x| ≤ c := by
    have := hc x
    rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at this
  let φ (y : ℝ) : ℝ := 1 / 4 + (y - 1 / 4) * Real.smoothTransition (4 * y - 1)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hφ1 (y : ℝ) (hy : 1 / 2 ≤ y) : φ y = y := by
    simp only [φ, Real.smoothTransition.one_of_one_le (x := 4 * y - 1) (by linarith)]
    ring
  have hφ0 (y : ℝ) : 1 / 4 ≤ φ y ∧ φ y ≤ max (1 / 4) y := by
    rcases le_or_gt y (1 / 4) with hy | hy
    · simp only [φ, Real.smoothTransition.zero_of_nonpos (x := 4 * y - 1) (by linarith)]
      simp
    · have h1 := Real.smoothTransition.nonneg (4 * y - 1)
      have h2 := Real.smoothTransition.le_one (4 * y - 1)
      have h3 : 0 ≤ y - 1 / 4 := by linarith
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg h3 h1)
      · refine le_trans ?_ (le_max_right _ _)
        have := mul_le_mul_of_nonneg_left h2 h3
        simp only [φ]
        linarith
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc' 0)
  refine ⟨c, hc0, hc', φ, hφ, hφ1, hφ0, fun y => ?_⟩
  rcases lt_or_ge (1 / 2) y with hy | hy
  · have h1 : deriv φ y = 1 := (Filter.EventuallyEq.deriv_eq (f := fun y => y)
      ((eventually_gt_nhds hy).mono fun z hz => hφ1 z hz.le)).trans (deriv_id y)
    rw [h1, abs_one]
    linarith
  rcases lt_or_ge y (1 / 4) with hy' | hy'
  · have h1 : deriv φ y = 0 := (Filter.EventuallyEq.deriv_eq (f := fun _ => 1 / 4)
      ((eventually_lt_nhds hy').mono fun z hz => le_antisymm
        ((hφ0 z).2.trans_eq (max_eq_left hz.le)) (hφ0 z).1)).trans (deriv_const y _)
    rw [h1, abs_zero]
    linarith
  have h1 : HasDerivAt φ (1 * Real.smoothTransition (4 * y - 1) +
      (y - 1 / 4) * (deriv Real.smoothTransition (4 * y - 1) * (4 * 1))) y :=
    (((hasDerivAt_id y).sub_const _).mul (((Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero _).hasDerivAt.comp y (((hasDerivAt_id y).const_mul 4).sub_const 1))).const_add _
  rw [h1.deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [one_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have h2 : (y - 1 / 4) * (deriv Real.smoothTransition (4 * y - 1) * (4 * 1)) =
        (4 * y - 1) * deriv Real.smoothTransition (4 * y - 1) := by ring
    rw [h2, abs_mul]
    calc _ ≤ 1 * c := by
          gcongr
          · rw [abs_le]
            constructor <;> linarith
          · exact hc' _
      _ = c := one_mul c

/-- A function that is real on the line `re z = 0` is continued behind it by a real function. -/
theorem exists_real_extension {ℓ : ℝ} (hℓ : 0 < ℓ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) : ∃ C s₀ : ℝ, 0 < s₀ ∧
    ∀ {s t : ℝ} {T : Set ℝ} {G : ℂ → ℂ}, 0 < s → s ≤ s₀ → t ∈ Icc 0 s →
      ContDiffOn ℝ ∞ G {z | z.re ∈ Ioo 0 (2 * ℓ)} →
      (∀ z : ℂ, z.re ∈ Ioo 0 (2 * ℓ) → ‖G z‖ ≤ C₀ ∧ ‖fderiv ℝ G z‖ ≤ C₀ ∧
        |(G z).im| ≤ C₀ * z.re ∧ (G z ≠ 0 → z.im ∈ T)) →
      ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H {z | z.re < ℓ} ∧
        (∀ z : ℂ, s ≤ z.re → z.re < ℓ → H z = G (z + t)) ∧
        ∀ z : ℂ, z.re < ℓ → (H z ≠ 0 → z.im ∈ T) ∧ (z.re < 0 → (H z).im = 0) ∧
          (z.re < s → ‖H z‖ ≤ C ∧ ‖fderiv ℝ H z‖ ≤ C) := by
  obtain ⟨c, hc0, hc', φ, hφ, hφ1, hφ0, hφ'⟩ := exists_smooth_max
  refine ⟨10 * (C₀ + 1) * (c + 2), ℓ / 2, by positivity, ?_⟩
  intro s t T G hs hs₀ ht hG hG'
  let ψ (x : ℝ) : ℝ := s * φ (x / s) + t
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_const.mul (hφ.comp (contDiff_id.div_const s))).add
    contDiff_const
  have hψ1 (x : ℝ) (hx : s / 2 ≤ x) : ψ x = x + t := by
    simp only [ψ, hφ1 (x / s) (by rw [le_div_iff₀ hs]; linarith), mul_div_cancel₀ x hs.ne']
  have hψ0 (x : ℝ) : 0 < ψ x ∧ ψ x ≤ max (s / 4) x + t := by
    have h1 := mul_le_mul_of_nonneg_left (hφ0 (x / s)).1 hs.le
    have h2 := mul_le_mul_of_nonneg_left (hφ0 (x / s)).2 hs.le
    rw [mul_max_of_nonneg _ _ hs.le, mul_div_cancel₀ x hs.ne', mul_one_div] at h2
    exact ⟨by linarith [ht.1], by linarith⟩
  have hψ' (x : ℝ) : |deriv ψ x| ≤ 1 + c := by
    have h1 : HasDerivAt ψ (s * (deriv φ (x / s) * (1 / s))) x :=
      (((hφ.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const s)).const_mul
        s).add_const t
    rw [h1.deriv, show s * (deriv φ (x / s) * (1 / s)) = deriv φ (x / s) by field_simp]
    exact hφ' _
  let θ (x : ℝ) : ℝ := Real.smoothTransition (2 * x / s - 1)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const s).sub contDiff_const)
  have hθ' (x : ℝ) : |deriv θ x| ≤ 2 * c / s := by
    have h1 : HasDerivAt θ (deriv Real.smoothTransition (2 * x / s - 1) * (2 * 1 / s)) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
        ((((hasDerivAt_id x).const_mul 2).div_const s).sub_const 1)
    rw [h1.deriv, abs_mul, abs_of_pos (by positivity : 0 < 2 * 1 / s)]
    calc _ ≤ c * (2 * 1 / s) := by gcongr; exact hc' _
      _ = 2 * c / s := by ring
  let Ψ (z : ℂ) : ℂ := ψ z.re + z.im * I
  have hΨr (z : ℂ) : (Ψ z).re = ψ z.re := by simp [Ψ]
  have hΨi (z : ℂ) : (Ψ z).im = z.im := by simp [Ψ]
  have hΨ (z : ℂ) : HasFDerivAt Ψ (ofRealCLM ∘L (deriv ψ z.re • reCLM) + imCLM.smulRight I) z := by
    exact (ofRealCLM.hasFDerivAt.comp z ((hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
      z reCLM.hasFDerivAt)).add ((imCLM.smulRight I).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun y => (real_smul ..).symm))
  have hΨm (z : ℂ) (hz : z.re < ℓ) : (Ψ z).re ∈ Ioo 0 (2 * ℓ) := by
    rw [hΨr]
    refine ⟨(hψ0 _).1, (hψ0 _).2.trans_lt ?_⟩
    have h1 : max (s / 4) z.re < ℓ := max_lt (by linarith) hz
    linarith [ht.2]
  have hO : IsOpen {z : ℂ | z.re ∈ Ioo 0 (2 * ℓ)} := isOpen_Ioo.preimage continuous_re
  have hΨc : ContDiff ℝ ∞ Ψ := (ofRealCLM.contDiff.comp (hψ.comp reCLM.contDiff)).add
    ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const)
  have hGΨ : ContDiffOn ℝ ∞ (G ∘ Ψ) {z | z.re < ℓ} := hG.comp hΨc.contDiffOn fun z hz => hΨm z hz
  let H (z : ℂ) : ℂ := ((G (Ψ z)).re : ℂ) + (θ z.re * (G (Ψ z)).im : ℝ) * I
  refine ⟨H, ?_, fun z hz hz' => ?_, fun z hz => ⟨fun h => ?_, fun hz' => ?_, fun hz' => ⟨?_, ?_⟩⟩⟩
  · exact (ofRealCLM.contDiff.comp_contDiffOn (reCLM.contDiff.comp_contDiffOn hGΨ)).add
      ((ofRealCLM.contDiff.comp_contDiffOn ((hθ.comp reCLM.contDiff).contDiffOn.mul
        (imCLM.contDiff.comp_contDiffOn hGΨ))).mul contDiffOn_const)
  · have h1 : Ψ z = z + t := by
      apply Complex.ext
      · rw [hΨr, hψ1 _ (by linarith)]
        simp
      · rw [hΨi]
        simp
    have h2 : θ z.re = 1 := Real.smoothTransition.one_of_one_le (by
      have : 2 ≤ 2 * z.re / s := by rw [le_div_iff₀ hs]; linarith
      linarith)
    simp only [H, h1, h2, one_mul, re_add_im]
  · have h1 := (hG' (Ψ z) (hΨm z hz)).2.2.2
    rw [hΨi] at h1
    refine h1 fun h2 => h ?_
    simp [H, h2]
  · have h2 : θ z.re = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : 2 * z.re / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
      linarith)
    simp [H, h2]
  · obtain ⟨h1, -⟩ := hG' (Ψ z) (hΨm z hz)
    have h2 : ‖H z‖ ≤ ‖G (Ψ z)‖ + ‖G (Ψ z)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_real]
        exact abs_re_le_norm _
      · rw [norm_mul, norm_I, mul_one, norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
          (abs_im_le_norm _)
    nlinarith
  · obtain ⟨-, h1, h2, -⟩ := hG' (Ψ z) (hΨm z hz)
    have h3 := ((hG.contDiffAt (hO.mem_nhds (hΨm z hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z (hΨ z)
    have h4 : HasFDerivAt H _ z := (ofRealCLM.hasFDerivAt.comp z (reCLM.hasFDerivAt.comp z h3)).add
      ((ofRealCLM.hasFDerivAt.comp z (((hθ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
        z reCLM.hasFDerivAt).mul (imCLM.hasFDerivAt.comp z h3))).mul_const I)
    rw [h4.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set u := fderiv ℝ G (Ψ z) ((ofRealCLM ∘L (deriv ψ z.re • reCLM) + imCLM.smulRight I) v)
    have h5 : ‖u‖ ≤ C₀ * ((c + 2) * ‖v‖) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _) hC₀)
      have h6 : (ofRealCLM ∘L (deriv ψ z.re • reCLM) + imCLM.smulRight I) v =
          (deriv ψ z.re * v.re : ℝ) + v.im * I := rfl
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h7 := mul_le_mul (hψ' z.re) (abs_re_le_norm v) (abs_nonneg _) (by linarith)
      linarith [abs_im_le_norm v]
    have h6 : |(G (Ψ z)).im * (deriv θ z.re * v.re)| ≤ 4 * c * C₀ * ‖v‖ := by
      have h7 : |(G (Ψ z)).im| ≤ C₀ * (2 * s) := by
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
        rw [hΨr]
        have h8 : max (s / 4) z.re ≤ s := max_le (by linarith) hz'.le
        linarith [(hψ0 z.re).2, ht.2]
      rw [abs_mul, abs_mul]
      calc _ ≤ C₀ * (2 * s) * (2 * c / s * ‖v‖) := by
            gcongr
            · exact hθ' _
            · exact abs_re_le_norm v
        _ = _ := by field_simp; ring
    change ‖(u.re : ℂ) + I * ((θ z.re * u.im + (G (Ψ z)).im * (deriv θ z.re * v.re) : ℝ) : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h7 : |θ z.re * u.im| ≤ ‖u‖ := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
        (abs_im_le_norm _)
    have h8 := abs_add_le (θ z.re * u.im) ((G (Ψ z)).im * (deriv θ z.re * v.re))
    have h9 := abs_re_le_norm u
    have h10 : 0 ≤ ‖v‖ := norm_nonneg v
    have h11 : 2 * (C₀ * ((c + 2) * ‖v‖)) + 4 * c * C₀ * ‖v‖ ≤ 10 * (C₀ + 1) * (c + 2) * ‖v‖ := by
      nlinarith [mul_nonneg hC₀ h10, mul_nonneg hc0 h10, mul_nonneg (mul_nonneg hC₀ hc0) h10]
    linarith

end SeibergWitten.DiscSurface
