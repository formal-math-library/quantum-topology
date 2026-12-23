/-
Dirichlet integrals over annuli in logarithmic polar coordinates.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.NeckChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Annuli and rectangles

Logarithmic polar coordinates are conformal, so the Dirichlet integral of a map over the image of
a rectangle is at most four times that of the composed map over the rectangle; the boundary of
the rectangle goes to a null set.

## Main results

* `Symplectic.GromovCompactness.exists_polarMap_mem_timeRect`: an annulus lies in the image.
* `Symplectic.GromovCompactness.setLIntegral_sq_norm_fderiv_le_rect`: the comparison.
-/

open Set Metric Filter MeasureTheory
open scoped Topology Real ENNReal
open FloerAnalysis

namespace Symplectic.GromovCompactness

variable {z₀ : ℝ × ℝ} {κ θ₀ a b : ℝ}

/-- The Jacobian of logarithmic polar coordinates is the square of the speed. -/
theorem det_fderiv_polarMap (p : ℝ × ℝ) :
    (fderiv ℝ (polarMap z₀ κ θ₀) p).det = (κ * Real.exp (-κ * p.2)) ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousLinearMap.coe_coe, fderiv_polarMap_fst, fderiv_polarMap_snd,
    polarVelocity]
  linear_combination (κ * Real.exp (-κ * p.2)) ^ 2 * Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)

/-- The square of the norm of a linear map, times the Jacobian, is at most four times the sum of
the squares of its values on the two coordinate velocities. -/
theorem sq_norm_mul_det_polarMap_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hκ : κ ≠ 0) (D : ℝ × ℝ →L[ℝ] W) (p : ℝ × ℝ) :
    ‖D‖ ^ 2 * (κ * Real.exp (-κ * p.2)) ^ 2 ≤
      4 * (‖D (fderiv ℝ (polarMap z₀ κ θ₀) p (1, 0))‖ ^ 2 +
        ‖D (fderiv ℝ (polarMap z₀ κ θ₀) p (0, 1))‖ ^ 2) := by
  rw [fderiv_polarMap_fst, fderiv_polarMap_snd]
  set m := (polarVelocity κ θ₀ p).1 with hm
  set n := (polarVelocity κ θ₀ p).2 with hn
  set ρ := |κ * Real.exp (-κ * p.2)| with hρ
  have hρ0 : 0 < ρ := abs_pos.2 (mul_ne_zero hκ (Real.exp_pos _).ne')
  have hmn : m ^ 2 + n ^ 2 = ρ ^ 2 := by
    simp only [hm, hn, hρ, polarVelocity, sq_abs]
    linear_combination (κ * Real.exp (-κ * p.2)) ^ 2 * Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)
  set A := ‖D (m, n)‖
  set B := ‖D (-n, m)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hmn' : (|m| + |n|) ^ 2 ≤ 2 * ρ ^ 2 := by
    nlinarith [sq_abs m, sq_abs n, sq_nonneg (|m| - |n|)]
  have hbound : ‖D‖ * ρ ^ 2 ≤ (|m| + |n|) * (A + B) := by
    rw [← le_div_iff₀ (pow_pos hρ0 2)]
    refine D.opNorm_le_bound (by positivity) fun x => ?_
    have hdec : ρ ^ 2 • x = (x.1 * m + x.2 * n) • (m, n) + (x.2 * m - x.1 * n) • (-n, m) := by
      rw [← hmn]
      ext <;> simp <;> ring
    have h := congrArg (fun y => ‖D y‖) hdec
    simp only [map_add, map_smul, norm_smul, Real.norm_eq_abs, abs_pow, hρ, abs_abs] at h
    rw [← hρ, show |κ * Real.exp (-κ * p.2)| ^ 2 = ρ ^ 2 from rfl] at h
    have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
    have h2 : |x.2| ≤ ‖x‖ := norm_snd_le x
    have h3 : |x.1 * m + x.2 * n| ≤ ‖x‖ * (|m| + |n|) := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, mul_add]; gcongr)
    have h4 : |x.2 * m - x.1 * n| ≤ ‖x‖ * (|m| + |n|) := (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, mul_add]; gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ0 2), mul_comm ‖D x‖, h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |x.1 * m + x.2 * n| * A + |x.2 * m - x.1 * n| * B
        ≤ ‖x‖ * (|m| + |n|) * A + ‖x‖ * (|m| + |n|) * B :=
          add_le_add (mul_le_mul_of_nonneg_right h3 hA) (mul_le_mul_of_nonneg_right h4 hB)
      _ = (|m| + |n|) * (A + B) * ‖x‖ := by ring
  have hsq := pow_le_pow_left₀ (by positivity) hbound 2
  have hkey : (|m| + |n|) ^ 2 * (A + B) ^ 2 ≤ ρ ^ 2 * (4 * (A ^ 2 + B ^ 2)) :=
    calc (|m| + |n|) ^ 2 * (A + B) ^ 2 ≤ 2 * ρ ^ 2 * (2 * (A ^ 2 + B ^ 2)) := by
          refine mul_le_mul hmn' ?_ (sq_nonneg _) (by positivity)
          nlinarith [sq_nonneg (A - B)]
      _ = ρ ^ 2 * (4 * (A ^ 2 + B ^ 2)) := by ring
  rw [show (κ * Real.exp (-κ * p.2)) ^ 2 = ρ ^ 2 from (sq_abs _).symm]
  refine le_of_mul_le_mul_left ?_ (pow_pos hρ0 2)
  calc ρ ^ 2 * (‖D‖ ^ 2 * ρ ^ 2) = (‖D‖ * ρ ^ 2) ^ 2 := by ring
    _ ≤ ((|m| + |n|) * (A + B)) ^ 2 := hsq
    _ = (|m| + |n|) ^ 2 * (A + B) ^ 2 := mul_pow _ _ _
    _ ≤ ρ ^ 2 * (4 * (A ^ 2 + B ^ 2)) := hkey

/-- The coordinates are injective inside their sector when it is at most a full turn. -/
theorem injOn_polarMap (hκ : 0 < κ) (hκ' : κ ≤ 2 * π) :
    InjOn (polarMap z₀ κ θ₀) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  rintro p ⟨hp, -⟩ q ⟨hq, -⟩ h
  simp only [polarMap, Prod.ext_iff, add_right_inj] at h
  obtain ⟨h1, h2⟩ := h
  have he : Real.exp (-κ * p.2) = Real.exp (-κ * q.2) := by
    have := Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)
    have := Real.sin_sq_add_cos_sq (κ * q.1 + θ₀)
    refine (sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).1 ?_
    linear_combination (Real.exp (-κ * p.2) * Real.cos (κ * p.1 + θ₀) +
      Real.exp (-κ * q.2) * Real.cos (κ * q.1 + θ₀)) * h1 +
      (Real.exp (-κ * p.2) * Real.sin (κ * p.1 + θ₀) +
      Real.exp (-κ * q.2) * Real.sin (κ * q.1 + θ₀)) * h2 -
      Real.exp (-κ * p.2) ^ 2 * Real.sin_sq_add_cos_sq (κ * p.1 + θ₀) +
      Real.exp (-κ * q.2) ^ 2 * Real.sin_sq_add_cos_sq (κ * q.1 + θ₀)
  rw [he] at h1 h2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ (Real.exp_pos _).ne' h1)
      (mul_left_cancel₀ (Real.exp_pos _).ne' h2))
  have hab : |κ * p.1 + θ₀ - (κ * q.1 + θ₀)| < 2 * π := by
    rw [show κ * p.1 + θ₀ - (κ * q.1 + θ₀) = κ * (p.1 - q.1) by ring, abs_mul, abs_of_pos hκ]
    calc κ * |p.1 - q.1| < κ * 1 := mul_lt_mul_of_pos_left
          (abs_lt.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩) hκ
      _ ≤ 2 * π := by linarith
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have hk0 : k = 0 := by
    have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk0, Int.cast_zero, mul_zero] at hk
  refine Prod.ext (mul_left_cancel₀ hκ.ne' (by linarith)) (mul_left_cancel₀ hκ.ne' ?_)
  linarith [Real.exp_injective he]

/-- A point of the sector at a distance well between two radii comes from the rectangle of the
corresponding times. -/
theorem exists_polarMap_mem_timeRect {p : ℝ × ℝ} {w : ℝ × ℝ} (hκ : 0 < κ)
    (hp : p.1 ∈ Icc (0 : ℝ) 1) (hw : polarMap z₀ κ θ₀ p = w)
    (hb : Real.exp (-κ * b) ≤ dist w z₀) (ha : 2 * dist w z₀ ≤ Real.exp (-κ * a)) :
    p ∈ timeRect a b := by
  obtain ⟨h1, h2⟩ := dist_polarMap (z₀ := z₀) (κ := κ) (θ₀ := θ₀) (p := p)
  rw [hw] at h1 h2
  have hle : Real.exp (-κ * b) ≤ Real.exp (-κ * p.2) := hb.trans h1
  have hge : Real.exp (-κ * p.2) ≤ Real.exp (-κ * a) := by linarith
  rw [Real.exp_le_exp] at hle hge
  exact ⟨hp, le_of_mul_le_mul_left (by linarith) hκ, le_of_mul_le_mul_left (by linarith) hκ⟩

/-- **The comparison.**  The Dirichlet integral over a part of the image of a rectangle is at most
four times that of the composed map over the rectangle. -/
theorem setLIntegral_sq_norm_fderiv_le_rect {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} (hκ : 0 < κ) (hκ' : κ ≤ 2 * π) {α β : ℝ} (haα : a ≤ α) (hαβ : α ≤ β)
    (hβb : β ≤ b) (hf : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo α β, DifferentiableAt ℝ f (polarMap z₀ κ θ₀ p))
    (hc : ContinuousOn (rectGradSq (f ∘ polarMap z₀ κ θ₀) a b) (timeRect a b))
    {T : Set (ℝ × ℝ)} (hT : T ⊆ polarMap z₀ κ θ₀ '' timeRect α β) :
    ∫⁻ w in T, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) ≤
      ENNReal.ofReal
        (4 * ∫ t in α..β, ∫ s in (0 : ℝ)..1, rectGradSq (f ∘ polarMap z₀ κ θ₀) a b (s, t)) := by
  set Φ := polarMap z₀ κ θ₀ with hΦ
  set g := rectGradSq (f ∘ Φ) a b with hg
  set Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo α β with hQ
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hΦd : Differentiable ℝ Φ := (contDiff_polarMap (n := 1)).differentiable one_ne_zero
  have hsub : Q ⊆ timeRect α β := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hsub' : timeRect α β ⊆ timeRect a b := prod_mono Subset.rfl (Icc_subset_Icc haα hβb)
  have hmeas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  -- the boundary of the rectangle goes to a null set
  have hnull : volume (Φ '' (timeRect α β \ Q)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΦd.differentiableOn ?_
    have hae : (Q : Set (ℝ × ℝ)) =ᵐ[volume] (timeRect α β : Set (ℝ × ℝ)) := by
      rw [hQ, timeRect, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    exact ae_le_set.1 hae.symm.le
  have hTQ : (Φ '' timeRect α β : Set (ℝ × ℝ)) ≤ᵐ[volume] (Φ '' Q : Set (ℝ × ℝ)) :=
    ae_le_set.2 (measure_mono_null (t := Φ '' (timeRect α β \ Q)) (by
      rintro w ⟨⟨p, hp, rfl⟩, hw⟩
      exact ⟨p, ⟨hp, fun h => hw ⟨p, h, rfl⟩⟩, rfl⟩) hnull)
  calc ∫⁻ w in T, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)
      ≤ ∫⁻ w in Φ '' Q, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) :=
        (lintegral_mono_set hT).trans (lintegral_mono' (Measure.restrict_mono' hTQ le_rfl) le_rfl)
    _ = ∫⁻ p in Q, ENNReal.ofReal |(fderiv ℝ Φ p).det| *
          ENNReal.ofReal (‖fderiv ℝ f (Φ p)‖ ^ 2) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
          (fun p _ => (hΦd p).hasFDerivAt.hasFDerivWithinAt)
          ((injOn_polarMap hκ hκ').mono (prod_mono Subset.rfl (subset_univ _))) _
    _ ≤ ∫⁻ p in Q, ENNReal.ofReal (4 * g p) := by
        refine setLIntegral_mono' hmeas fun p hp => ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _), det_fderiv_polarMap, abs_sq, mul_comm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd : ∀ d, rectDeriv (f ∘ Φ) a b d p = fderiv ℝ f (Φ p) (fderiv ℝ Φ p d) := fun d => by
          have hn : timeRect a b ∈ 𝓝 p := mem_of_superset
            ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp) (hsub.trans hsub')
          rw [rectDeriv, fderivWithin_of_mem_nhds hn, fderiv_comp p (hf p hp) (hΦd p)]
          rfl
        rw [hg, rectGradSq, hd, hd]
        exact sq_norm_mul_det_polarMap_le hκ.ne' _ p
    _ = ENNReal.ofReal (∫ p in Q, 4 * g p) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
        · exact ((hc.mono hsub').integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            hsub |>.const_mul 4
        · exact Filter.Eventually.of_forall fun p => by
            simp only [Pi.zero_apply, hg, rectGradSq]
            positivity
    _ = _ := by
        congr 1
        have hint : IntegrableOn g Q := ((hc.mono hsub').integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
        rw [integral_const_mul, ← integral_segment_swap hc haα hαβ hβb,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        congr 1
        rw [hQ, Measure.volume_eq_prod] at hint ⊢
        rw [setIntegral_prod _ hint]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo]

end Symplectic.GromovCompactness
