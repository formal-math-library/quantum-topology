/-
Continuous paths of unit quaternions as smooth paths times exponentials.
-/
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.SU2Rep.SU2
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Values on the cuts

A continuous path in `SU(2)` is a continuous path of unit quaternions, and a continuous path of
unit quaternions which is `1` at time `1` is the product of a smooth such path and the
exponential of a small continuous imaginary correction: the normalised smooth approximation and
the logarithm of the quotient.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_unitValues`
* `FarTopology.InstantonClosed.Casson.exists_cutValues`
-/

open Matrix Set
open scoped Quaternion ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- A continuous path in `SU(2)` is the matrix of a continuous path of unit quaternions. -/
theorem exists_unitValues {a : ℝ → specialUnitaryGroup (Fin 2) ℂ} (ha : Continuous a) :
    ∃ q : ℝ → ℍ[ℝ], Continuous q ∧ (∀ t, ‖q t‖ = 1) ∧
      ∀ t, Quaternion.toMatrix (q t) = (a t).1 := by
  have he : ∀ p r : Fin 2, Continuous fun t => (a t).1 p r := fun p r =>
    (continuous_subtype_val.comp ha).matrix_elem p r
  let Q : ℝ → ℍ[ℝ] := fun t =>
    ⟨((a t).1 0 0).re, ((a t).1 0 0).im, ((a t).1 0 1).re, ((a t).1 0 1).im⟩
  refine ⟨Q, ?_, fun t => ?_, fun t => ?_⟩
  · refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp (g := _)
      (f := fun t => WithLp.toLp 2
        ![((a t).1 0 0).re, ((a t).1 0 0).im, ((a t).1 0 1).re, ((a t).1 0 1).im]) ?_ |>.congr
      fun t => ?_
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k
      exacts [Complex.continuous_re.comp (he 0 0), Complex.continuous_im.comp (he 0 0),
        Complex.continuous_re.comp (he 0 1), Complex.continuous_im.comp (he 0 1)]
    · rfl
  · obtain ⟨-, -, hn⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff (a t).1).1 (a t).2
    have hn' : Complex.normSq ((a t).1 0 0) + Complex.normSq ((a t).1 0 1) = 1 := by
      exact_mod_cast hn
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Complex.normSq_apply] at hn'
    linear_combination hn'
  · obtain ⟨h11, h10, -⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff (a t).1).1 (a t).2
    rw [Quaternion.toMatrix_apply (Q t)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, h11, h10, Complex.ext_iff]

/-- A continuous path of unit quaternions which is `1` at time `1` is a smooth such path times
the exponential of a continuous imaginary path of norm less than `1` vanishing at time `1`. -/
theorem exists_cutValues {q : ℝ → ℍ[ℝ]} (hq : Continuous q) (hn : ∀ t, ‖q t‖ = 1)
    (h1 : q 1 = 1) :
    ∃ (a X : ℝ → ℍ[ℝ]), ContDiff ℝ ∞ a ∧ (∀ t, ‖a t‖ = 1) ∧ a 1 = 1 ∧ Continuous X ∧
      X 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖X t‖ < 1 ∧ a t * NormedSpace.exp (X t).im = q t := by
  obtain ⟨g, hg, hgq, -⟩ := hq.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => 1 / 10)
    continuous_const fun _ => by norm_num
  set f := fun t => g t + (1 - g 1)
  have hf : ContDiff ℝ ∞ f := hg.add contDiff_const
  have hclose : ∀ t, ‖f t - q t‖ ≤ 1 / 5 := fun t => by
    have h := hgq t
    have h' := hgq 1
    rw [dist_eq_norm] at h h'
    rw [show f t - q t = (g t - q t) - (g 1 - q 1) by simp [f, h1]; abel]
    linarith [norm_sub_le (g t - q t) (g 1 - q 1)]
  have hfn : ∀ t, 4 / 5 ≤ ‖f t‖ := fun t => by
    have := norm_sub_norm_le (q t) (f t)
    rw [hn, norm_sub_rev] at this
    linarith [hclose t]
  have hf0 : ∀ t, f t ≠ 0 := fun t h => by
    have := hfn t
    rw [h, norm_zero] at this
    norm_num at this
  set a := fun t => ‖f t‖⁻¹ • f t with ha
  have han : ∀ t, ‖a t‖ = 1 := fun t => by
    rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 t))]
  have had : ContDiff ℝ ∞ a := ((hf.norm ℝ hf0).inv fun t => norm_ne_zero_iff.2 (hf0 t)).smul hf
  set w := fun t => star (a t) * q t with hw
  have hwn : ∀ t, ‖w t‖ = 1 := fun t => by
    rw [hw, norm_mul, Quaternion.norm_star, han, hn, one_mul]
  have hwc : Continuous w := (continuous_star.comp had.continuous).mul hq
  -- the scalar part of the quotient exceeds `cos 1`
  have hre : ∀ t, 5 / 9 < (w t).re := fun t => by
    have hin : (w t).re = ‖f t‖⁻¹ * ⟪q t, f t⟫ := by
      rw [Quaternion.inner_def]
      simp only [w, a, Quaternion.star_smul, smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]
      simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
      ring
    have hs := norm_sub_sq_real (q t) (f t)
    rw [hn, norm_sub_rev] at hs
    have hd : ‖f t - q t‖ ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hclose t) 2
    have hf' := hfn t
    rw [hin, ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (‖f t‖ - 1)]
  -- the logarithm of the quotient
  set θ := fun t => Real.arccos (max (w t).re 0) with hθ
  have hθle : ∀ t, θ t ≤ Real.pi / 2 := fun t =>
    Real.arccos_le_pi_div_two.2 (le_max_right _ _)
  have hsinc : ∀ t, 0 < Real.sinc (θ t) := fun t => by
    rcases eq_or_lt_of_le (Real.arccos_nonneg (max (w t).re 0)) with h | h
    · rw [show θ t = 0 from h.symm, Real.sinc_zero]
      exact one_pos
    · rw [Real.sinc_of_ne_zero h.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith [hθle t, Real.pi_pos])) h
  refine ⟨a, fun t => (Real.sinc (θ t))⁻¹ • (w t).im, had, han, ?_, ?_, ?_, fun t _ => ?_⟩
  · simp [a, f]
  · refine Continuous.smul (Continuous.inv₀ (Real.continuous_sinc.comp
      (Real.continuous_arccos.comp ((Quaternion.continuous_re.comp hwc).max continuous_const)))
      fun t => (hsinc t).ne') (Quaternion.continuous_im.comp hwc)
  · simp [w, a, f, h1]
  have hc : max (w t).re 0 = (w t).re := max_eq_left (by linarith [hre t])
  have hsq : (w t).re ^ 2 + ‖(w t).im‖ ^ 2 = 1 := by
    rw [sq ‖(w t).im‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have h := hwn t
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def'] at h
    simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
    linarith
  have hr1 : (w t).re ≤ 1 := by nlinarith [sq_nonneg ‖(w t).im‖]
  have hcos : Real.cos (θ t) = (w t).re := by
    simp only [θ, hc]
    exact Real.cos_arccos (by linarith [hre t]) hr1
  have hsin : Real.sin (θ t) = ‖(w t).im‖ := by
    simp only [θ, hc, Real.sin_arccos]
    rw [show 1 - (w t).re ^ 2 = ‖(w t).im‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hθ1 : θ t < 1 := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith [hθle t, Real.pi_pos])
      (not_lt.1 h)
    rw [hcos] at this
    linarith [hre t, Real.cos_one_le]
  have hsθ : Real.sinc (θ t) * θ t = ‖(w t).im‖ := by
    rcases eq_or_ne (θ t) 0 with h | h
    · rw [← hsin, h, mul_zero, Real.sin_zero]
    · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h, hsin]
  set Y := (Real.sinc (θ t))⁻¹ • (w t).im with hY
  have hYn : ‖Y‖ = θ t := by
    rw [hY, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hsinc t), ← hsθ,
      inv_mul_cancel_left₀ (hsinc t).ne']
  have hYre : Y.re = 0 := by simp [hY]
  refine ⟨show ‖Y‖ < 1 by rw [hYn]; exact hθ1, ?_⟩
  show a t * NormedSpace.exp Y.im = q t
  have hYim : Y.im = Y := by ext <;> simp [hYre]
  have hexp : NormedSpace.exp Y = w t := by
    rw [Quaternion.exp_of_re_eq_zero Y hYre, hYn, hcos]
    conv_rhs => rw [← Quaternion.re_add_im (w t)]
    congr 1
    rw [hY, smul_smul]
    rcases eq_or_ne (θ t) 0 with h | h
    · have : (w t).im = 0 := norm_eq_zero.1 (by rw [← hsin, h, Real.sin_zero])
      simp [this]
    · rw [Real.sinc_of_ne_zero h, mul_inv_cancel₀ (by
        rw [← Real.sinc_of_ne_zero h]; exact (hsinc t).ne'), one_smul]
  rw [hYim, hexp, hw, ← mul_assoc, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, han, one_mul, Quaternion.coe_one, one_mul]

end FarTopology.InstantonClosed.Casson

end
