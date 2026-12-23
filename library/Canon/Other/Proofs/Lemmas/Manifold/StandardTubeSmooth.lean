import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The standard tube in stereographic coordinates is a local diffeomorphism

The chart expression of the standard tube is smooth and has near each point a differentiable
left inverse, so its differential is bijective everywhere.
-/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Canon

/-- A map of a finite-dimensional space to itself with a differentiable local left inverse has
bijective derivative. -/
theorem bijective_fderiv_of_eventually_leftInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f g : E → E} {v : E}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g (f v))
    (h : ∀ᶠ u in 𝓝 v, g (f u) = u) : Function.Bijective (fderiv ℝ f v) := by
  have e : (fderiv ℝ g (f v)).comp (fderiv ℝ f v) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp v hg hf, (show g ∘ f =ᶠ[𝓝 v] id from h).fderiv_eq, fderiv_id]
  have hi : Function.Injective (fderiv ℝ f v) := fun a b hab => by
    have := congrArg (fderiv ℝ g (f v)) hab
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, e] at this
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ f v).toLinearMap)).1 hi⟩

theorem contDiff_standardTubeChart : ContDiff ℝ ∞ standardTubeChart := by
  have h : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    contDiff_piLp_apply (p := 2)
  have hD : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      (Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) - v 2)⁻¹ :=
    ((((contDiff_const.add ((h 1).pow 2)).add ((h 2).pow 2)).sqrt fun v => by positivity).sub
      (h 2)).inv fun v => (sub_sqrt_pos v).ne'
  rw [funext standardTubeChart_eq]
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [div_eq_mul_inv]
  · exact (h 0).cos.mul hD
  · exact (h 0).sin.mul hD
  · exact (h 1).mul hD

theorem bijective_fderiv_standardTubeChart (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (fderiv ℝ standardTubeChart v) := by
  set w₀ := standardTubeChart v
  let c : ℂ := (Circle.exp (-v 0) : ℂ)
  let R : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => (Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w =>
    !₂[v 0 + (Complex.log (((w 0 : ℂ) + (w 1 : ℂ) * Complex.I) * c)).im, w 2 * R w,
      (1 + (w 2 * R w) ^ 2 - R w ^ 2) / (2 * R w)]
  have hz : ∀ u, (((standardTubeChart u 0 : ℂ) + (standardTubeChart u 1 : ℂ) * Complex.I) * c) =
      ((Real.sqrt (1 + u 1 ^ 2 + u 2 ^ 2) - u 2)⁻¹ : ℝ) *
        Complex.exp (((u 0 - v 0 : ℝ) : ℂ) * Complex.I) := fun u => by
    rw [standardTubeChart_eq]
    simp only [c, Circle.coe_exp, Complex.ofReal_sub, Complex.ofReal_neg, sub_mul, neg_mul,
      Complex.exp_sub, Complex.exp_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.exp_mul_I (x := (u 0 : ℂ))]
    push_cast
    ring
  have hR : ∀ u, R (standardTubeChart u) = Real.sqrt (1 + u 1 ^ 2 + u 2 ^ 2) - u 2 := fun u => by
    have hp := sub_sqrt_pos u
    have e : standardTubeChart u 0 ^ 2 + standardTubeChart u 1 ^ 2 =
        ((Real.sqrt (1 + u 1 ^ 2 + u 2 ^ 2) - u 2)⁻¹) ^ 2 := by
      rw [standardTubeChart_eq]
      simp [div_pow, inv_pow, ← add_div]
    simp only [R, e, Real.sqrt_sq (inv_pos.2 hp).le, inv_inv]
  have hleft : ∀ u, |u 0 - v 0| < Real.pi → g (standardTubeChart u) = u := fun u hu => by
    have hp := sub_sqrt_pos u
    rw [abs_lt] at hu
    have hlog : (Complex.log (((standardTubeChart u 0 : ℂ) +
        (standardTubeChart u 1 : ℂ) * Complex.I) * c)).im = u 0 - v 0 := by
      rw [hz, Complex.log_ofReal_mul (inv_pos.2 hp) (Complex.exp_ne_zero _),
        Complex.log_exp (by simp; linarith [hu.1]) (by simp; linarith [hu.2])]
      simp
    have hx : standardTubeChart u 2 * (Real.sqrt (1 + u 1 ^ 2 + u 2 ^ 2) - u 2) = u 1 := by
      rw [standardTubeChart_eq]
      simp [hp.ne']
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + u 1 ^ 2 + u 2 ^ 2 by positivity)
    ext i
    fin_cases i <;> simp [g, hR, hlog, hx]
    field_simp
    linear_combination -hsq
  have hd : DifferentiableAt ℝ g w₀ := by
    have hp := sub_sqrt_pos v
    have hi : ∀ i, DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => w i) w₀ := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hpos : 0 < w₀ 0 ^ 2 + w₀ 1 ^ 2 := by
      have := hR v
      by_contra hle
      simp only [R, w₀] at this hle
      rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), inv_zero] at this
      linarith
    have hRd : DifferentiableAt ℝ R w₀ :=
      ((((hi 0).pow 2).add ((hi 1).pow 2)).sqrt hpos.ne').inv (Real.sqrt_ne_zero'.2 hpos)
    have harg : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) =>
        (Complex.log (((w 0 : ℂ) + (w 1 : ℂ) * Complex.I) * c)).im) w₀ := by
      show DifferentiableAt ℝ (Complex.imCLM ∘ fun w : EuclideanSpace ℝ (Fin 3) =>
        Complex.log (((w 0 : ℂ) + (w 1 : ℂ) * Complex.I) * c)) w₀
      refine Complex.imCLM.differentiableAt.comp w₀ ?_
      refine DifferentiableAt.comp w₀ (g := Complex.log)
        ((Complex.differentiableAt_log ?_).restrictScalars ℝ) ?_
      · simp only [w₀, hz, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        exact Complex.ofReal_mem_slitPlane.2 (inv_pos.2 hp)
      · exact (((Complex.ofRealCLM.differentiableAt.comp _ (hi 0)).add
          ((Complex.ofRealCLM.differentiableAt.comp _ (hi 1)).mul_const _)).mul_const _)
    have hR0 : R w₀ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 hpos)
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [g]
    · exact harg.const_add _
    · exact (hi 2).mul hRd
    · simp only [div_eq_mul_inv]
      exact ((((hi 2).mul hRd).pow 2).const_add 1 |>.sub (hRd.pow 2)).mul
        ((hRd.const_mul 2).inv (mul_ne_zero two_ne_zero hR0))
  refine bijective_fderiv_of_eventually_leftInverse
    (contDiff_standardTubeChart.differentiable (by simp) v) hd ?_
  filter_upwards [(isOpen_lt (f := fun u : EuclideanSpace ℝ (Fin 3) => |u 0 - v 0|)
    (by fun_prop) continuous_const).mem_nhds
      (show |v 0 - v 0| < Real.pi by simpa using Real.pi_pos)] with u hu using hleft u hu

end Canon

end
