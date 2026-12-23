/-
The ratio of the periods of the plumbed torus over its two circles.
-/
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodsUnique
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The ratio of periods of the plumbed torus

For `k = 0`, normalised on the circle `A` the form of the torus has the period `2 π i / P` over
`B`, every choice of bases, loops and forms gives the exponent of this ratio, and `P < 2 π`, so
its absolute value is above one.

## Main results

* `FarTopology.PlumbedTorus.period_pos`, `FarTopology.PlumbedTorus.period_lt_two_pi`.
* `FarTopology.PlumbedTorus.isPeriodRatio_circles`: the matrix of periods of `B` against `A`.
* `FarTopology.PlumbedTorus.isFrameExponent_circles`: its exponent `log (2 π / P)` is the only one.
* `FarTopology.PlumbedTorus.isFrameExponent_circles_symm`: an exponent from `B` to `A`.
-/

open AlgebraicTopology BordismB FarTopology.ConformalBlocks Manifold.FlatTorus
open scoped Real
open Complex (I)

noncomputable section

namespace FarTopology.PlumbedTorus

/-- The period of the potential is positive. -/
theorem period_pos : 0 < period := by
  have := strictMono_potential zero_lt_one
  rw [show (1 : ℝ) = 0 + 1 by norm_num, potential_add_one] at this
  linarith

/-- The transition function at `5 / 8` is below `3 / 4`. -/
theorem smoothTransition_five_eighths_lt : Real.smoothTransition (5 / 8) < 3 / 4 := by
  have h : Real.exp (16 / 15) < 3 := by
    have e : Real.exp (16 / 15) = Real.exp 1 * Real.exp (1 / 15) := by
      rw [← Real.exp_add]
      norm_num
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 15) (by norm_num) (by norm_num)
    rw [e]
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 15 : ℝ)]
  have e1 : expNegInvGlue (5 / 8) = Real.exp (-(8 / 5)) := by norm_num [expNegInvGlue]
  have e2 : expNegInvGlue (1 - 5 / 8) = Real.exp (-(8 / 3)) := by norm_num [expNegInvGlue]
  have e3 : Real.exp (-(8 / 5)) = Real.exp (16 / 15) * Real.exp (-(8 / 3)) := by
    rw [← Real.exp_add]
    norm_num
  rw [Real.smoothTransition, e1, e2, e3,
    div_lt_iff₀ (add_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))]
  nlinarith [Real.exp_pos (-(8 / 3 : ℝ))]

/-- The density of the potential stays below `2 π`. -/
theorem density_lt_two_pi (t : ℝ) : density t < 2 * π := by
  have h : (1 / 4 : ℝ) < Real.sin (π * t) ^ 2 +
      (1 - Real.smoothTransition (5 / 2 * Real.sin (π * t) ^ 2)) := by
    rcases lt_or_ge (1 / 4 : ℝ) (Real.sin (π * t) ^ 2) with h | h
    · linarith [Real.smoothTransition.le_one (5 / 2 * Real.sin (π * t) ^ 2)]
    · have := Real.smoothTransition.monotone
        (show 5 / 2 * Real.sin (π * t) ^ 2 ≤ (5 / 8 : ℝ) by linarith)
      linarith [smoothTransition_five_eighths_lt, sq_nonneg (Real.sin (π * t))]
  have hs : (1 / 2 : ℝ) < √(Real.sin (π * t) ^ 2 +
      (1 - Real.smoothTransition (5 / 2 * Real.sin (π * t) ^ 2))) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  rw [density, div_lt_iff₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans hs)]
  nlinarith [Real.pi_pos]

/-- The period of the potential is below `2 π`. -/
theorem period_lt_two_pi : period < 2 * π := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuous_density.continuousOn continuousOn_const
    (fun x _ => (density_lt_two_pi x).le) ⟨0, by simp, density_lt_two_pi 0⟩
  simpa [period] using h

/-- A winding class that pairs to a unit with another is a basis of its line. -/
theorem linearIndependent_of_periodForm_ne_zero
    {x y : AlgebraicTopology.singularCohomologyB ℤ BordismB.flatTorus.carrier ℤ 1}
    (h : periodForm ℤ x y ≠ 0) : LinearIndependent ℤ fun _ : Fin 1 => x := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  rw [Fin.sum_univ_one] at hg
  have h0 : g 0 * periodForm ℤ x y = 0 :=
    (LinearMap.map_smul₂ (periodForm ℤ) (g 0) x y).symm.trans
      ((congrArg (fun z => periodForm ℤ z y) hg).trans (LinearMap.map_zero₂ _ _))
  rw [Subsingleton.elim i 0]
  exact (mul_eq_zero.1 h0).resolve_right h

/-- The line of a class is that of its negative. -/
theorem span_range_neg (x : AlgebraicTopology.singularCohomologyB ℤ BordismB.flatTorus.carrier ℤ 1) :
    Submodule.span ℤ (Set.range fun _ : Fin 1 => -x) = Submodule.span ℤ {x} := by
  rw [Set.range_const]
  refine le_antisymm ?_ ?_ <;> refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
  · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · simpa using Submodule.neg_mem _ (Submodule.mem_span_singleton_self (R := ℤ) (-x))

/-- The integral of the form along the straight loop of `A` is `P`, along that of `B` `2 π i`. -/
theorem pathIntegral_segment :
    pathIntegral (differential 0) (Manifold.FlatTorus.proj ∘ segment (pt 1 0)) = period ∧
      pathIntegral (differential 0) (Manifold.FlatTorus.proj ∘ segment (pt 0 1)) = 2 * π * I := by
  have hp := potential_add_one 0
  rw [zero_add] at hp
  constructor <;>
  · rw [pathIntegral_differential (l := segment _) (contDiff_id.smul contDiff_const)]
    simp [cylinder_apply, segment, pt, hp]

/-- Multiples of the form have multiples of its integrals. -/
theorem pathIntegral_smul_differential (c : ℂ) (γ : ℝ → BordismB.flatTorus.carrier) :
    pathIntegral (c • differential 0) γ = c * pathIntegral (differential 0) γ :=
  intervalIntegral.integral_const_mul _ _

/-- **The periods of the torus**: the form normalised on the circle `A` has the period `2 π i / P`
over the circle `B`. -/
theorem isPeriodRatio_circles :
    letI := surfaceChartedSpace 0
    IsPeriodRatio BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
      (Submodule.span ℤ {windingClassOne ℤ})
      (Matrix.of fun _ _ : Fin 1 => ((2 * π / period : ℝ) : ℂ) * I) := by
  let := surfaceChartedSpace 0
  have hP : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  refine ⟨fun _ => windingClassTwo ℤ, fun _ => -windingClassOne ℤ,
    fun _ => Manifold.FlatTorus.proj ∘ segment (pt 1 0),
    fun _ => Manifold.FlatTorus.proj ∘ segment (pt 0 1),
    fun _ => ((period : ℂ)⁻¹) • differential 0,
    linearIndependent_of_periodForm_ne_zero (y := windingClassOne ℤ) ?_,
    congrArg _ Set.range_const,
    linearIndependent_of_periodForm_ne_zero (y := windingClassTwo ℤ) ?_, span_range_neg _,
    fun _ => ⟨isDualLoop_segmentOne, isDualLoop_segmentTwo⟩,
    fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms 0), fun i j => ⟨?_, ?_⟩⟩
  · rw [periodForm_windingClassTwo_windingClassOne]
    norm_num
  · simp [periodForm_windingClassOne_windingClassTwo]
  · rw [Subsingleton.elim i j, if_pos rfl]
    refine (pathIntegral_smul_differential _ _).trans ?_
    exact (congrArg (_ * ·) pathIntegral_segment.1).trans (inv_mul_cancel₀ hP)
  · refine Eq.trans ?_ ((pathIntegral_smul_differential _ _).trans
      (congrArg (_ * ·) pathIntegral_segment.2)).symm
    rw [Matrix.of_apply]
    push_cast
    ring

/-- Normalised on the circle `B` the form has the period `P / (2 π i)` over the circle `A`. -/
theorem isPeriodRatio_circles_symm :
    letI := surfaceChartedSpace 0
    IsPeriodRatio BordismB.flatTorus (Submodule.span ℤ {windingClassOne ℤ})
      (Submodule.span ℤ {windingClassTwo ℤ})
      (Matrix.of fun _ _ : Fin 1 => ((-(period / (2 * π)) : ℝ) : ℂ) * I) := by
  let := surfaceChartedSpace 0
  refine ⟨fun _ => -windingClassOne ℤ, fun _ => windingClassTwo ℤ,
    fun _ => Manifold.FlatTorus.proj ∘ segment (pt 0 1),
    fun _ => Manifold.FlatTorus.proj ∘ segment (pt 1 0),
    fun _ => ((2 * π * I : ℂ)⁻¹) • differential 0,
    linearIndependent_of_periodForm_ne_zero (y := windingClassTwo ℤ) ?_, span_range_neg _,
    linearIndependent_of_periodForm_ne_zero (y := windingClassOne ℤ) ?_,
    congrArg _ Set.range_const, fun _ => ⟨isDualLoop_segmentTwo, isDualLoop_segmentOne⟩,
    fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms 0), fun i j => ⟨?_, ?_⟩⟩
  · simp [periodForm_windingClassOne_windingClassTwo]
  · rw [periodForm_windingClassTwo_windingClassOne]
    norm_num
  · rw [Subsingleton.elim i j, if_pos rfl]
    refine (pathIntegral_smul_differential _ _).trans ?_
    exact (congrArg (_ * ·) pathIntegral_segment.2).trans
      (inv_mul_cancel₀ Complex.two_pi_I_ne_zero)
  · refine Eq.trans ?_ ((pathIntegral_smul_differential _ _).trans
      (congrArg (_ * ·) pathIntegral_segment.1)).symm
    rw [Matrix.of_apply]
    push_cast
    field_simp
    simp

/-- The exponent of a one-by-one imaginary ratio is the logarithm of its size. -/
theorem frameExponent_ofReal_mul_I {x : ℝ} (hx : x ≠ 0) :
    frameExponent (Matrix.of fun _ _ : Fin 1 => (x : ℂ) * I) = (Real.log x : ℂ) := by
  set τ : ℂ := (x : ℂ) * I with hτ
  have e : τ⁻¹ * starRingEnd ℂ τ = -1 := by
    rw [hτ, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_neg,
      inv_mul_cancel₀ (mul_ne_zero (by exact_mod_cast hx) Complex.I_ne_zero)]
  have hinv : (Matrix.of fun _ _ : Fin 1 => τ)⁻¹ * (Matrix.of fun _ _ : Fin 1 => τ).map
      (starRingEnd ℂ) = Matrix.of fun _ _ : Fin 1 => τ⁻¹ * starRingEnd ℂ τ := by
    ext i j
    rw [Matrix.inv_def, Matrix.det_fin_one]
    simp [Matrix.mul_apply, Ring.inverse_eq_inv', Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hroots : (Matrix.of fun _ _ : Fin 1 => τ⁻¹ * starRingEnd ℂ τ).charpoly.roots = {-1} := by
    rw [Matrix.charpoly, Matrix.det_fin_one, e]
    simp only [Matrix.charmatrix]
    convert Polynomial.roots_X_sub_C (-1 : ℂ) using 2
    simp
  unfold frameExponent frameArgument
  rw [hinv, hroots, Matrix.det_fin_one, Multiset.map_singleton, Multiset.sum_singleton,
    if_neg (by norm_num), neg_neg, Complex.arg_one]
  simp [hτ, Real.log_abs]

/-- The exponent of the two circles for `k = 0` is `log (2 π / P)`, and nothing else. -/
theorem isFrameExponent_circles (Λ : ℂ) :
    letI := surfaceChartedSpace 0
    IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
      (Submodule.span ℤ {windingClassOne ℤ}) Λ ↔ Λ = (Real.log (2 * π / period) : ℂ) := by
  let := surfaceChartedSpace 0
  have h := isPeriodRatio_circles.isFrameExponent (torusStructure 0)
    isIntegralLagrangian_flatTorus_span_windingClassTwo
    isIntegralLagrangian_flatTorus_span_windingClassOne
  rw [frameExponent_ofReal_mul_I (div_pos Real.two_pi_pos period_pos).ne'] at h
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- From `B` to `A` the exponent is `log (P / (2 π))`. -/
theorem isFrameExponent_circles_symm :
    letI := surfaceChartedSpace 0
    IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassOne ℤ})
      (Submodule.span ℤ {windingClassTwo ℤ}) (Real.log (period / (2 * π)) : ℂ) := by
  let := surfaceChartedSpace 0
  have h := isPeriodRatio_circles_symm.isFrameExponent (torusStructure 0)
    isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassTwo
  rwa [frameExponent_ofReal_mul_I
    (neg_ne_zero.2 (div_pos period_pos Real.two_pi_pos).ne'), Real.log_neg_eq_log] at h

end FarTopology.PlumbedTorus

end
