/-
The periods of the plumbed torus over its diagonal.
-/
import Canon.Lemmas.Bordism.IntegralLagrangianTorus
import Canon.Lemmas.Covering.FlatTorusMaximalAbelian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodRatio

/-!
# Periods over the diagonal of the plumbed torus

The straight loop through `(m, n)` is dual to the class with these winding values, so for `k = 0`
the periods of the torus over its two circles and its diagonal are known.  The three frame
exponents between these lines fail to add up by `π i / 2`.

## Main results

* `FarTopology.PlumbedTorus.isDualLoop_segment_pt`: the straight loops of the torus.
* `FarTopology.PlumbedTorus.exists_isFrameExponent_diagonal`: the three exponents and their sum.
-/

open AlgebraicTopology BordismB FarTopology.ConformalBlocks Manifold.FlatTorus
open scoped Real ContDiff Manifold ComplexConjugate
open Complex (I)

noncomputable section

namespace FarTopology.PlumbedTorus

/-- The straight loop through the integral point `(m, n)` is dual to the class whose winding
values are `m` and `n`. -/
theorem isDualLoop_segment_pt (m n : ℤ) :
    IsDualLoop BordismB.flatTorus (m • windingClassTwo ℤ - n • windingClassOne ℤ)
      (Manifold.FlatTorus.proj ∘ segment (pt (m : ℝ) (n : ℝ))) := by
  set s : ℝ → EuclideanSpace ℝ (Fin 2) := segment (pt (m : ℝ) (n : ℝ)) with hs
  have hl : ContDiff ℝ ∞ s := contDiff_id.smul contDiff_const
  have hp : Function.Periodic (Manifold.FlatTorus.proj ∘ s) 1 := periodic_segment fun i => by
    fin_cases i <;> [exact ⟨m, by simp [pt]⟩; exact ⟨n, by simp [pt]⟩]
  have hsm := (Manifold.FlatTorus.contMDiff_proj ∞).comp hl.contMDiff
  have hγ : Continuous (Manifold.FlatTorus.proj ∘ s) :=
    Manifold.FlatTorus.continuous_proj.comp hl.continuous
  refine ⟨hsm, hp, hγ, ?_⟩
  obtain ⟨l, hlc, hlift, hends⟩ := exists_lift (γ := ⟨_, hγ⟩) hsm (by simpa using hp 0)
  have heq : l = fun t => l 0 + s t := by
    refine isCoveringMap_proj.eq_of_comp_eq hlc.continuous
      (continuous_const.add hl.continuous) (funext fun t => (hlift t).symm.trans ?_) 0 ?_
    · refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
      obtain ⟨k, hk⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 (hlift 0) i
      exact ⟨k, by simp [hs, segment] at hk ⊢; linarith⟩
    · simp [hs, segment]
  refine (congrArg (fun y => BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1)
    BordismB.flatTorus (m • windingClassTwo ℤ - n • windingClassOne ℤ) y)
    (windingValues_injective (?_ : _ = windingValues (dualMap
      (m • windingClassTwo ℤ - n • windingClassOne ℤ))))).mpr
    (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)
  rw [windingValues_dualMap]
  refine Prod.ext (Int.cast_inj (α := ℝ) |>.1 ?_) (Int.cast_inj (α := ℝ) |>.1 ?_)
  · exact (hends 0).symm.trans (by rw [heq]; simp [hs, segment, pt])
  · exact (hends 1).symm.trans (by rw [heq]; simp [hs, segment, pt])

/-- The line of the class of the diagonal is Lagrangian. -/
theorem isCupLagrangian_diagonal :
    BordismB.flatTorus.IsCupLagrangian
      (Submodule.span ℤ {windingClassTwo ℤ - windingClassOne ℤ}) :=
  isIntegralLagrangian_flatTorus_span_singleton (by
    rw [map_sub, map_sub, periodOne_windingClassTwo, periodOne_windingClassOne,
      periodTwo_windingClassTwo, periodTwo_windingClassOne]
    exact ⟨0, 1, by norm_num⟩)

/-- The exponent of a one-by-one ratio which is not real. -/
theorem frameExponent_fin_one {τ : ℂ} (h : τ.im ≠ 0) :
    frameExponent (Matrix.of fun _ _ : Fin 1 => τ) =
      (Real.log ‖τ‖ : ℂ) + ((-(1 / 2) * Complex.arg (-(τ⁻¹ * conj τ)) : ℝ) : ℂ) * I := by
  have hτ : τ ≠ 0 := fun e => h (by simp [e])
  have hne : τ⁻¹ * conj τ ≠ 1 := fun e => h (Complex.conj_eq_iff_im.1 (by
    simpa [hτ] using congrArg (τ * ·) e))
  have hroots : ((Matrix.of fun _ _ : Fin 1 => τ)⁻¹ * (Matrix.of fun _ _ : Fin 1 => τ).map
      (starRingEnd ℂ)).charpoly.roots = {τ⁻¹ * conj τ} := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.inv_def, Matrix.det_fin_one]
    simp [Matrix.charmatrix, Ring.inverse_eq_inv']
    rw [← map_mul, Polynomial.roots_X_sub_C]
  unfold frameExponent frameArgument
  rw [hroots, Matrix.det_fin_one, Multiset.map_singleton, Multiset.sum_singleton, if_neg hne]
  simp

/-- The exponents of the three ratios of the lines of the two circles and the diagonal fail to
add up by `π i / 2`. -/
theorem frameExponent_diagonal {x : ℝ} (hx : 0 < x) :
    frameExponent (Matrix.of fun _ _ : Fin 1 => (x : ℂ) * I) +
        frameExponent (Matrix.of fun _ _ : Fin 1 => 1 - (x : ℂ)⁻¹ * I) -
      frameExponent (Matrix.of fun _ _ : Fin 1 => 1 + (x : ℂ) * I) = π / 2 * I := by
  set w : ℂ := x + I with hw
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw0 : w ≠ 0 := fun e => by simpa [hw] using congrArg Complex.im e
  have hc : conj w = x - I := by simp [hw, sub_eq_add_neg]
  have hc0 : conj w ≠ 0 := by simpa using hw0
  have hre : 0 < w.re := by simp [hw, hx]
  have hlo : -(π / 2) < w.arg ∧ w.arg < π / 2 :=
    abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have hq : w / conj w = ((Complex.normSq w)⁻¹ : ℝ) * (w * w) := by
    rw [Complex.ofReal_inv, Complex.normSq_eq_conj_mul_self]
    field_simp
  have hpos : (0 : ℝ) < (Complex.normSq w)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 hw0)
  have harg : (w / conj w).arg = 2 * w.arg := by
    rw [hq, Complex.arg_real_mul _ hpos, Complex.arg_mul hw0 hw0 ⟨by linarith, by linarith⟩]
    ring
  have him : 0 < (w / conj w).im := by
    rw [hq, Complex.im_ofReal_mul]
    exact mul_pos hpos (by simp [hw]; linarith)
  have h₂ : 1 - (x : ℂ)⁻¹ * I = conj w / x := by rw [hc]; field_simp
  have h₃ : 1 + (x : ℂ) * I = I * conj w := by
    rw [hc]; ring_nf; simp [Complex.I_sq]; ring
  rw [frameExponent_ofReal_mul_I hx.ne', frameExponent_fin_one (by simp [hx.ne']),
    frameExponent_fin_one (by simp [hx.ne']), h₂, h₃,
    show -((conj w / (x : ℂ))⁻¹ * conj (conj w / (x : ℂ))) = -(w / conj w) by
      simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]; field_simp,
    show -((I * conj w)⁻¹ * conj (I * conj w)) = w / conj w by
      simp only [map_mul, Complex.conj_conj, Complex.conj_I]; field_simp,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, harg, norm_div, norm_mul, Complex.norm_I,
    one_mul, Real.log_div (by simpa using hc0) (by simpa using hx.ne')]
  simp [abs_of_pos hx]
  ring

/-- **Exponents between the two circles and the diagonal**: there are exponents from the first
to the second, from the second to the third and from the first to the third, the sum of the
first two exceeding the third by `π i / 2`. -/
theorem exists_isFrameExponent_diagonal :
    letI := surfaceChartedSpace 0
    ∃ Λ₁ Λ₂ Λ₃ : ℂ,
      IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (Submodule.span ℤ {windingClassOne ℤ}) Λ₁ ∧
      IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassOne ℤ})
        (Submodule.span ℤ {windingClassTwo ℤ - windingClassOne ℤ}) Λ₂ ∧
      IsFrameExponent BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (Submodule.span ℤ {windingClassTwo ℤ - windingClassOne ℤ}) Λ₃ ∧
      Λ₁ + Λ₂ - Λ₃ = π / 2 * I := by
  let := surfaceChartedSpace 0
  set d := windingClassTwo ℤ - windingClassOne ℤ with hd
  have hP : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  have hloop : IsDualLoop BordismB.flatTorus d
      (Manifold.FlatTorus.proj ∘ segment (pt 1 1)) := by
    simpa [hd] using isDualLoop_segment_pt 1 1
  have hdi : LinearIndependent ℤ fun _ : Fin 1 => d :=
    linearIndependent_of_periodForm_ne_zero (y := windingClassTwo ℤ) (by
      simp [hd, periodForm_windingClassTwo, periodOne_windingClassOne, periodOne_windingClassTwo])
  have hint : ∀ c : ℂ, pathIntegral (c • differential 0 : CovectorField (Manifold.FlatTorus 2))
      (Manifold.FlatTorus.proj ∘ segment (pt 1 1)) = c * (period + 2 * π * I) := fun c => by
    refine (pathIntegral_dualLoop 0 hloop c).trans ?_
    rw [hd, map_sub, map_sub, periodTwo_windingClassTwo, periodTwo_windingClassOne,
      periodOne_windingClassTwo, periodOne_windingClassOne]
    push_cast
    ring
  have hL₁ := isIntegralLagrangian_flatTorus_span_windingClassTwo
  have hL₂ := isIntegralLagrangian_flatTorus_span_windingClassOne
  have hL₃ : BordismB.flatTorus.IsCupLagrangian (Submodule.span ℤ {d}) :=
    isIntegralLagrangian_flatTorus_span_singleton (by
      simp [hd, periodOne_windingClassOne, periodOne_windingClassTwo, periodTwo_windingClassOne,
        periodTwo_windingClassTwo, isCoprime_one_right])
  refine ⟨_, _, _, isPeriodRatio_circles.isFrameExponent (torusStructure 0) hL₁ hL₂,
    IsPeriodRatio.isFrameExponent (torusStructure 0) hL₂ hL₃
      (R := Matrix.of fun _ _ : Fin 1 => 1 - ((2 * π / period : ℝ) : ℂ)⁻¹ * I) ?_,
    IsPeriodRatio.isFrameExponent (torusStructure 0) hL₁ hL₃
      (R := Matrix.of fun _ _ : Fin 1 => 1 + ((2 * π / period : ℝ) : ℂ) * I) ?_,
    frameExponent_diagonal (div_pos Real.two_pi_pos period_pos)⟩
  · refine ⟨fun _ => -windingClassOne ℤ, fun _ => d,
      fun _ => Manifold.FlatTorus.proj ∘ segment (pt 0 1),
      fun _ => Manifold.FlatTorus.proj ∘ segment (pt 1 1),
      fun _ => ((2 * π * I : ℂ)⁻¹) • differential 0,
      linearIndependent_of_periodForm_ne_zero (y := windingClassTwo ℤ) ?_, span_range_neg _,
      hdi, congrArg _ Set.range_const, fun _ => ⟨isDualLoop_segmentTwo, hloop⟩,
      fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms 0), fun i j => ⟨?_, ?_⟩⟩
    · simp [periodForm_windingClassOne_windingClassTwo]
    · rw [Subsingleton.elim i j, if_pos rfl]
      refine (pathIntegral_smul_differential _ _).trans ?_
      exact (congrArg (_ * ·) pathIntegral_segment.2).trans
        (inv_mul_cancel₀ Complex.two_pi_I_ne_zero)
    · refine Eq.trans ?_ (hint _).symm
      rw [Matrix.of_apply]
      push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
  · refine ⟨fun _ => windingClassTwo ℤ, fun _ => d,
      fun _ => Manifold.FlatTorus.proj ∘ segment (pt 1 0),
      fun _ => Manifold.FlatTorus.proj ∘ segment (pt 1 1),
      fun _ => ((period : ℂ)⁻¹) • differential 0,
      linearIndependent_of_periodForm_ne_zero (y := windingClassOne ℤ) ?_,
      congrArg _ Set.range_const, hdi, congrArg _ Set.range_const,
      fun _ => ⟨isDualLoop_segmentOne, hloop⟩,
      fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms 0), fun i j => ⟨?_, ?_⟩⟩
    · rw [periodForm_windingClassTwo_windingClassOne]
      norm_num
    · rw [Subsingleton.elim i j, if_pos rfl]
      refine (pathIntegral_smul_differential _ _).trans ?_
      exact (congrArg (_ * ·) pathIntegral_segment.1).trans (inv_mul_cancel₀ hP)
    · refine Eq.trans ?_ (hint _).symm
      rw [Matrix.of_apply]
      push_cast
      field_simp

end FarTopology.PlumbedTorus

end
