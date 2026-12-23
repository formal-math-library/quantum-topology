/-
The covariant derivative of a vortex on the plane far from its zeros.
-/
import Canon.Lemmas.Analysis.LaplacianGradient
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential
import Canon.Lemmas.SeibergWitten.PlaneVortex.UniformDecay
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Vortices are nearly parallel far from their zeros

The logarithm of the norm of a vortex is small far from its zeros, and so is its Laplacian. So its
derivative is small, uniformly for all vortices of one degree.

## Main result

* `SeibergWitten.PlaneVortex.exists_norm_derivative_add_le`: the bound.
-/

open Complex Filter InnerProductSpace Laplacian Metric Polynomial StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- **Far from its zeros** a vortex `P exp g` is nearly parallel. -/
theorem exists_norm_derivative_add_le (hκ : 0 < κ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ (a : Fin m → ℂ) (z : ℂ), (∀ i, R ≤ ‖z - a i‖) →
      let P := ∏ i, (X - C (a i))
      let D := fderiv ℝ (potential κ P) z
      1 - η ≤ ‖P.eval z * Real.exp (potential κ P z)‖ ∧
        ‖(P.derivative.eval z + P.eval z * (D 1 - I * D I)) * Real.exp (potential κ P z)‖ ≤ η := by
  obtain ⟨c, B, hc, hB, h1⟩ := exists_one_sub_norm_sq_le hκ m
  set δ := min (1 / 2) (η / (4 + κ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (4 + κ) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, m * (B * Real.exp (-c * (R - 1))) ≤ δ ∧ 2 ≤ R := by
    have h2 : Tendsto (fun R : ℝ => m * (B * Real.exp (-c * (R - 1)))) atTop (𝓝 (m * (B * 0))) :=
      ((Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ _
        tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul B).const_mul _
    rw [mul_zero, mul_zero] at h2
    exact ((h2.eventually_le_const hδ0).and (eventually_ge_atTop 2)).exists
  refine ⟨R, fun a z hz => ?_⟩
  intro P D
  have hP : P.Monic := monic_prod_X_sub_C _ _
  obtain ⟨hg, hv⟩ := potential_spec hκ hP
  have hz1 {w : ℂ} (hw : w ∈ closedBall z 1) (i : Fin m) : R - 1 ≤ ‖w - a i‖ := by
    have h2 := norm_sub_norm_le (z - a i) (z - w)
    rw [sub_sub_sub_cancel_left] at h2
    linarith [hz i, mem_closedBall_iff_norm'.1 hw]
  have hP0 {w : ℂ} (hw : w ∈ closedBall z 1) : P.eval w ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun i _ => norm_pos_iff.1 (by linarith [hz1 hw i])
  -- the norm of the section
  have h2 {w : ℂ} (hw : w ∈ closedBall z 1) :
      1 - δ ≤ ‖P.eval w * Real.exp (potential κ P w)‖ ^ 2 := by
    have h3 := h1 hv hP (by simp [P]) (ofRealCLM.contDiff.comp hg) (fun z => by simp) w
    have h4 : ∀ x ∈ P.roots.map fun a => B * Real.exp (-c * ‖w - a‖), x ≤
        B * Real.exp (-c * (R - 1)) := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      have h5 := isRoot_of_mem_roots hr
      simp only [P, IsRoot.def, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff] at h5
      obtain ⟨i, -, hi⟩ := h5
      rw [sub_eq_zero.1 hi]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (by nlinarith [hz1 hw i])) hB
    have h5 := Multiset.sum_le_card_nsmul _ _ h4
    rw [Multiset.card_map, nsmul_eq_mul] at h5
    have h6 : (P.roots.card : ℝ) ≤ m := by
      have h7 := P.card_roots'
      rw [show P.natDegree = m by simp [P]] at h7
      exact_mod_cast h7
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ B * Real.exp (-c * (R - 1)))
    linarith
  have hP1 {w : ℂ} (hw : P.eval w ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log ‖P.eval w‖) w :=
    ((P.differentiable.contDiff.contDiffAt.restrict_scalars ℝ).norm ℝ hw).log
      (norm_ne_zero_iff.2 hw)
  have hg2 : ContDiff ℝ 2 (potential κ P) := contDiff_infty.1 hg 2
  have hU {w : ℂ} (hw : w ∈ closedBall z 1) :
      Real.exp (Real.log ‖P.eval w‖ + potential κ P w) =
        ‖P.eval w * Real.exp (potential κ P w)‖ := by
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 (hP0 hw)), norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have h3 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (x := z)
    (f := fun w => Real.log ‖P.eval w‖ + potential κ P w) (M := δ) (N := κ * δ) one_pos
    (isOpen_ne_fun P.continuous continuous_const) (fun w hw => hP0 hw)
    (fun w hw => ((hP1 hw).add hg2.contDiffAt).contDiffWithinAt) (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨τ, hτ⟩ : ∃ τ, τ = P.derivative.eval z / P.eval z + (D 1 - I * D I) := ⟨_, rfl⟩
    have hz0 := hP0 (mem_closedBall_self zero_le_one)
    have h4 (v : ℂ) : fderiv ℝ (fun w => Real.log ‖P.eval w‖ + potential κ P w) z v =
        (τ * v).re := by
      have h5 := ((P.hasDerivAt z).hasFDerivAt.restrictScalars ℝ).norm_sq.log
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0))
      have h6 := (h5.const_mul (1 / 2)).congr_of_eventuallyEq
        (f₁ := fun w => Real.log ‖P.eval w‖) (.of_forall fun w => by
          simp only [Real.log_pow]
          push_cast
          ring)
      have h7 : D v = v.re * D 1 + v.im * D I := by
        have h8 : v = v.re • (1 : ℂ) + v.im • I := by simp
        conv_lhs => rw [h8, map_add, map_smul, map_smul]
        rfl
      rw [(h6.fun_add (hg2.differentiable (by simp) z).hasFDerivAt).fderiv]
      change 1 / 2 * ((‖P.eval z‖ ^ 2)⁻¹ * (2 • ⟪P.eval z, v * P.derivative.eval z⟫)) + D v = _
      have h8 : v * P.derivative.eval z = v * (P.derivative.eval z / P.eval z) * P.eval z := by
        rw [mul_assoc, div_mul_cancel₀ _ hz0]
      have h9 (x : ℂ) : ⟪P.eval z, x * P.eval z⟫ = x.re * ‖P.eval z‖ ^ 2 := by
        rw [Complex.inner, mul_assoc, mul_conj', ← ofReal_pow, re_mul_ofReal]
      rw [h7, hτ, h8, h9, two_nsmul]
      have h10 := norm_ne_zero_iff.2 hz0
      have h11 (t : ℂ) : ((t + (D 1 - I * D I)) * v).re =
          (v * t).re + (v.re * D 1 + v.im * D I) := by
        simp
        ring
      rw [h11]
      field_simp
      ring
    have h5 : ‖τ‖ ≤ η := by
      rcases eq_or_ne τ 0 with h0 | h0
      · rw [h0, norm_zero]
        exact hη.le
      have h6 := (ContinuousLinearMap.le_opNorm _ (conj τ)).trans (mul_le_mul_of_nonneg_right h3
        (norm_nonneg _))
      rw [h4, mul_conj', norm_conj, ← ofReal_pow, ofReal_re, norm_pow, norm_norm, sq] at h6
      have h7 := le_of_mul_le_mul_right h6 (norm_pos_iff.2 h0)
      rw [finrank_real_complex] at h7
      push_cast at h7
      linarith
    have h6 := hv.norm_le_one z
    have h7 := h2 (mem_closedBall_self zero_le_one)
    have h8 : (P.derivative.eval z + P.eval z * (D 1 - I * D I)) * Real.exp (potential κ P z) =
        τ * (P.eval z * Real.exp (potential κ P z)) := by
      rw [hτ]
      field_simp
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg (P.eval z * Real.exp (potential κ P z))]
    · rw [h8, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h6).trans h5
  · have h4 := h2 hw
    have h5 := hv.norm_le_one w
    rw [← hU hw] at h4 h5
    rw [Real.exp_le_one_iff] at h5
    rw [← Real.exp_nat_mul] at h4
    have h6 := Real.add_one_le_exp (-(2 * (Real.log ‖P.eval w‖ + potential κ P w)))
    rw [Real.exp_neg] at h6
    push_cast at h4
    have h7 := h6.trans (inv_anti₀ (by linarith) h4)
    have h8 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h4 := h2 hw
    have h5 := hv.norm_le_one w
    have h6 : Δ (fun w => Real.log ‖P.eval w‖ + potential κ P w) w =
        κ * (‖P.eval w * Real.exp (potential κ P w)‖ ^ 2 - 1) := by
      refine ((hP1 (hP0 hw)).laplacian_add hg2.contDiffAt).trans ?_
      have h7 := (AnalyticAt.harmonicAt_log_norm (P.differentiable.analyticAt w)
        (hP0 hw)).2.eq_of_nhds
      rw [norm_mul_exp_sq, ← laplacian_potential hκ hP]
      exact (congrArg (· + _) h7).trans (zero_add _)
    rw [h6, norm_mul, Real.norm_of_nonneg hκ.le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, ?_⟩) hκ.le
    nlinarith [norm_nonneg (P.eval w * Real.exp (potential κ P w))]

end SeibergWitten.PlaneVortex
