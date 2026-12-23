import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tie.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Straight charts of knots

About each parameter a knot has a chart in which it is a segment of the first axis, parameter by
parameter: an affine map followed by a displacement with small derivative.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The determinant of the linear map of a matrix. -/
lemma det_toEuclideanCLM (N : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) N).det = N.det := by
  rw [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

/-- Every non-zero vector is the first column of a matrix of positive determinant. -/
lemma exists_det_pos_column {v : E} (hv : v ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, 0 < M.det ∧ ∀ i, M i 0 = v i := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := fun h2 => hv <| by ext i; fin_cases i <;> simp [h0, h1, h2]
      refine ⟨!![v 0, 1, 0; v 1, 0, v 2; v 2, 0, 0], ?_, fun i => by fin_cases i <;> simp⟩
      simpa [Matrix.det_fin_three, h0] using h2
    · refine ⟨!![v 0, 1, 0; v 1, 0, 0; v 2, 0, -v 1], ?_, fun i => by fin_cases i <;> simp⟩
      simpa [Matrix.det_fin_three, h0] using h1
  · refine ⟨!![v 0, 0, 0; v 1, 1, 0; v 2, 0, v 0], ?_, fun i => by fin_cases i <;> simp⟩
    simpa [Matrix.det_fin_three] using h0

/-- A curve through the origin that is tangent to rest has a cut-off extension to space with small
derivative. -/
lemma exists_small_extension {e : ℝ → E} (he : ContDiff ℝ ∞ e) (h0 : e 0 = 0)
    (h0' : deriv e 0 = 0) :
    ∃ (X : E → E) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ X ∧ (∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) ∧
      ∀ s, |s| ≤ ε → X (axis s) = e s := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η : ℝ := 1 / (2 * (1 + 2 * C)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ s, |s| ≤ δ → ‖deriv e s‖ ≤ η := by
    have ht := ((he.continuous_deriv (by simp)).norm.tendsto 0).eventually
      (Iic_mem_nhds (show ‖deriv e 0‖ < η by rw [h0', norm_zero]; exact hη0))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ht
    exact ⟨δ / 2, half_pos hδ, fun s hs => h (by rw [Real.dist_eq, sub_zero]; linarith)⟩
  have hmv : ∀ s, |s| ≤ δ → ‖e s‖ ≤ η * |s| := fun s hs => by
    have := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_deriv_le (f := e) (C := η)
      (fun y _ => he.differentiable (by simp) y) (fun y hy => hsmall y (abs_le.2 hy))
      (x := 0) (y := s) ⟨by linarith, hδ.le⟩ (abs_le.1 hs)
    simpa [h0, Real.norm_eq_abs] using this
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := half_pos hδ
  set X : E → E := fun x => b (ε⁻¹ • x) • e (x 0) with hX
  refine ⟨X, ε, hε0, (hbs.comp (contDiff_id.const_smul ε⁻¹)).smul
    (he.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff), fun x => ?_, fun s hs => ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hx : 2 * ε < ‖x‖
    · have : X =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        have : b (ε⁻¹ • y) = 0 := b.zero_of_le_dist <| by
          show (2 : ℝ) ≤ dist (ε⁻¹ • y) 0
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε0),
            le_inv_mul_iff₀ hε0]
          linarith
        simp [hX, this]
      rw [this.fderiv_eq]; simp
    · push Not at hx
      have hx0 : |x 0| ≤ δ := by
        refine le_trans ?_ (hx.trans_eq (by rw [hε]; ring))
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      have h1 : HasFDerivAt (fun x : E => b (ε⁻¹ • x))
          ((fderiv ℝ b (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
        (hbs.differentiable (by simp) _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul ε⁻¹)
      have h2 : HasFDerivAt (fun x : E => e (x 0))
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv e (x 0))).comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x :=
        (he.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp x
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      have hXd : HasFDerivAt X _ x := h1.smul h2
      rw [hXd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have hb : |b (ε⁻¹ • x)| ≤ 1 := abs_le.2 ⟨by linarith [b.nonneg' (ε⁻¹ • x)], b.le_one⟩
      have hv : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      have hA : ‖(fderiv ℝ b (ε⁻¹ • x)) (ε⁻¹ • v)‖ ≤ C * (ε⁻¹ * ‖v‖) := by
        refine ((fderiv ℝ b _).le_opNorm _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε0)]
        exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
      have hB : ‖e (x 0)‖ ≤ η * (2 * ε) := (hmv _ hx0).trans
        (mul_le_mul_of_nonneg_left (le_trans (by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hx) hη0.le)
      calc _ = ‖b (ε⁻¹ • x) • (v 0 • deriv e (x 0)) +
              (fderiv ℝ b (ε⁻¹ • x)) (ε⁻¹ • v) • e (x 0)‖ := by simp
        _ ≤ 1 * (‖v‖ * η) + C * (ε⁻¹ * ‖v‖) * (η * (2 * ε)) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul hb (mul_le_mul hv (hsmall _ hx0) (norm_nonneg _) (norm_nonneg _))
              (by positivity) zero_le_one
          · rw [norm_smul]
            exact mul_le_mul hA hB (norm_nonneg _) (by positivity)
        _ = (η * (1 + 2 * C)) * ‖v‖ := by field_simp
        _ = 1 / 2 * ‖v‖ := by rw [hη]; field_simp
  · have : b (ε⁻¹ • axis s) = 1 := b.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, norm_smul, norm_axis, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hε0), inv_mul_le_iff₀ hε0]
      exact hs.trans_eq (mul_one ε).symm
    rw [hX]
    simp only [this, one_smul]
    simp [axis]

/-- Every knot has a clear straight chart at every parameter. -/
theorem exists_chart (K : Knot) (t₀ : ℝ) : ∃ χ W, IsClear K χ t₀ W := by
  obtain ⟨M, hM, hcol⟩ := exists_det_pos_column (K.deriv_curve_ne_zero t₀)
  set φ := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  have hMi : φ M * φ M⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.ne'), map_one]
  have hMi' : φ M⁻¹ * φ M = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM.ne'), map_one]
  have hM1 : φ M (axis 1) = deriv K.curve t₀ := by
    ext i
    simp [φ, Matrix.ofLp_toEuclideanCLM, axis, Matrix.mulVec_single, hcol]
  set e : ℝ → E := fun s => φ M⁻¹ (K.curve (t₀ + s) - K.curve t₀) - axis s with he
  have hes : ContDiff ℝ ∞ e :=
    ((φ M⁻¹).contDiff.comp ((K.contDiff_curve.comp (contDiff_const.add contDiff_id)).sub
      contDiff_const)).sub contDiff_axis
  have he0' : deriv e 0 = 0 := by
    have hK : HasDerivAt (fun s => K.curve (t₀ + s)) (deriv K.curve t₀) 0 := by
      have := ((K.contDiff_curve.differentiable (by simp) (t₀ + 0)).hasDerivAt.scomp (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).const_add t₀))
      simpa [Function.comp_def] using this
    have : HasDerivAt e (φ M⁻¹ (deriv K.curve t₀) - axis 1) 0 :=
      ((φ M⁻¹).hasFDerivAt.comp_hasDerivAt 0 (hK.sub_const _)).sub (hasDerivAt_axis 0)
    rw [this.deriv, ← hM1, show φ M⁻¹ (φ M (axis 1)) = (φ M⁻¹ * φ M) (axis 1) from rfl, hMi']
    simp
  obtain ⟨X, ε, hε, hX, hsmall, hXe⟩ := exists_small_extension hes (by simp [he]) he0'
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small hX hsmall
  obtain ⟨l, hl⟩ := (AmbientIsotopy.isLinearlyReached_of_det_pos (A := φ M)
    (by rwa [det_toEuclideanCLM])).exists_ambientIsotopy
  refine ⟨(ψ.trans l).trans (.translation (K.curve t₀)),
    exists_isClear hε fun s hs => ?_⟩
  show (AmbientIsotopy.translation _).toFun 1 (l.toFun 1 (ψ.toFun 1 _)) = _
  rw [AmbientIsotopy.translation_toFun_one, hψ, hXe s hs, hl, he]
  have : ∀ y, φ M (φ M⁻¹ y) = y := fun y => congrArg (fun f : E →L[ℝ] E => f y) hMi
  simp [this]

end Canon.Tie
