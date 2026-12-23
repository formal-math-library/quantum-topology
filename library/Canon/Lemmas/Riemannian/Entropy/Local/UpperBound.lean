/-
Functions supported in a ball with bounded curvature and of small entropy.
-/
import Canon.Lemmas.Riemannian.Entropy.Localization
import Canon.Lemmas.Riemannian.Entropy.SquareEntropy
import Canon.Lemmas.Riemannian.Entropy.UpperBound

/-!
# The upper bound of the local entropy

* `Riemannian.Global.exists_entropySq_le_log`: a ball of radius `r` with `|Rm| ≤ r⁻²` carries a
  function supported in it, with square of mass one, whose entropy at some scale at most `r²` is
  at most `log (V / rⁿ) + C(n)`.

Route: halving of the radius, then a cutoff of the ball divided by the root of its mass.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The upper bound of the local entropy.** -/
theorem exists_entropySq_le_log (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (r : ℝ) (hr : 0 < r)
    (hRm : ∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) :
    ∃ τ ∈ Ioc (0 : ℝ) (r ^ 2), ∃ ψ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ ∧
      tsupport ψ ⊆ Riemannian.ball g x r ∧
      ∫ y, ψ y ^ 2 ∂(Riemannian.volumeMeasure g) = 1 ∧
      entropySq g τ ψ ≤
        Real.log ((Riemannian.volumeMeasure g).real (Riemannian.ball g x r) / r ^ n) +
          entropyUpperConst n := by
  set μ := Riemannian.volumeMeasure g
  have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  obtain ⟨c, hc, δ, hδ, hsmall⟩ := exists_pos_mul_pow_le_volumeMeasure_ball g x
  obtain ⟨s, hs, hsr, hdouble, hratio⟩ :=
    Entropy.exists_halving (V := fun t => μ.real (Riemannian.ball g x t)) hc hδ hr
      (fun t => measureReal_nonneg)
      fun t ht htδ => by
        have h := ENNReal.toReal_mono (measure_ne_top μ _) (hsmall t ht htδ)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
  obtain ⟨φ, hφ, hφI, hφ1, hφsupp, hφd⟩ := exists_contMDiff_cutoff_ball_gradInner g x hs
  set V := μ.real (Riemannian.ball g x s) with hV
  set Z := ∫ y, φ y ^ 2 ∂μ with hZ
  have hVh : 0 < μ.real (Riemannian.ball g x (s / 2)) :=
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g (isOpen_ball g x _)
      ⟨x, mem_ball_self g x (half_pos hs)⟩).ne' (measure_ne_top μ _)
  have hmeas : ∀ t, MeasurableSet (Riemannian.ball g x t) := fun t =>
    (isOpen_ball g x t).measurableSet
  have hind : ∀ (a t : ℝ), ∫ y, (Riemannian.ball g x t).indicator (fun _ => a) y ∂μ =
      μ.real (Riemannian.ball g x t) * a := fun a t => by
    rw [integral_indicator_const a (hmeas t), smul_eq_mul]
  have hindI : ∀ (a t : ℝ),
      Integrable ((Riemannian.ball g x t).indicator fun _ => a) μ := fun a t =>
    (integrable_const a).indicator (hmeas t)
  have hφ2 : Integrable (fun y => φ y ^ 2) μ :=
    integrable_of_continuous g (hφ.continuous.pow 2)
  have hoff : ∀ y ∉ Riemannian.ball g x s, φ y = 0 := fun y hy =>
    by_contra fun h => hy (hφsupp (subset_tsupport φ h))
  have hZlo : μ.real (Riemannian.ball g x (s / 2)) ≤ Z := by
    rw [hZ, ← mul_one (μ.real _), ← hind 1 (s / 2)]
    refine integral_mono (hindI 1 _) hφ2 fun y => ?_
    by_cases hy : y ∈ Riemannian.ball g x (s / 2)
    · simp [indicator_of_mem hy, hφ1 y hy]
    · simpa [indicator_of_notMem hy] using sq_nonneg (φ y)
  have hZhi : Z ≤ V := by
    rw [hV, ← mul_one (μ.real _), ← hind 1 s]
    refine integral_mono hφ2 (hindI 1 _) fun y => ?_
    by_cases hy : y ∈ Riemannian.ball g x s
    · simpa [indicator_of_mem hy] using abs_le.2 ⟨by linarith [(hφI y).1], (hφI y).2⟩
    · simp [indicator_of_notMem hy, hoff y hy]
  have hZ0 : 0 < Z := hVh.trans_le hZlo
  have hV0 : 0 < V := hZ0.trans_le hZhi
  set D : ℝ := 4 * cutoffConst ^ 2 + (n : ℝ) ^ 2 + 1
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * s ^ 2) + n
  -- the entropy of the cutoff itself
  have hE : entropySq g (s ^ 2) φ ≤ V * D - cn * Z := by
    have hle : entropySq g (s ^ 2) φ ≤
        ∫ y, ((Riemannian.ball g x s).indicator (fun _ => D) y - cn * φ y ^ 2) ∂μ := by
      refine integral_mono (integrable_entropySqDensity g _ hφ) ((hindI D s).sub (hφ2.const_mul cn))
        fun y => sub_le_sub_right ?_ _
      by_cases hy : y ∈ Riemannian.ball g x s
      · rw [indicator_of_mem hy]
        have h1 : s ^ 2 * gradInner g φ φ y ≤ cutoffConst ^ 2 := by
          refine (mul_le_mul_of_nonneg_left (hφd y) (sq_nonneg s)).trans_eq ?_
          field_simp
        have h2 : s ^ 2 * (scal g y * φ y ^ 2) ≤ (n : ℝ) ^ 2 := by
          have hR : s ^ 2 * scal g y ≤ (n : ℝ) ^ 2 := by
            refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_scal_le g y).trans
              (mul_le_mul_of_nonneg_left (hRm y (ball_subset_ball g x hsr hy)) (sq_nonneg _))))
              (sq_nonneg s)).trans ?_
            rw [← mul_assoc, mul_comm (s ^ 2), mul_assoc]
            refine mul_le_of_le_one_right (sq_nonneg _) ?_
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact pow_le_pow_left₀ hs.le hsr 2
          rw [← mul_assoc]
          rcases le_or_gt (s ^ 2 * scal g y) 0 with h | h
          · exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans (sq_nonneg _)
          · exact (mul_le_of_le_one_right h.le (pow_le_one₀ (hφI y).1 (hφI y).2)).trans hR
        have h3 : Real.negMulLog (φ y ^ 2) ≤ 1 := by
          linarith [Real.negMulLog_le_one_sub_self (sq_nonneg (φ y)), sq_nonneg (φ y)]
        simp only [D]
        linarith
      · rw [indicator_of_notMem hy, hoff y hy,
          gradInner_eq_zero_of_eq_zero (g := g) (fun z => (hφI z).1) (hoff y hy)]
        simp
    refine hle.trans_eq ?_
    rw [integral_sub (hindI D s) (hφ2.const_mul cn), hind, integral_const_mul]
  refine ⟨s ^ 2, ⟨pow_pos hs 2, pow_le_pow_left₀ hs.le hsr 2⟩, fun y => (√Z)⁻¹ * φ y,
    contMDiff_const.mul hφ,
    tsupport_mul_subset_right.trans (hφsupp.trans (ball_subset_ball g x hsr)), ?_, ?_⟩
  · simp only [mul_pow, inv_pow, Real.sq_sqrt hZ0.le]
    rw [integral_const_mul, ← hZ, inv_mul_cancel₀ hZ0.ne']
  rw [entropySq_const_mul g _ _ hφ, inv_pow, Real.sq_sqrt hZ0.le, ← hZ, Real.negMulLog,
    Real.log_inv, show -Z⁻¹ * -Real.log Z * Z = Real.log Z by field_simp]
  have hVZ : Z⁻¹ * V ≤ 3 ^ (n + 1) := by
    rw [inv_mul_le_iff₀ hZ0]
    exact hdouble.trans ((mul_le_mul_of_nonneg_left hZlo (by positivity)).trans_eq (mul_comm _ _))
  have hD : 0 ≤ D := by positivity
  have h1 : Z⁻¹ * entropySq g (s ^ 2) φ ≤ 3 ^ (n + 1) * D - cn := by
    refine (mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hZ0.le)).trans ?_
    rw [mul_sub, ← mul_assoc, show Z⁻¹ * (cn * Z) = cn by field_simp]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hVZ hD) _
  have h2 : Real.log Z ≤ Real.log V := Real.log_le_log hZ0 hZhi
  have h3 : Real.log (V / s ^ n) ≤
      Real.log (μ.real (Riemannian.ball g x r) / r ^ n) :=
    Real.log_le_log (by positivity) hratio
  rw [Real.log_div hV0.ne' (pow_pos hs n).ne', Real.log_pow] at h3
  have hcn : cn = (n : ℝ) / 2 * Real.log (4 * Real.pi) + n * Real.log s + n := by
    simp only [cn]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h4 : (3 : ℝ) ^ (n + 1) * D ≤
      3 ^ (n + 1) * (4 * cutoffConst ^ 2 + (n : ℝ) ^ 2 + 3) :=
    mul_le_mul_of_nonneg_left (by simp only [D]; linarith) (by positivity)
  rw [hcn] at h1
  simp only [entropyUpperConst]
  linarith

end Riemannian.Global
