/-
The geometry of the rescaled early slices of a compact kappa solution on a surface.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.TypeOne
import Canon.Lemmas.Riemannian.Surgery.Shi.BallEstimate

/-!
# Rescaled slices

* `Riemannian.KappaSolutions.IsKappaSolution.exists_scaled_slice_bounds`: at times `t ≤ -4` the
  metrics `g t / |t|` of a compact kappa solution on a surface with constant total curvature have
  scalar curvature bounded below by a positive constant, bounded diameter, all derivatives of the
  curvature bounded, and small balls of area at least `κ r²`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- **Bounded geometry of the rescaled early slices.** -/
theorem IsKappaSolution.exists_scaled_slice_bounds (h : IsKappaSolution κ g)
    {c : ℝ} (hc : 0 < c)
    (hint : ∀ t ≤ 0, ∫ x, Global.scal (g t) x ∂Riemannian.volumeMeasure (g t) = c)
    (harea : ∀ t ≤ 0, (Riemannian.volumeMeasure (g t) univ).toReal =
      (Riemannian.volumeMeasure (g 0) univ).toReal + c * -t) :
    ∃ (δ D r₁ : ℝ) (C : ℕ → ℝ), 0 < δ ∧ 0 < r₁ ∧ ∀ t ≤ (-4 : ℝ),
      (∀ x : M, δ ≤ Global.scal (scaleMetric (g t) (-t)⁻¹) x) ∧
      (∀ x y : M, letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
          ⟨(scaleMetric (g t) (-t)⁻¹).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 2) x y ≤ ENNReal.ofReal D) ∧
      (∀ r ∈ Ioc 0 r₁, ∀ x, ENNReal.ofReal (κ * r ^ 2) ≤
        Riemannian.volumeMeasure (scaleMetric (g t) (-t)⁻¹)
          (ball (scaleMetric (g t) (-t)⁻¹) x r)) ∧
      ∀ m x, Global.derivSq (scaleMetric (g t) (-t)⁻¹) m x ≤ C m := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := h.exists_surface_bounds hc hint harea
  set A := (Riemannian.volumeMeasure (g 0) univ).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  set B := C / c with hB
  have hB0 : 0 < B := div_pos hC hc
  -- Shi's estimates, uniformly on the time interval of length one half
  choose C' hC' using fun k => Shi.exists_derivSq_le_ball 2 (B ^ 2) (τ := 1 / 2) (r₀ := 1 / 2) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) k
  refine ⟨δ / (A + c), C * √(A + c), (√B)⁻¹, C', by positivity, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < -t := by linarith
  set l := (-t)⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 ht0
  have hsol := h.rescale hl0
  have hat : (-1 : ℝ) / l = t := by rw [hl, div_inv_eq_mul]; ring
  have hslice : (fun s => scaleMetric (g (s / l)) l) (-1) = scaleMetric (g t) l := by
    simp only [hat]
  have hcurv : ∀ s ∈ Icc (-3 / 2 : ℝ) (-1), ∀ x,
      Global.scal (scaleMetric (g (s / l)) l) x ≤ B := fun s hs x => by
    have hts : s / l = -t * s := by rw [hl, div_inv_eq_mul, mul_comm]
    have hle : s / l ≤ t := by rw [hts]; nlinarith [hs.2]
    obtain ⟨-, hup, -⟩ := hb _ (hle.trans (by linarith)) x
    rw [harea _ (by linarith)] at hup
    have hR := (h.nonneg _ (show s / l ≤ 0 by linarith)).scal_nonneg x
    rw [Global.scal_scaleMetric hl0, hl, inv_inv, hB, le_div_iff₀ hc]
    have : c * -t ≤ A + c * -(s / l) := by rw [hts]; nlinarith [hs.2]
    nlinarith [mul_le_mul_of_nonneg_left this hR]
  refine ⟨fun x => ?_, fun x y => ?_, fun r hr x => ?_, fun m x => ?_⟩
  · obtain ⟨hlow, -, -⟩ := hb t (by linarith) x
    rw [harea t (by linarith)] at hlow
    have hR := (h.nonneg t (by linarith)).scal_nonneg x
    rw [Global.scal_scaleMetric hl0, hl, inv_inv, div_le_iff₀ (by positivity)]
    refine hlow.trans ?_
    have : A + c * -t ≤ (A + c) * -t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hR]
  · obtain ⟨-, -, hd⟩ := hb t (by linarith) x
    refine (riemannianEDist_le_mul_of_inner_le (g t) (scaleMetric (g t) l) (Real.sqrt_pos.2 hl0)
      (fun x v => by rw [Real.sq_sqrt hl0.le, scaleMetric_inner hl0]) x y).trans ?_
    refine (mul_le_mul' le_rfl (hd y)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), harea t (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.sqrt_mul hl0.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le
    rw [hl, inv_mul_le_iff₀ ht0]
    nlinarith
  · rw [← hslice]
    refine hsol.noncollapsed (-1) (by norm_num) x r hr.1 fun y _ => ?_
    rw [Global.curvatureNorm_eq_abs_scal,
      abs_of_nonneg ((hsol.nonneg (-1) (by norm_num)).scal_nonneg y)]
    refine (hcurv (-1) ⟨by norm_num, le_rfl⟩ y).trans ?_
    rw [le_inv_comm₀ hB0 (pow_pos hr.1 2)]
    calc r ^ 2 ≤ ((√B)⁻¹) ^ 2 := pow_le_pow_left₀ hr.1.le hr.2 2
      _ = B⁻¹ := by rw [inv_pow, Real.sq_sqrt hB0.le]
  · have hflow : IsRicciFlowOn (fun s => scaleMetric (g (s / l)) l)
        (Icc (-3 / 2 : ℝ) (-3 / 2 + 1 / 2)) :=
      hsol.flow.mono (fun s hs => by
          rw [mem_Iic]; linarith [hs.2]) ordConnected_Icc
        ⟨-3 / 2, ⟨le_rfl, by norm_num⟩, -1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hend : (-3 / 2 + 1 / 2 : ℝ) = -1 := by norm_num
    have hbd : ∀ s ∈ Icc (-3 / 2 : ℝ) (-3 / 2 + 1 / 2), ∀ y ∈ (univ : Set M),
        Global.derivSq (scaleMetric (g (s / l)) l) 0 y ≤ B ^ 2 := fun s hs y _ => by
      have hn := Global.curvatureNorm_eq_sqrt_derivSq_zero (scaleMetric (g (s / l)) l) y
      rw [Global.curvatureNorm_eq_abs_scal,
        abs_of_nonneg ((hsol.nonneg s (by linarith [hs.2])).scal_nonneg y)] at hn
      have hle := hcurv s ⟨hs.1, hend ▸ hs.2⟩ y
      rw [hn] at hle
      exact (Real.sqrt_le_left hB0.le).1 hle
    have hxb : x ∈ ball (scaleMetric (g ((-3 / 2 + 1 / 2) / l)) l) x (1 / 2) := by
      rw [ball, mem_ofPred_eq]
      let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
        ⟨(scaleMetric (g ((-3 / 2 + 1 / 2) / l)) l).toRiemannianMetric⟩
      rw [Manifold.riemannianEDist_self, ENNReal.ofReal_pos]
      norm_num
    have := hC' m (fun s => scaleMetric (g (s / l)) l) (-3 / 2) x univ hflow isCompact_univ
      (fun _ _ => subset_univ _) hbd m le_rfl x hxb
    rw [hend, hat] at this
    exact this

end KappaSolutions

end Riemannian
