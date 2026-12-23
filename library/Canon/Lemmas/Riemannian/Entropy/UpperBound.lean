/-
The upper bound of Perelman's entropy on a ball with bounded curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Cutoff.Gradient
import Canon.Lemmas.Riemannian.Entropy.CutoffDensity
import Canon.Lemmas.Riemannian.Entropy.Halving
import Canon.Lemmas.Riemannian.Global.SmallBallVolume

/-!
# Balls with controlled curvature carry densities of small entropy

* `Riemannian.Global.abs_scal_le`: the scalar curvature is at most `n²` times `|Rm|`.
* `Riemannian.Global.exists_entropy_le_log`: a ball of radius `r` with `|Rm| ≤ r⁻²` carries a
  density whose entropy at some scale at most `r²` is at most `log (V / rⁿ) + C`.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The scalar curvature is at most `n²` times the norm of the curvature tensor. -/
theorem abs_scal_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) :
    |scal g x| ≤ (n : ℝ) ^ 2 * curvatureNorm g x :=
  Coord.abs_scal_le (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))

/-- The constant of the upper bound of the entropy in dimension `n`. -/
noncomputable def entropyUpperConst (n : ℕ) : ℝ :=
  3 ^ (n + 1) * (4 * cutoffConst ^ 2 + (n : ℝ) ^ 2 + 3) + Real.log 2 -
    (n : ℝ) / 2 * Real.log (4 * Real.pi) - n

/-- **The upper bound of the entropy.** For every smooth metric on a closed manifold every ball of
radius `r` on which `|Rm| ≤ r⁻²` carries a normalised smooth positive density whose entropy at
some scale at most `r²` is at most `log (V / rⁿ) + entropyUpperConst n`, where `V` is the volume
of the ball. -/
theorem exists_entropy_le_log [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (r : ℝ) (hr : 0 < r)
    (hRm : ∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) :
    ∃ τ ∈ Ioc (0 : ℝ) (r ^ 2), ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ y, 0 < φ y) ∧
      ∫ y, φ y ∂(Riemannian.volumeMeasure g) = 1 ∧
      entropy g τ φ ≤
        Real.log ((Riemannian.volumeMeasure g (Riemannian.ball g x r)).toReal / r ^ n) +
          entropyUpperConst n := by
  unfold entropyUpperConst
  set K := cutoffConst
  set μ := Riemannian.volumeMeasure g
  have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  obtain ⟨c, hc, δ, hδ, hsmall⟩ := exists_pos_mul_pow_le_volumeMeasure_ball g x
  obtain ⟨s, hs, hsr, hdouble, hratio⟩ :=
    Entropy.exists_halving (V := fun t => μ.real (Riemannian.ball g x t)) hc hδ hr
      (fun t => measureReal_nonneg)
      fun t ht htδ => by
        have h := ENNReal.toReal_mono (measure_ne_top μ _) (hsmall t ht htδ)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
  obtain ⟨ψ, hψ, hψI, hψ1, hψsupp, hψd⟩ := exists_contMDiff_cutoff_ball_gradInner g x hs
  obtain ⟨φ, hφ, hφpos, hφint, hW⟩ := exists_entropy_le_of_cutoff g x (K := K)
    (A := (n : ℝ) ^ 2) (L := 3 ^ (n + 1)) hs (sq_nonneg _) (by positivity) hψ
    (fun y => (hψI y).1) (fun y => (hψI y).2) hψ1
    (fun y hy => by_contra fun h => hy (hψsupp (subset_tsupport ψ h)))
    hψd
    (fun y hy => (abs_scal_le g y).trans <| by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ((hRm y (ball_subset_ball g x hsr hy)).trans ?_)
        (sq_nonneg _)
      gcongr)
    hdouble
  refine ⟨s ^ 2, ⟨pow_pos hs 2, pow_le_pow_left₀ hs.le hsr 2⟩, φ, hφ, hφpos, hφint,
    hW.trans (add_le_add_left (Real.log_le_log ?_ hratio) _)⟩
  exact div_pos (ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g (isOpen_ball g x _)
    ⟨x, mem_ball_self g x hs⟩).ne' (measure_ne_top μ _)) (pow_pos hs n)

end Global

end Riemannian
