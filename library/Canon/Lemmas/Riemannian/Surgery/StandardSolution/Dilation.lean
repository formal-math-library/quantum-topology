/-
Dilations of Ricci flows on Euclidean space.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric

/-!
# Dilations

The pullback of a flow by `z ↦ lam • z` is a flow, with the same `|∇ᵏRm|²` at corresponding points.
The cap pulls back to the cylinder `2 |z|⁻² |dz|²` where `1 ≤ lam |z|`, so these pullbacks show
what a standard solution looks like far out.

* `Riemannian.Coord.dilate`: the pullback.
* `Riemannian.Coord.isMetricOn_dilate`, `Riemannian.Coord.IsFlowOn.dilate`: metrics and flows.
* `Riemannian.Coord.derivSq_dilate`, `Riemannian.StandardCap.dilate_capCoord`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {lam : ℝ} {z : Space n}

/-- The pullback of `g` by `z ↦ lam • z`. -/
noncomputable def dilate (lam : ℝ) (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (z : Space n) :
    Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  lam ^ 2 • g (lam • z)

/-- The derivative of a dilation. -/
theorem fderiv_const_smul_id (lam : ℝ) (z v : Space n) :
    fderiv ℝ (fun w : Space n => lam • w) z v = lam • v := by
  rw [show (fun w : Space n => lam • w) = ⇑(lam • ContinuousLinearMap.id ℝ (Space n)) from rfl,
    ContinuousLinearMap.fderiv]
  simp

/-- The dilated metric pulls back from the metric. -/
theorem pullsBackNear_dilate (lam : ℝ) (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (z : Space n) : PullsBackNear (dilate lam g) g (fun w => lam • w) z :=
  Filter.Eventually.of_forall fun w u v => by
    simp [dilate, fderiv_const_smul_id, pow_two, mul_assoc]

/-- The dilated metric is a metric. -/
theorem isMetricOn_dilate (hg : IsMetricOn g univ) (hlam : lam ≠ 0) :
    IsMetricOn (dilate lam g) univ where
  isOpen := isOpen_univ
  contDiffOn := (contDiffOn_univ.2 ((contDiffOn_univ.1 hg.contDiffOn).comp
    (contDiff_const_smul lam))).const_smul (lam ^ 2)
  symm w u v := by simp [dilate, hg.symm (lam • w) u v]
  pos w _ u hu := by
    simp only [dilate, smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) (hg.pos _ (mem_univ _) u hu)

/-- Dilations keep the norms of the derivatives of the curvature. -/
theorem derivSq_dilate (hg : IsMetricOn g univ) (hlam : lam ≠ 0) (k : ℕ) (z : Space n) :
    derivSq (dilate lam g) k z = derivSq g k (lam • z) :=
  derivSq_pullback (isMetricOn_dilate hg hlam) hg (mem_univ z) (mem_univ _)
    (contDiff_const_smul lam).contDiffAt (pullsBackNear_dilate lam g z) k

/-- The Ricci tensor of a dilated metric. -/
theorem ric_dilate (hg : IsMetricOn g univ) (hlam : lam ≠ 0) (i j : Fin n) (z : Space n) :
    ric (dilate lam g) i j z = lam ^ 2 * ric g i j (lam • z) := by
  have h := ricci_pullback (isMetricOn_dilate hg hlam) hg (mem_univ z) (mem_univ (lam • z))
    (τ := fun w => lam • w) (contDiff_const_smul lam).contDiffAt (pullsBackNear_dilate lam g z)
    (vec i) (vec j)
  rw [fderiv_const_smul_id, fderiv_const_smul_id] at h
  show ricci (dilate lam g) z (vec i) (vec j) = lam ^ 2 * ricci g (lam • z) (vec i) (vec j)
  rw [← h, ricci_eq_trace hg (mem_univ _), ricci_eq_trace hg (mem_univ _)]
  have e : ∀ (A : Space n →ₗ[ℝ] Space n →ₗ[ℝ] Space n) (c : ℝ) (w : Space n),
      (c • A).flip w = c • A.flip w := fun A c w => LinearMap.ext fun u => by simp
  simp only [map_smul, e, smul_eq_mul]
  ring

/-- A dilated flow is a flow. -/
theorem IsFlowOn.dilate {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    (hG : IsFlowOn G I univ) (hlam : lam ≠ 0) :
    IsFlowOn (fun t => Coord.dilate lam (G t)) I univ where
  isMetricOn t := isMetricOn_dilate (hG.isMetricOn t) hlam
  contDiffOn := (hG.contDiffOn.comp
    (contDiff_fst.prodMk ((contDiff_const_smul lam).comp contDiff_snd)).contDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩).const_smul (lam ^ 2)
  hasDerivWithinAt t ht y _ i j := by
    rw [ric_dilate (hG.isMetricOn t) hlam]
    refine (((hG.hasDerivWithinAt t ht (lam • y) (mem_univ _) i j).const_mul (lam ^ 2))).congr_deriv
      (by ring) |>.congr (fun s _ => ?_) ?_ <;>
      simp [gram, Coord.dilate]

end Coord

/-- Outside the ball of radius `lam⁻¹` the dilated cap is the cylinder. -/
theorem StandardCap.dilate_capCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {z : Coord.Space n}
    (hz : 1 ≤ lam * ‖z‖) :
    Coord.dilate lam capCoord z = (2 / ‖z‖ ^ 2) • innerSL ℝ := by
  ext u v
  have hn : ‖lam • z‖ = lam * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  simp only [Coord.dilate, smul_apply, smul_eq_mul]
  rw [capCoord_of_one_le (hn.symm ▸ hz), hn, innerSL_apply_apply, mul_pow]
  field_simp

end Riemannian
