/-
The diameter for a multiple of a Riemannian metric.
-/
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published3.Riemannian.Diameter

/-!
# The diameter for a multiple of a metric

If a metric `g` is multiplied by a positive number `c`, lengths are multiplied by `√c`.

* `Published3.RicciFlow.diameter_scaleMetric`: so are diameters.
-/

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian (scaleMetric)
open Published3.Riemannian (diameter distanceIn)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {c : ℝ} {U : Set M} {x y : M}

/-- If `g' ≤ L² g`, the distances of `g'` in a region are at most `L` times those of `g`. -/
theorem distanceIn_le_mul_of_inner_le
    {g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {L : ℝ} (hL : 0 < L)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.inner x v v ≤ L ^ 2 * g.inner x v v) :
    distanceIn g' U x y ≤ ENNReal.ofReal L * distanceIn g U x y := by
  have h0 := (ENNReal.ofReal_pos.2 hL).ne'
  have ht : ENNReal.ofReal L ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [distanceIn, ENNReal.mul_iInf_of_ne h0 ht]
  refine iInf_mono fun γ => iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ => ?_
  simp only [Manifold.pathELength]
  rw [← MeasureTheory.lintegral_const_mul' _ _ ht]
  refine MeasureTheory.lintegral_mono fun t => ?_
  rw [_root_.Riemannian.enorm_tangentSpace_eq g', _root_.Riemannian.enorm_tangentSpace_eq g,
    ← ENNReal.ofReal_mul hL.le]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (h _ _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]

/-- The diameters of `c g` are `√c` times those of `g`. -/
theorem diameter_scaleMetric (hc : 0 < c) :
    diameter (scaleMetric g c) U = ENNReal.ofReal √c * diameter g U := by
  have h2 : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hd (x y : M) :
      distanceIn (scaleMetric g c) U x y = ENNReal.ofReal √c * distanceIn g U x y := by
    refine le_antisymm (distanceIn_le_mul_of_inner_le hs fun p v => by
      rw [_root_.Riemannian.scaleMetric_inner hc, h2]) ?_
    refine (mul_le_mul_right (distanceIn_le_mul_of_inner_le (g := scaleMetric g c) (inv_pos.2 hs)
      fun p v => ?_) _).trans ?_
    · rw [_root_.Riemannian.scaleMetric_inner hc, inv_pow, h2, inv_mul_cancel_left₀ hc.ne']
    · rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one,
        one_mul]
  simp only [diameter, hd, ENNReal.mul_iSup]

end Published3.RicciFlow
