/-
Ancient limits with locally bounded curvature are kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BackwardBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow

/-!
# Ancient flows with curvature bounded on compact intervals of time

A limit of blow-ups that exists for all negative times is complete, of nonnegative curvature and
has bounded curvature on each compact interval of times. The Harnack inequality on longer and
longer intervals makes `R` largest at the last time, so the curvature is bounded, and the limit is
a kappa solution as soon as it is non-flat and non-collapsed.

* `Riemannian.Surgery.scal_le_scal_zero`: `R(x, t) ≤ R(x, 0)`.
* `Riemannian.Surgery.isKappaSolution_of_locally_bounded`: the recognition.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **The curvature is largest at the last time.** -/
theorem scal_le_scal_zero (hg : IsRicciFlowOn g (Iic 0)) (hc : ∀ t ≤ 0, IsComplete (g t))
    (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t))
    (hbdd : ∀ T : ℝ, ∃ B, ∀ t ∈ Icc (-T) 0, ∀ x, Global.scal (g t) x ≤ B)
    {t : ℝ} (ht : t ≤ 0) (x : M) : Global.scal (g t) x ≤ Global.scal (g 0) x := by
  have hkey : ∀ᶠ T : ℝ in atTop,
      Global.scal (g t) x * ((t + T) / T) ≤ Global.scal (g 0) x := by
    filter_upwards [eventually_ge_atTop (-t), eventually_gt_atTop 0] with T hT hT0
    obtain ⟨B, hB⟩ := hbdd T
    have hflow : IsRicciFlowOn g (Icc (-T) 0) := hg.mono (fun s hs => hs.2) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith))
    have h1 := scal_mul_sub_le hflow (x := x) (t := t) (fun s hs => by
      simpa only [sub_neg_eq_add] using harnack_of_bounded hflow (fun u hu => hc u hu.2)
        (fun u hu => hnn u hu.2) hB x s hs) ⟨by linarith, ht⟩
    rw [sub_neg_eq_add, zero_sub, neg_neg] at h1
    rwa [mul_div_assoc', div_le_iff₀ hT0]
  refine le_of_tendsto ?_ hkey
  have h2 : Tendsto (fun T : ℝ => t / T + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add_const 1
  rw [zero_add] at h2
  have h3 := (h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT =>
    (show t / T + 1 = (t + T) / T by field_simp))).const_mul (Global.scal (g t) x)
  rwa [mul_one] at h3

variable [MeasurableSpace M] [BorelSpace M]

/-- **The limit is a kappa solution.** -/
theorem isKappaSolution_of_locally_bounded {κ : ℝ} (hκ : 0 < κ) (hg : IsRicciFlowOn g (Iic 0))
    (hc : ∀ t ≤ 0, IsComplete (g t)) (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t))
    (hbdd : ∀ T : ℝ, ∃ B, ∀ t ∈ Icc (-T) 0, ∀ x, Global.scal (g t) x ≤ B)
    {x₀ : M} (hx₀ : 0 < Global.scal (g 0) x₀)
    (hnc : ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ ball (g t) x r, curvatureNorm (g t) y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r)) :
    IsKappaSolution κ g := by
  obtain ⟨B, hB⟩ := hbdd 0
  exact IsKappaSolution.of_flow hκ hg hc hnn
    (fun t ht x => (scal_le_scal_zero hg hc hnn hbdd ht x).trans (hB 0 (by simp) x)) hx₀ hnc

end Riemannian.Surgery
