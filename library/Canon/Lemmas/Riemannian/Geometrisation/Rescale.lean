/-
The first variation of the volume and the long-time rigidity in normalised form.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.Geometrisation.VolumeDecay
import Canon.Lemmas.Riemannian.Global.Variation
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# The volume under Ricci flow

* `Riemannian.IsRicciFlowOn.hasDerivAt_volume`: `V' = -∫ R`.
* `Riemannian.IsRicciFlowOn.exists_hasConstantCurvature_neg_one`: if `R_min V^{2/3}` stays the
  same along a flow of a closed three-manifold with `R_min < 0`, then the manifold carries a
  hyperbolic metric.
-/

open Bundle Set Function MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {a b : ℝ}

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The first variation of the volume at an interior time. -/
theorem IsRicciFlowOn.hasDerivAt_volume (h : IsRicciFlowOn g (Icc a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (Riemannian.volumeMeasure (g s)).real univ)
      (-∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) t :=
  (Global.hasDerivWithinAt_volume h (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The volume is continuous in time. -/
theorem IsRicciFlowOn.continuousOn_volume (h : IsRicciFlowOn g I) :
    ContinuousOn (fun s => (Riemannian.volumeMeasure (g s)).real univ) I :=
  fun _ ht => (Global.hasDerivWithinAt_volume h ht).continuousWithinAt

section Dimension3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {a b : ℝ}

/-- If `R_min V^{2/3}` stays the same along a Ricci flow on a closed three-manifold with
`R_min = m < 0` at the start, the manifold carries a metric of constant curvature `-1`. -/
theorem IsRicciFlowOn.exists_hasConstantCurvature_neg_one (h : IsRicciFlowOn g (Icc a b))
    {m : ℝ} (hm : m < 0) (h0 : ∀ x, m ≤ Global.scal (g a) x) {x₀ : M}
    (heq : Global.scal (g b) x₀ * (Riemannian.volumeMeasure (g b)).real univ ^ (2 / 3 : ℝ) ≤
      m * (Riemannian.volumeMeasure (g a)).real univ ^ (2 / 3 : ℝ)) :
    ∃ g₁ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x), HasConstantCurvature g₁ (-1) := by
  have hab : a < b := by
    obtain ⟨p, hp, q, hq, hpq⟩ := h.nontrivial
    rcases lt_or_ge a b with h' | h'
    · exact h'
    · exact absurd (le_antisymm (hp.2.trans (h'.trans hq.1)) (hq.2.trans (h'.trans hp.1))) hpq
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  set d : ℝ := -3 / (2 * m) - a with hd
  have hmd : -3 / (2 * (a + d)) = m := by
    rw [hd, add_sub_cancel, div_eq_iff (mul_ne_zero two_ne_zero (div_ne_zero (by norm_num)
      (mul_ne_zero two_ne_zero hm.ne)))]
    field_simp
    rw [div_self hm.ne]
  have hk := h.hasConstantCurvature_of_mul_rpow_volume_eq h.continuousOn_volume
    (fun s hs => h.hasDerivAt_volume hs) hm hmd h0 heq ht
  have had : 0 < a + d := by
    rw [hd, add_sub_cancel]
    exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hpos : 0 < t + d := by linarith [ht.1]
  refine ⟨scaleMetric (g t) (1 / (4 * (t + d))), ?_⟩
  have := hk.scaleMetric (c := 1 / (4 * (t + d))) (by positivity)
  convert this using 1
  field_simp

end Dimension3

end Riemannian
