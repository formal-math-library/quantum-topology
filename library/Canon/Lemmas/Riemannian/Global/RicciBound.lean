/-
A bound on the Ricci tensor of a flow of a closed manifold on a compact time interval.
-/
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# The Ricci tensor of a flow on a closed manifold is bounded by the metric

* `Riemannian.exists_ricci_bound`: on a compact time interval and a compact manifold a Ricci flow
  has `|Ric(z, z)| ≤ C g(z, z)`.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {I : Set ℝ}

/-- A quadratic form on `ℝⁿ` is at most the sum of the absolute values of its coefficients times
the square of the norm. -/
theorem abs_apply_le_sum_mul_sq (L : Coord.Space n →ₗ[ℝ] Coord.Space n →ₗ[ℝ] ℝ)
    (z : Coord.Space n) :
    |L z z| ≤ (∑ j, ∑ k, |L (Coord.vec j) (Coord.vec k)|) * ‖z‖ ^ 2 := by
  have hz : L z z = ∑ j, ∑ k, z j * (z k * L (Coord.vec j) (Coord.vec k)) := by
    conv_lhs => rw [← Coord.sum_smul_vec z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hz, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |L (Coord.vec j) (Coord.vec k)|, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by simpa using PiLp.norm_apply_le z j)
    (by simpa using PiLp.norm_apply_le z k) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

/-- **On a compact time interval and a compact manifold the Ricci tensor of a flow is bounded by
the metric.** -/
theorem exists_ricci_bound [CompactSpace M] (hg : IsRicciFlowOn g I) {a b : ℝ}
    (hab : Icc a b ⊆ I) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ (x : M) (z : TangentSpace (𝓡 n) x),
      |ricciTensor (g s) x z z| ≤ C * (g s).inner x z z := by
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ x ∈ U,
      ∀ z : TangentSpace (𝓡 n) x, |ricciTensor (g s) x z z| ≤ C * (g s).inner x z z := by
    intro x₀
    set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with he
    have hea : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x₀
    have hfam := hg.isMetricFamilyOn_chart hea
    obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x₀)))
    set K := Metric.closedBall (e x₀) r with hK
    have hsub : Icc a b ×ˢ K ⊆ I ×ˢ e.target := prod_mono hab hrt
    have hKc : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
      (f := fun p : ℝ × Coord.Space n =>
        ∑ j, ∑ k, |Coord.ric (chartMetric (g p.1).inner e) j k p.2|)
      (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
        ((hfam.contDiffOn_ric j k).continuousOn.mono hsub).abs)
    -- a uniform lower bound for the metric
    have hKS : IsCompact ((Icc a b ×ˢ K) ×ˢ Metric.sphere (0 : Coord.Space n) 1) :=
      hKc.prod (isCompact_sphere _ _)
    have hcm : ContinuousOn (fun q : (ℝ × Coord.Space n) × Coord.Space n =>
        chartMetric (g q.1.1).inner e q.1.2 q.2 q.2)
        ((Icc a b ×ˢ K) ×ˢ Metric.sphere (0 : Coord.Space n) 1) :=
      (((hfam.contDiffOn.continuousOn.mono hsub).comp continuousOn_fst fun q hq => hq.1).clm_apply
        continuousOn_snd).clm_apply continuousOn_snd
    have hpos : ∀ q ∈ (Icc a b ×ˢ K) ×ˢ Metric.sphere (0 : Coord.Space n) 1,
        0 < chartMetric (g q.1.1).inner e q.1.2 q.2 q.2 := fun q hq =>
      (hfam.isMetricOn _ (hab hq.1.1)).pos _ (hrt hq.1.2) _ (by
        intro h0
        simpa [h0] using hq.2)
    obtain ⟨ε, hε, hεle⟩ := hKS.exists_forall_le' hcm hpos
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x₀) r,
      inter_mem (e.open_source.mem_nhds (mem_chart_source _ x₀))
        ((e.continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
      max B 0 / ε, by positivity, fun s hs x hx z => ?_⟩
    set G := chartMetric (g s).inner e with hG
    set Z : Coord.Space n := mfderiv (𝓡 n) (𝓡 n) e x z with hZ
    have hy : e x ∈ K := Metric.ball_subset_closedBall hx.2
    have hM := isMetricOn_chartMetric (g s) hea
    rw [show ricciTensor (g s) x z z = ricci G (e x) Z Z from ricciTensor_eq_ricci (g s) hea hx.1 z z,
      show (g s).inner x z z = G (e x) Z Z from (chartMetric_apply_mfderiv (g s) hea hx.1 z z).symm]
    rcases eq_or_ne Z 0 with h0 | h0
    · rw [h0, ← Plane.ricciLM_apply hM (hrt hy)]
      simp
    have hn : 0 < ‖Z‖ := norm_pos_iff.2 h0
    have hlow : ε * ‖Z‖ ^ 2 ≤ G (e x) Z Z := by
      have h := hεle ((s, e x), ‖Z‖⁻¹ • Z) ⟨⟨hs, hy⟩, by simp [norm_smul, hn.ne']⟩
      simp only [map_smul, smul_apply, smul_eq_mul] at h
      calc ε * ‖Z‖ ^ 2 ≤ (‖Z‖⁻¹ * (‖Z‖⁻¹ * G (e x) Z Z)) * ‖Z‖ ^ 2 := by gcongr
        _ = G (e x) Z Z := by field_simp
    have hb := (hB (s, e x) ⟨hs, hy⟩).trans (le_max_left B 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => abs_nonneg _)] at hb
    have hup : |ricci G (e x) Z Z| ≤ max B 0 * ‖Z‖ ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Z‖))
      have h := abs_apply_le_sum_mul_sq (Plane.ricciLM hM (hrt hy)) Z
      simp only [Plane.ricciLM_apply, Global.ricci_eq_ric] at h
      exact h
    calc |ricci G (e x) Z Z| ≤ max B 0 * ‖Z‖ ^ 2 := hup
      _ = max B 0 / ε * (ε * ‖Z‖ ^ 2) := by field_simp
      _ ≤ max B 0 / ε * G (e x) Z Z := by gcongr
  choose U hU C hC0 hC using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine ⟨∑ x₀ ∈ t, C x₀, Finset.sum_nonneg fun x _ => hC0 x, fun s hs x z => ?_⟩
  obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine (hC x₀ s hs x hxU z).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hC0 i) hx₀) ?_)
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact ((g s).pos x z hz).le

end Riemannian
