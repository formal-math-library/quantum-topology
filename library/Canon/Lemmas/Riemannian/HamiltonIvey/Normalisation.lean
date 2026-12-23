/-
Every metric of a closed three-manifold is pinched at time zero after scaling.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# Normalising a metric

* `Riemannian.HamiltonIvey.exists_defectAt_le`: on a compact manifold the numbers `X(v)` are
  bounded above.
* `Riemannian.HamiltonIvey.exists_isPinched_scaleMetric`: all large multiples of a metric of a
  compact three-manifold are pinched at time `0`, the normalisation with which Hamilton-Ivey
  pinching starts.
* `Riemannian.HamiltonIvey.exists_curvatureNorm_scaleMetric_le_one`: they have `|Rm| ≤ 1`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian.HamiltonIvey

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

/-- The number `X(v)` of a multiple of a metric is divided by the factor. -/
theorem defectAt_scaleMetric {c : ℝ} (hc : 0 < c) (x : M) (v : TangentSpace (𝓡 3) x) :
    defectAt (scaleMetric g c) x v = c⁻¹ * defectAt g x v := by
  rw [defectAt, defectAt, ricciTensor_scaleMetric hc, scaleMetric_inner hc,
    Global.scal_scaleMetric hc]
  field_simp

/-- Near every point the numbers `X(v)` are bounded above. -/
theorem exists_eventually_defectAt_le (x₀ : M) :
    ∃ K, ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → defectAt g x v ≤ K := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source _ x₀
  have hm := isMetricOn_chartMetric g he
  have hF : Coord.IsMetricFamilyOn (fun _ => chartMetric g.inner e) (Icc 0 1) e.target :=
    ⟨ordConnected_Icc, ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one,
      zero_ne_one⟩, fun _ _ => hm, hm.contDiffOn.comp contDiffOn_snd fun p hp => hp.2⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds (e.map_source hx₀))
  have hS : ∀ p ∈ (({0} : Set ℝ) ×ˢ Metric.closedBall (e x₀) r) ×ˢ
      Metric.sphere (0 : Fin 3 → ℝ) 1, p ∈ (Icc 0 1 ×ˢ e.target) ×ˢ {w : Fin 3 → ℝ | w ≠ 0} :=
    fun p hp => ⟨⟨by rw [show p.1.1 = 0 from hp.1.1]; exact left_mem_Icc.2 zero_le_one,
      hball hp.1.2⟩, fun h0 => by simpa [h0] using hp.2⟩
  obtain ⟨K, hK⟩ := ((isCompact_singleton.prod (isCompact_closedBall _ r)).prod
    (isCompact_sphere 0 1)).exists_bound_of_continuousOn ((continuousOn_defect hF).mono hS)
  refine ⟨K, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx₀,
    (e.continuousAt hx₀).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)] with x hx hxr
  refine (forall_defectAt_iff g he hx (P := (· ≤ K))).2 fun w hw => ?_
  rw [← defect_smul _ _ (inv_ne_zero (norm_ne_zero_iff.2 hw)) w]
  exact (le_abs_self _).trans (hK ((0, e x), ‖w‖⁻¹ • w)
    ⟨⟨rfl, hxr⟩, by simp [norm_smul, hw]⟩)

variable [CompactSpace M]

/-- On a compact three-manifold the numbers `X(v)` are bounded above. -/
theorem exists_defectAt_le :
    ∃ K, ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 → defectAt g x v ≤ K := by
  choose K hK using exists_eventually_defectAt_le g
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x₀ => _) hK
  obtain ⟨L, hL⟩ := (s.image K).bddAbove
  refine ⟨L, fun x v hv => ?_⟩
  have hx : x ∈ (⊤ : Set M) := trivial
  rw [← hs, mem_iUnion₂] at hx
  obtain ⟨x₀, hx₀, hxx₀⟩ := hx
  exact (hxx₀ v hv).trans (hL (Finset.mem_image_of_mem K hx₀))

/-- **Normalisation:** all large multiples of a metric of a compact three-manifold are pinched at
time `0`. -/
theorem exists_isPinched_scaleMetric :
    ∃ C > 0, ∀ c, C ≤ c → IsPinched (scaleMetric g c) 0 := by
  obtain ⟨K, hK⟩ := exists_defectAt_le g
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun c hc => isPinched_zero fun x v hv => ?_⟩
  have hc0 : 0 < c := (lt_max_of_lt_right one_pos).trans_le hc
  rw [defectAt_scaleMetric g hc0, inv_mul_le_iff₀ hc0, mul_one]
  exact (hK x v hv).trans ((le_max_left _ _).trans hc)

/-- **Normalisation of the curvature tensor:** all large multiples of a metric of a compact
three-manifold have `|Rm| ≤ 1`. -/
theorem exists_curvatureNorm_scaleMetric_le_one :
    ∃ C > 0, ∀ c, C ≤ c → ∀ x, curvatureNorm (scaleMetric g c) x ≤ 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_isPinched_scaleMetric g
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Global.contMDiff_scal (scaleMetric g C)).continuous.continuousOn
  refine ⟨max (C * (12 * L + 6 * Real.exp 4)) 1, lt_max_of_lt_right one_pos, fun c hc x => ?_⟩
  have hc0 : 0 < c := (lt_max_of_lt_right one_pos).trans_le hc
  have h := (hC C le_rfl).curvatureNorm_le le_rfl x
  rw [curvatureNorm_scaleMetric hC0, inv_mul_le_iff₀ hC0, add_zero, div_one] at h
  rw [curvatureNorm_scaleMetric hc0, inv_mul_le_iff₀ hc0, mul_one]
  refine le_trans ?_ ((le_max_left _ _).trans hc)
  have hLx := hL x trivial
  rw [Real.norm_eq_abs] at hLx
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hC0.le)

end Riemannian.HamiltonIvey
