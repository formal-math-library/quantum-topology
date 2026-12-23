/-
Uniform branches of the inverse of a torus chart.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Lift
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Torus.Data
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform branches of a torus chart

Away from balls about the punctures a torus chart is injective at distances below a bound, and
values close to one of a point are taken at points close to it, uniformly.

## Main results

* `Topology.IsTorusChart.exists_isLocalDiffeoCoordinate`.
* `Topology.IsTorusChart.exists_near_preimage`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology.IsTorusChart

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : V → V}
  {Γ : AddSubgroup V} {a : V} {ρ R : ℝ}

/-- A translate by the subgroup of a point away from the punctures lies in a fixed compact set. -/
theorem exists_compact_fundamental (hq : IsTorusChart q Γ a ρ R) (b : ℝ) :
    ∃ K : Set V, IsCompact K ∧ (∀ v ∈ K, ∀ γ ∈ Γ, b ≤ dist v γ) ∧
      ∀ v, (∀ γ ∈ Γ, b ≤ dist v γ) → ∃ γ ∈ Γ, v - γ ∈ K := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨p₁, hp₁⟩ := hq.cocompact
  refine ⟨closedBall 0 p₁ ∩ ⋂ γ ∈ Γ, {v | b ≤ dist v γ},
    (isCompact_closedBall 0 p₁).inter_right (isClosed_biInter fun γ _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)),
    fun v hv γ hγ => mem_iInter₂.1 hv.2 γ hγ, fun v hv => ?_⟩
  obtain ⟨γ, hγ, hvγ⟩ := hp₁ v
  refine ⟨γ, hγ, mem_closedBall_zero_iff.2 hvγ, mem_iInter₂.2 fun δ hδ => ?_⟩
  show b ≤ dist (v - γ) δ
  rw [← dist_add_right (v - γ) δ γ, sub_add_cancel]
  exact hv _ (Γ.add_mem hδ hγ)

/-- Near each point away from the subgroup the chart is injective. -/
theorem exists_injOn_nhds (hq : IsTorusChart q Γ a ρ R) {v : V} (hv : v ∈ punctured Γ 0) :
    ∃ N ∈ 𝓝 v, InjOn q N := by
  obtain ⟨p, hp, hΓ⟩ := hq.separated
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) q v :=
    hq.contDiffOn.contDiffAt ((isOpen_punctured hΓ (by linarith)).mem_nhds hv)
  have hL : HasFDerivAt q (((LinearEquiv.ofBijective (fderiv ℝ q v : V →ₗ[ℝ] V)
      (hq.bijective_fderiv v hv)).toContinuousLinearEquiv : V ≃L[ℝ] V) : V →L[ℝ] V) v :=
    (hc.differentiableAt (by simp)).hasFDerivAt
  let P := hc.toOpenPartialHomeomorph q hL (by simp)
  exact ⟨P.source, P.open_source.mem_nhds (hc.mem_toOpenPartialHomeomorph_source hL (by simp)),
    fun x hx y hy h => P.injOn hx hy (by simpa only [hc.toOpenPartialHomeomorph_coe hL, P] using h)⟩

/-- Away from balls about the punctures the chart is a local diffeomorphism which is injective at
small distances. -/
theorem exists_isLocalDiffeoCoordinate (hq : IsTorusChart q Γ a ρ R) {p b : ℝ}
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) (hb : 0 < b) (hbp : 2 * b < p) :
    ∃ ρ₁ > 0, IsLocalDiffeoCoordinate q (punctured Γ b) ρ₁ := by
  obtain ⟨K, hK, hKb, hcov⟩ := hq.exists_compact_fundamental b
  have hK0 : K ⊆ punctured Γ 0 := fun v hv γ hγ => hb.trans_le (hKb v hv γ hγ)
  choose N hN hinj using fun v : K => hq.exists_injOn_nhds (hK0 v.2)
  obtain ⟨ρ₁, hρ₁, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun v : K => interior (N v)) (fun _ => isOpen_interior)
    fun v hv => mem_iUnion.2 ⟨⟨v, hv⟩, mem_interior_iff_mem_nhds.2 (hN ⟨v, hv⟩)⟩
  refine ⟨ρ₁, hρ₁, isOpen_punctured hΓ hbp, hq.contDiffOn.mono (punctured_mono hb.le),
    fun v hv => hq.bijective_fderiv v (punctured_mono hb.le hv), fun v hv w _ hd hqw => ?_⟩
  obtain ⟨γ, hγ, hvK⟩ := hcov v fun γ hγ => (hv γ hγ).le
  obtain ⟨x, hx⟩ := hleb _ hvK
  have hper : ∀ u, q (u - γ) = q u := fun u => by
    rw [sub_eq_add_neg]
    exact hq.periodic _ (Γ.neg_mem hγ) u
  refine sub_left_inj.1 (hinj x (interior_subset (hx (mem_ball_self hρ₁)))
    (interior_subset (hx (a := w - γ) ?_)) (by rw [hper, hper, hqw]))
  rwa [mem_ball, dist_sub_right, dist_comm]

/-- Values close to the value of a point away from the punctures are taken close to it. -/
theorem exists_near_preimage (hq : IsTorusChart q Γ a ρ R) {b b' : ℝ} (hb : 0 ≤ b) (hbb : b < b')
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ v ∈ punctured Γ b', ∀ u, dist u (q v) < δ →
      ∃ w ∈ punctured Γ b, dist w v < η ∧ q w = u := by
  obtain ⟨p, hp, hΓ⟩ := hq.separated
  have hq₀ : IsLocalDiffeoCoordinate q (punctured Γ 0) 0 :=
    ⟨isOpen_punctured hΓ (by linarith), hq.contDiffOn, hq.bijective_fderiv,
      fun v _ w _ hd _ => absurd hd dist_nonneg.not_gt⟩
  obtain ⟨K, hK, hKb, hcov⟩ := hq.exists_compact_fundamental b'
  have hK0 : K ⊆ punctured Γ 0 := fun v hv γ hγ => (hb.trans_lt hbb).trans_le (hKb v hv γ hγ)
  have hloc : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∃ δ > 0, ∀ v ∈ N, ∀ u, dist u (q v) < δ →
      ∃ w, q w = u ∧ dist w v < min η (b' - b) := by
    intro x hx
    obtain ⟨O, s, hO, hxO, hs, hsx, hsD⟩ := hq₀.exists_localInverse (hK0 hx)
    have he : (0 : ℝ) < min η (b' - b) / 2 := half_pos (lt_min hη (sub_pos.2 hbb))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO.mem_nhds hxO)
      ((hs.continuousOn.continuousAt (hO.mem_nhds hxO)).preimage_mem_nhds
        (ball_mem_nhds (s (q x)) he)))
    refine ⟨ball x (min η (b' - b) / 2) ∩ q ⁻¹' ball (q x) (δ / 2),
      inter_mem (ball_mem_nhds x he) ((hq.contDiffOn.continuousOn.continuousAt
        ((isOpen_punctured hΓ (by linarith)).mem_nhds (hK0 hx))).preimage_mem_nhds
          (ball_mem_nhds _ (half_pos hδ))), δ / 2, half_pos hδ, fun v hv u hu => ?_⟩
    have huO := hball (mem_ball.2 ((dist_triangle u (q v) (q x)).trans_lt
      (by linarith [mem_ball.1 hv.2])))
    refine ⟨s u, (hsD u huO.1).2, ?_⟩
    have h2 : dist (s u) (s (q x)) < min η (b' - b) / 2 := huO.2
    rw [hsx] at h2
    linarith [dist_triangle_right (s u) v x, mem_ball.1 hv.1]
  choose! N hN δ hδ hw using hloc
  obtain ⟨t, ht, htcov⟩ := hK.elim_nhds_subcover N hN
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ : ∃ δ₀ > 0, ∀ x ∈ t, δ₀ ≤ δ x := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun x hx => hδ x (ht x hx),
        fun x hx => Finset.inf'_le δ hx⟩
  refine ⟨δ₀, hδ₀, fun v hv u hu => ?_⟩
  obtain ⟨γ, hγ, hvK⟩ := hcov v fun γ hγ => (hv γ hγ).le
  obtain ⟨x, hxt, hxN⟩ := mem_iUnion₂.1 (htcov hvK)
  obtain ⟨w, hwu, hwd⟩ := hw x (ht x hxt) (v - γ) hxN u (by
    rw [sub_eq_add_neg, hq.periodic _ (Γ.neg_mem hγ) v]
    exact hu.trans_le (hδ₀le x hxt))
  refine ⟨w + γ, fun γ' hγ' => ?_, ?_, by rw [hq.periodic γ hγ, hwu]⟩
  · have h2 := hv γ' hγ'
    have h3 : dist (w + γ) v < b' - b := by
      rw [show dist (w + γ) v = dist w (v - γ) by rw [← dist_sub_right (w + γ) v γ, add_sub_cancel_right]]
      exact hwd.trans_le (min_le_right _ _)
    linarith [dist_triangle_left v γ' (w + γ)]
  · rw [show dist (w + γ) v = dist w (v - γ) by rw [← dist_sub_right (w + γ) v γ, add_sub_cancel_right]]
    exact hwd.trans_le (min_le_left _ _)

end Topology.IsTorusChart
