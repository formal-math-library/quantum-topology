/-
Toponogov's comparison for non-negative sectional curvature.
-/
import Canon.Lemmas.Riemannian.Geodesic.Segment
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Comparison
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SupportFunctions

/-!
# Toponogov's theorem for non-negative curvature

In a complete Riemannian manifold with non-negative sectional curvature the squared distance from
a point is, along every minimal segment, at least as concave as in the plane:
`Riemannian.isNonnegCurved_of_sectionalCurvature_nonneg`.  So the hinge, splitting and volume
ratio results for `LocalModels.IsNonnegCurved` spaces apply to it.
-/

open Set Filter Bundle
open scoped Topology ContDiff Manifold ENNReal

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg IsNonnegCurved)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- A segment is a geodesic of constant speed, defined beyond its ends. -/
theorem exists_geodesic_of_isSeg
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    {γ : ℝ → M} {x y : M} (hγ : IsSeg γ x y) :
    ∃ c : ℝ → M, EqOn c γ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsGeodesicAt g c t ∧
      ∀ e ∈ atlas E M, c t ∈ e.source →
        chartMetric g.inner e (e (c t)) (deriv (e ∘ c) t) (deriv (e ∘ c) t) = dist x y ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set L := dist x y with hL
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · refine ⟨fun _ => x, fun t ht => (dist_eq_zero.1 ?_).symm, fun t _ => ⟨?_, fun e _ _ => ?_⟩⟩
    · rw [dist_comm, hγ.dist_left ht, ← h0, mul_zero]
    · refine ⟨chartAt E x, chart_mem_atlas E x, univ, mem_univ t,
        fun _ _ => mem_chart_source E x, ⟨isOpen_univ, fun _ _ => (chartAt E x).map_source
          (mem_chart_source E x), fun s _ => ?_, fun s _ => ?_⟩⟩
      · simp only [Function.comp_def, deriv_const]
        exact hasDerivAt_const s _
      · simp only [Function.comp_def, deriv_const', ← christoffelCLM_apply, map_zero,
          neg_zero]
        exact hasDerivAt_const s _
    · simp [hL, ← h0, Function.comp_def]
  have hmem : ∀ s, 0 ≤ s → s ≤ L → s / L ∈ Icc (0 : ℝ) 1 := fun s hs hs' =>
    ⟨div_nonneg hs h0.le, (div_le_one h0).2 hs'⟩
  have hσ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      Manifold.riemannianEDist 𝓘(ℝ, E) (γ (s / L)) (γ (t / L)) = ENNReal.ofReal (t - s) := by
    intro s t hs hst ht
    rw [hd, hγ.2.2 _ (hmem s hs (hst.trans ht)) _ (hmem t (hs.trans hst) ht), ← sub_div, abs_div,
      abs_of_pos h0, ← hL, div_mul_cancel₀ _ h0.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  obtain ⟨η, δ, hδ, hη, he⟩ := exists_geodesic_of_isometric g (σ := fun s => γ (s / L)) h0 hσ
  refine ⟨fun s => η (L * s), fun t ht => ?_, fun t ht => ?_⟩
  · have := he (x := L * t) ⟨mul_nonneg h0.le ht.1, mul_le_of_le_one_right h0.le ht.2⟩
    simp only at this
    rwa [mul_div_cancel_left₀ t h0.ne'] at this
  have hLt : L * t ∈ Ioo (-δ) (L + δ) :=
    ⟨by linarith [mul_nonneg h0.le ht.1], by linarith [mul_le_of_le_one_right h0.le ht.2]⟩
  obtain ⟨⟨e, hea, J, htJ, hm, hJ⟩, hspeed⟩ := hη _ hLt
  refine ⟨⟨e, hea, (fun s => L * s) ⁻¹' J, htJ, fun s hs => hm hs, (hJ.comp_mul L).1⟩,
    fun e' he' hs => ?_⟩
  rw [show (e' ∘ fun s => η (L * s)) = fun s => (e' ∘ η) (L * s) from rfl,
    deriv_comp_mul_left L (e' ∘ η) t]
  simp only [map_smul, smul_apply, smul_eq_mul, hspeed e' he' hs]
  ring

/-- In a proper Riemannian manifold any two points are joined by a segment. -/
theorem exists_isSeg [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (x y : M) : ∃ γ, IsSeg γ x y := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hK' : IsCompact {z | Manifold.riemannianEDist 𝓘(ℝ, E) x z ≤
      ENNReal.ofReal (dist x y)} := by
    simp_rw [hd, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm x]
    exact isCompact_closedBall x _
  obtain ⟨σ, h0, h1, hσ⟩ := exists_isometric_segment g dist_nonneg (hd x y) hK'
  have hσd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ dist x y → dist (σ s) (σ t) = t - s :=
    fun s t hs hst ht => (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (sub_nonneg.2 hst)).1
      ((hd _ _).symm.trans (hσ s t hs hst ht))
  refine ⟨fun s => σ (s * dist x y), by simp [h0], by simp [h1], fun s hs t ht => ?_⟩
  have key : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      dist (σ (a * dist x y)) (σ (b * dist x y)) = (b - a) * dist x y := fun a b ha hb hab => by
    rw [hσd _ _ (mul_nonneg ha.1 dist_nonneg) (mul_le_mul_of_nonneg_right hab dist_nonneg)
      (mul_le_of_le_one_left dist_nonneg hb.2), sub_mul]
  rcases le_total s t with h | h
  · rw [key s t hs ht h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [dist_comm, key t s ht hs h, abs_of_nonneg (sub_nonneg.2 h)]

/-- **Toponogov's theorem** for non-negative sectional curvature, in the form of the comparison
inequality of squared distances. -/
theorem isNonnegCurved_of_sectionalCurvature_nonneg [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v) :
    IsNonnegCurved M := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hseg := exists_isSeg g hd
  refine _root_.LocalModels.isNonnegCurved_of_upperSupport hseg fun γ x y hγ p t ht ε hε => ?_
  obtain ⟨η, hη⟩ := hseg p (γ t)
  obtain ⟨c, hc, hcg⟩ := exists_geodesic_of_isSeg g hd hη
  obtain ⟨c', hc', hcg'⟩ := exists_geodesic_of_isSeg g hd hγ
  obtain ⟨⟨e, hea, J, htJ, hm, hJ⟩, hspeed⟩ := hcg' t (Ioo_subset_Icc_self ht)
  have hct : c 1 = c' t := by
    rw [hc (right_mem_Icc.2 zero_le_one), hη.2.1, hc' (Ioo_subset_Icc_self ht)]
  have h0 : c 0 = p := (hc (left_mem_Icc.2 zero_le_one)).trans hη.1
  obtain ⟨a, ha⟩ := exists_upperSupport_sq_dist g hd hK (fun s hs => (hcg s hs).1) hea htJ hm hJ
    hct (by
      have := (hcg 1 (right_mem_Icc.2 zero_le_one)).2 e hea (hct.symm ▸ hm htJ)
      rw [hct] at this
      rw [this, h0, hc' (Ioo_subset_Icc_self ht)]) hε
  refine ⟨a, ?_⟩
  rw [h0, hspeed e hea (hm htJ), hc' (Ioo_subset_Icc_self ht)] at ha
  filter_upwards [ha, Icc_mem_nhds ht.1 ht.2] with s hs hsI
  rwa [hc' hsI] at hs

/-- In a complete manifold whose distance is the Riemannian one, closed balls are compact. -/
theorem properSpace_of_isComplete (hg : IsComplete g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y)) :
    ProperSpace M := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine ⟨fun p r => ?_⟩
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.2 hr]
    exact isCompact_empty
  · convert isCompact_setOf_riemannianEDist_le g hg p r using 1
    ext z
    simp [hd, dist_comm z p, ENNReal.ofReal_le_ofReal_iff hr]

end Riemannian
