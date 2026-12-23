/-
Charts of uniform size about the points of bounded curvature of kappa solutions.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalSegments
import Canon.Lemmas.Riemannian.Global.SmoothChart
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.ScaledBounds
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Ricci
import Canon.Lemmas.Riemannian.Tensor.RicciDeriv

/-!
# Charts of uniform size on kappa solutions

About a point near which the scalar curvature is at most `A` at the time `0`, a kappa solution is
read in a chart of a size depending only on `A` and `κ` as a flow with all derivatives bounded,
and the short geodesics of the last time are segments of the manifold.

* `Riemannian.riemannianEDist_geodesic_eq`: short geodesics are segments.
* `Riemannian.KappaSolutions.exists_uniform_normal_chart`: the chart.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space compSq covIter ricComp)

/-- **Short geodesics are segments.** Where every point of a geodesic is the centre of a normal
map that is injective on a ball of radius above its length, it realises the distances between its
points. -/
theorem riemannianEDist_geodesic_eq {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {χ : OpenPartialHomeomorph (Space n) M} (hχ : χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {U : Set (Space n)} (hU : U ⊆ χ.source) {c : ℝ → Space n} {J : Set ℝ}
    (hc : IsGeodesicOn (chartMetric h.inner χ.symm) U c J)
    (hg : IsMetricOn (chartMetric h.inner χ.symm) U) (hJp : IsPreconnected J)
    (hJ : Icc (0 : ℝ) 1 ⊆ J) {r ι : ℝ} (hι : ι ≤ r)
    (hσ : √(chartMetric h.inner χ.symm (c 0) (deriv c 0) (deriv c 0)) < ι)
    (hpts : ∀ u ∈ Icc (0 : ℝ) 1,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
       IsCompact {y | Manifold.riemannianEDist (𝓡 n) (χ (c u)) y ≤ ENNReal.ofReal r}) ∧
      ∃ ψ, IsNormalMapOn h (χ (c u)) r ψ ∧ InjOn ψ (Metric.ball 0 ι))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (χ (c s)) (χ (c t)) =
      ENNReal.ofReal ((t - s) * √(chartMetric h.inner χ.symm (c 0) (deriv c 0) (deriv c 0))) := by
  set g := chartMetric h.inner χ.symm
  set σ := √(g (c 0) (deriv c 0) (deriv c 0))
  obtain ⟨hK, ψ, hψ, hinj⟩ := hpts s hs
  have h0 : (0 : ℝ) ∈ J := hJ (left_mem_Icc.2 zero_le_one)
  have hnn : 0 ≤ g (c 0) (deriv c 0) (deriv c 0) := by
    rcases eq_or_ne (deriv c 0) 0 with h1 | h1
    · simp [h1]
    · exact (hg.pos _ (hc.mem 0 h0) _ h1).le
  have key := hψ.riemannianEDist_eq hK hι hinj (γ := fun u => χ (c (u + s))) (sub_pos.2 hst)
    (fun u hu => (isGeodesicAt_of_parametrisation hχ hU hc hg
      (hJ (show u + s ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [hu.1, hs.1], by linarith [hu.2, ht.2]⟩))).1.comp_add_const)
    (by simp) (Real.sqrt_nonneg (g (c 0) (deriv c 0) (deriv c 0)))
    (fun e he hpe => by
      have h2 := (isGeodesicAt_of_parametrisation hχ hU hc hg (hJ hs)).2 e he hpe
      have hd : deriv (e ∘ fun u => χ (c (u + s))) 0 = deriv (e ∘ χ ∘ c) s := by
        rw [show (e ∘ fun u => χ (c (u + s))) = fun u => (e ∘ χ ∘ c) (u + s) from rfl,
          deriv_comp_add_const, zero_add]
      rw [hd, h2, ← hc.speed_eq hg hJp h0 (hJ hs), Real.sq_sqrt hnn])
    (lt_of_le_of_lt (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith [ht.2, hs.1])) hσ)
  simpa using key

namespace KappaSolutions

/-- **The chart.** Its size, the radius `ρ'` within which geodesics are segments and the bounds
depend only on `A` and `κ`. -/
theorem exists_uniform_normal_chart {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) :
    ∃ (ρ ρ' : ℝ) (C D : ℕ → ℝ), 0 < ρ' ∧ ρ' ≤ ρ ∧ ρ ≤ 1 / 4 ∧
      ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
        [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
          (fun x : M => TangentSpace (𝓡 3) x)}, IsKappaSolution κ g →
        ∀ p : M, (∀ x ∈ ball (g 0) p 2, Global.scal (g 0) x ≤ A) →
        ∃ χ : OpenPartialHomeomorph (Space 3) M,
          Coord.IsFlowOn (fun t => chartMetric (g t).inner χ.symm) (Iic 0) (Metric.ball 0 ρ) ∧
          (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ v,
            1 / 2 * ‖v‖ ^ 2 ≤ chartMetric (g 0).inner χ.symm y v v) ∧
          (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ j,
            ‖iteratedFDeriv ℝ j (chartMetric (g 0).inner χ.symm) y‖ ≤ C j) ∧
          (∀ j, ∀ t ≤ (0 : ℝ), ∀ y ∈ Metric.ball (0 : Space 3) ρ,
            compSq (chartMetric (g t).inner χ.symm) (covIter (chartMetric (g t).inner χ.symm) j
              (ricComp (chartMetric (g t).inner χ.symm))) y ≤ D j) ∧
          (∀ t ≤ (0 : ℝ), ∀ y ∈ Metric.ball (0 : Space 3) ρ,
            (Coord.ricMatrix (chartMetric (g t).inner χ.symm) y).PosSemidef) ∧
          Coord.scal (chartMetric (g 0).inner χ.symm) 0 = Global.scal (g 0) p ∧
          χ 0 = p ∧
          (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ z ∈ Metric.ball (0 : Space 3) ρ,
            (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
              ⟨(g 0).toRiemannianMetric⟩
            Manifold.riemannianEDist (𝓡 3) (χ y) (χ z) ≤ ENNReal.ofReal (2 * dist y z))) ∧
          ∀ c J, IsGeodesicOn (chartMetric (g 0).inner χ.symm) (Metric.ball 0 ρ') c J →
            IsPreconnected J → Icc (0 : ℝ) 1 ⊆ J → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
              s < t →
              (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
                ⟨(g 0).toRiemannianMetric⟩
              Manifold.riemannianEDist (𝓡 3) (χ (c s)) (χ (c t)) = ENNReal.ofReal ((t - s) *
                √(chartMetric (g 0).inner χ.symm (c 0) (deriv c 0) (deriv c 0)))) := by
  obtain ⟨C₀, hC₀⟩ := exists_derivSq_le_of_scal_le A
  obtain ⟨a₁, ha₁, hchart⟩ := exists_normalChart 3
  obtain ⟨a₂, ha₂, hinj⟩ := exists_injOn_isNormalMapOn 3
  choose D hD0 hD using fun j => Coord.exists_compSq_covIter_ricComp_le 3 j
  set a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  set r := min (1 / 4 : ℝ) (min (a / (|C₀ 0| + 1)) (1 / (2 * A + 1)))
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hCr : C₀ 0 * r ^ 4 ≤ a := by
    have h1 : r * (|C₀ 0| + 1) ≤ a := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : r ^ 4 ≤ r := pow_le_of_le_one hr.le (by linarith) (by norm_num)
    calc C₀ 0 * r ^ 4 ≤ (|C₀ 0| + 1) * r :=
          mul_le_mul ((le_abs_self _).trans (by linarith)) h2 (by positivity) (by positivity)
      _ ≤ a := by linarith
  have hAr : √3 * A * (r / 8) ^ 2 ≤ 1 := by
    have h1 : r * (2 * A + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : √3 ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by norm_num)
    have h3 : (r / 8) ^ 2 ≤ r := by nlinarith
    nlinarith [mul_le_mul (mul_le_mul_of_nonneg_right h2 hA) h3 (sq_nonneg _) (by positivity)]
  set v := κ * (r / 8) ^ 3
  obtain ⟨ι, hι, hιr, C, hchart⟩ :=
    hchart r C₀ v hr (by positivity) (hCr.trans (min_le_left _ _))
  obtain ⟨ι', hι', hιr', hinj⟩ := hinj r C₀ v hr (by positivity) (hCr.trans (min_le_right _ _))
  set K := max 1 (3 * C 1)
  have hK : 1 ≤ K := le_max_left _ _
  set ρ' := min ι (min (ι' / 10) (1 / (80 * K)))
  refine ⟨ι, ρ', C, fun j => D j * C₀ j,
    lt_min hι (lt_min (by positivity) (by positivity)), min_le_left _ _, hιr.trans hr4,
    fun {M} _ _ _ _ _ _ _ g h p hpA => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g 0).toRiemannianMetric⟩
  have hcpt : ∀ (b : M) R, IsCompact {y | Manifold.riemannianEDist (𝓡 3) b y ≤ ENNReal.ofReal R} :=
    fun b R => isCompact_setOf_riemannianEDist_le (g 0) (h.isComplete 0 le_rfl) b R
  have hderiv := hC₀ h p hpA
  -- bounded geometry at the points within `1/2` of `p`
  have hball : ∀ b, Manifold.riemannianEDist (𝓡 3) p b ≤ ENNReal.ofReal (1 / 2) →
      (∀ m x, Manifold.riemannianEDist (𝓡 3) b x < ENNReal.ofReal r →
        Global.derivSq (g 0) m x ≤ C₀ m) ∧
      ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) b (r / 8)) := by
    intro b hb
    have hsub : ∀ {R R' : ℝ}, 0 ≤ R → 1 / 2 + R ≤ R' → ∀ x,
        Manifold.riemannianEDist (𝓡 3) b x < ENNReal.ofReal R → x ∈ ball (g 0) p R' :=
      fun {R R'} hR hRR x hx => by
        refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := b)) ?_
        refine lt_of_lt_of_le (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb) hb hx) ?_
        rw [← ENNReal.ofReal_add (by norm_num) hR]
        exact ENNReal.ofReal_le_ofReal hRR
    exact ⟨fun m x hx => hderiv 0 le_rfl x (hsub hr.le (by linarith) x hx) m,
      h.volume_le_of_scal_le (by positivity)
        (fun x hx => hpA x (hsub (by positivity) (by linarith) x hx)) hAr⟩
  obtain ⟨hp1, hp2⟩ := hball p (by rw [Manifold.riemannianEDist_self]; exact bot_le)
  obtain ⟨χ, hχ, hsrc, hχ0, -, hb⟩ := hchart M (g 0) p (hcpt p r) hp1 hp2
  have h0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) ι := Metric.mem_ball_self hι
  have hflow : Coord.IsFlowOn (fun t => chartMetric (g t).inner χ.symm) (Iic 0) (Metric.ball 0 ι) := by
    have h1 := h.flow.isFlowOn_of_mem_maximalAtlas hχ
    rwa [OpenPartialHomeomorph.symm_target, hsrc] at h1
  have hlip : ∀ y ∈ Metric.ball (0 : Space 3) ι, ∀ z ∈ Metric.ball (0 : Space 3) ι,
      Manifold.riemannianEDist (𝓡 3) (χ y) (χ z) ≤ ENNReal.ofReal (2 * dist y z) :=
    fun y hy z hz => riemannianEDist_le_of_chartMetric_segment (g 0) hχ (by positivity)
      (((convex_ball _ _).segment_subset hy hz).trans hsrc.ge) fun w hw =>
        ((hb w ((convex_ball _ _).segment_subset hy hz hw)).1 (z - y)).2.trans (by
          rw [dist_comm, dist_eq_norm, mul_pow]
          nlinarith [sq_nonneg ‖z - y‖])
  have hnear : ∀ y ∈ Metric.ball (0 : Space 3) ι,
      Manifold.riemannianEDist (𝓡 3) p (χ y) ≤ ENNReal.ofReal (1 / 2) := fun y hy => by
    rw [← hχ0]
    refine (hlip 0 h0 y hy).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [dist_comm]
    linarith [(Metric.mem_ball.1 hy).le, hιr]
  have hmem1 : ∀ y ∈ Metric.ball (0 : Space 3) ι, χ y ∈ ball (g 0) p 1 := fun y hy =>
    (hnear y hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))
  refine ⟨χ, hflow, fun y hy w => ((hb y hy).1 w).1, fun y hy j => (hb y hy).2 j,
    fun j t ht y hy => ?_, fun t ht y hy => ?_, ?_, hχ0, hlip, fun c J hc hJp hJ s hs t ht hst => ?_⟩
  · refine (hD j _ _ _ hflow ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩ t
      (mem_Iic.2 ht) y hy).trans (mul_le_mul_of_nonneg_left ?_ (hD0 j))
    have hy' : y ∈ χ.source := hsrc.ge hy
    refine le_of_eq_of_le ?_ (hderiv t ht (χ y) (hmem1 y hy) j)
    rw [Global.derivSq_eq_of_mem_maximalAtlas (g t) hχ (show χ y ∈ χ.symm.source from
      χ.map_source hy'), χ.left_inv hy']
  · have hy' : y ∈ χ.symm.target := hsrc.ge hy
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Coord.isSymm_ricMatrix (hflow.isMetricOn t) hy
    · have h2 := (h.nonneg t ht).ricciTensor_nonneg (χ.symm.symm y)
        (mfderiv (𝓡 3) (𝓡 3) χ.symm.symm y (WithLp.toLp 2 u))
      rw [ricciTensor_mfderiv_symm (g t) hχ hy' (WithLp.toLp 2 u) (WithLp.toLp 2 u),
        Coord.ricci_eq_sum_ric (hflow.isMetricOn t) hy] at h2
      refine h2.trans_eq ?_
      simpa [Coord.ricMatrix] using
        (Coord.dotProduct_mulVec_eq_sum (Coord.ricMatrix (chartMetric (g t).inner χ.symm) y) u).symm
  · set e := chartAt (Space 3) p
    have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ _
    have h0s : (0 : Space 3) ∈ χ.symm.target := hsrc.ge h0
    have h0e : χ.symm.symm 0 ∈ e.source := by
      rw [OpenPartialHomeomorph.symm_symm, hχ0]
      exact mem_chart_source _ _
    obtain ⟨hτ, hpb⟩ := chartData_of_mem_maximalAtlas (g 0) hχ he h0s h0e
    rw [Coord.scal_pullback (hflow.isMetricOn 0) (isMetricOn_chartMetric (g 0) he) h0
      (e.map_source h0e) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hpb]
    simp only [Function.comp_apply, OpenPartialHomeomorph.symm_symm, hχ0]
    exact (Global.scal_eq (g := g 0) he (mem_chart_source _ p)).symm
  · have hsub : Metric.ball (0 : Space 3) ρ' ⊆ Metric.ball 0 ι :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hg : IsMetricOn (chartMetric (g 0).inner χ.symm) (Metric.ball 0 ρ') :=
      ⟨Metric.isOpen_ball, (hflow.isMetricOn 0).contDiffOn.mono hsub, (hflow.isMetricOn 0).symm,
        fun y hy => (hflow.isMetricOn 0).pos y (hsub hy)⟩
    have hΓ : ∀ y ∈ Metric.ball (0 : Space 3) ρ', ∀ w : Space 3,
        ‖christoffel (chartMetric (g 0).inner χ.symm) y w w‖ ≤ K * ‖w‖ ^ 2 := fun y hy w => by
      have hD1 := (hb y (hsub hy)).2 1
      rw [norm_iteratedFDeriv_one] at hD1
      refine (Coord.norm_christoffel_le ((hflow.isMetricOn 0).isInvertible (hsub hy))
        (fun u => ((hb y (hsub hy)).1 u).1) hD1 w w).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hρ'1 : ρ' ≤ ι' / 10 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ'2 : 80 * K * ρ' ≤ 1 :=
      (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
    have hσ := hc.speed_le_of_norm_le hg hJp hJ
      (fun y hy w => by linarith [((hb y (hsub hy)).1 w).1])
      (fun y hy w => ((hb y (hsub hy)).1 w).2) hK hΓ (ρ := ρ')
      (le_min hι.le (le_min (by positivity) (by positivity))) (by linarith [hρ'2])
      (fun u hu => (mem_ball_zero_iff.1 (hc.mem u (hJ hu))).le)
    refine riemannianEDist_geodesic_eq hχ (hsub.trans hsrc.ge) hc hg hJp hJ hιr'
      (hσ.trans_lt (by linarith)) (fun u hu => ⟨hcpt _ r, ?_⟩) hs ht hst
    obtain ⟨ψ, hψ⟩ := exists_isNormalMapOn (g 0) (χ (c u)) (hcpt _ r)
    obtain ⟨h1, h2⟩ := hball (χ (c u)) (hnear _ (hsub (hc.mem u (hJ hu))))
    exact ⟨ψ, hψ, hinj M (g 0) (χ (c u)) ψ hψ (hcpt _ r) h1 h2⟩

end KappaSolutions

end Riemannian
