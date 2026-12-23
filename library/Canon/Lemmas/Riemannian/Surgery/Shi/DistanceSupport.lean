/-
Upper supports of the cut distance from a point.
-/
import Canon.Lemmas.Riemannian.Geodesic.DistanceBarrier
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime

/-!
# Upper supports of the cut distance

* `Riemannian.Shi.exists_truncDist_support`: where the ball of radius `R` about `p` lies in a
  compact set with `|Rm|² ≤ B`, at each point of cut distance between `r₁` and `R` the cut distance
  has a smooth upper support with `|dφ|² ≤ L` and `Δφ ≤ L`, where `L` depends on the dimension,
  `r₁`, `R` and `B` alone.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- Along a unit geodesic the Ricci curvature is at least `-n √B` where `|Rm|² ≤ B`. -/
theorem IsUnitGeodesicAt.neg_le_ricciAlong {γ : ℝ → M} {s B : ℝ} (h : IsUnitGeodesicAt g γ s)
    (hB : Global.derivSq g 0 (γ s) ≤ B) : -(n * √B) ≤ ricciAlong g γ s := by
  obtain ⟨e, he, J, hsJ, hm, hJ⟩ := h.1
  have hG := isMetricOn_chartMetric g he
  have hx : γ s ∈ e.source := hm hsJ
  set y := e (γ s)
  have hy : y ∈ e.target := e.map_source hx
  set v := deriv (e ∘ γ) s
  have hC : Coord.compSq (chartMetric g.inner e) (Coord.ricComp (chartMetric g.inner e)) y ≤
      (n : ℝ) ^ 2 * B := by
    refine (Coord.compSq_covIter_ricComp_le hG hy 0).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rwa [← Global.derivSq_eq g he hx 0]
  have hv : chartMetric g.inner e y v v = 1 := h.2 e he hx
  have hb := Coord.abs_tensorMap_ric_le hG hy hC v
  rw [hv, mul_one, Coord.tensorMap_apply, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg n)] at hb
  rw [ricciAlong_eq he hm hJ hsJ, Coord.ricci_eq_sum_ric hG hy]
  exact (abs_le.1 hb).1

namespace Shi

/-- **Supports of the cut distance.** -/
theorem exists_truncDist_support (n : ℕ) (B : ℝ) {r₁ R : ℝ} (hr₁ : 0 < r₁) :
    ∃ L, 0 ≤ L ∧ ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (p : M) (K : Set M),
      IsCompact K → ball g p R ⊆ K → (∀ x ∈ K, Global.derivSq g 0 x ≤ B) →
      ∀ x, r₁ < truncDist g p R x → truncDist g p R x < R →
        ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          IsOpen V ∧ Global.chartPt x ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧
          φ (Global.chartPt x) = truncDist g p R x ∧
          (∀ᶠ z in 𝓝 (Global.chartPt x),
            truncDist g p R ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z) ≤ φ z) ∧
          Coord.gradInner (Global.chartG g x) φ φ (Global.chartPt x) ≤ L ∧
          Coord.lap (Global.chartG g x) φ (Global.chartPt x) ≤ L := by
  refine ⟨(n : ℝ) / r₁ + n * √B * |R| + 1, by positivity, fun {M} _ _ _ _ g p K hK hball hB x h₁ h₂ => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set l := truncDist g p R x with hl
  have hR : 0 < R := hr₁.trans (h₁.trans h₂)
  have hl0 : 0 < l := hr₁.trans h₁
  have hlt : ∀ z, truncDist g p R z < R →
      Manifold.riemannianEDist (𝓡 n) p z = ENNReal.ofReal (truncDist g p R z) := fun z hz => by
    have h : Manifold.riemannianEDist (𝓡 n) p z < ENNReal.ofReal R :=
      mem_ball_of_truncDist_lt g p hR.le hz
    have e : truncDist g p R z = (Manifold.riemannianEDist (𝓡 n) p z).toReal := by
      rw [truncDist, min_eq_left h.le]
    rw [e, ENNReal.ofReal_toReal (ne_top_of_lt h)]
  have hle : ∀ z, Manifold.riemannianEDist (𝓡 n) p z ≤ ENNReal.ofReal l →
      truncDist g p R z ≤ l := fun z hz =>
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans hz)).trans_eq
      (ENNReal.toReal_ofReal hl0.le)
  have hKc : IsCompact {z | Manifold.riemannianEDist (𝓡 n) p z ≤ ENNReal.ofReal l} := by
    have e : {z | Manifold.riemannianEDist (𝓡 n) p z ≤ ENNReal.ofReal l} =
        {z | truncDist g p R z ≤ l} := Set.ext fun z => ⟨hle z, fun hz => by
      show Manifold.riemannianEDist (𝓡 n) p z ≤ _
      rw [hlt z (lt_of_le_of_lt hz h₂)]
      exact ENNReal.ofReal_le_ofReal hz⟩
    rw [e]
    exact hK.of_isClosed_subset (isClosed_le (continuous_truncDist g p R) continuous_const)
      fun z hz => hball (mem_ball_of_truncDist_lt g p hR.le (lt_of_le_of_lt hz h₂))
  obtain ⟨γ, δ, hδ, hγ0, hγl, hγ, hγd⟩ := exists_minimal_geodesic g hl0 (hlt x h₂) hKc
  have hgeo : ∀ s ∈ Icc 0 l, IsUnitGeodesicAt g γ s := fun s hs =>
    hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hxe : γ l ∈ e.source := by rw [hγl]; exact mem_chart_source _ x
  obtain ⟨φ, hφs, hφl, hφle, hφg, hφlap⟩ := exists_upperBarrier_edist hr₁ h₁.le hgeo
    (chart_mem_atlas _ x) hxe one_pos
  have hy : e (γ l) = Global.chartPt x := by rw [hγl]; rfl
  rw [hy] at hφl hφle hφg hφlap
  refine ⟨univ, φ, isOpen_univ, mem_univ _, hφs.contDiffOn, hφl, ?_, ?_, ?_⟩
  · filter_upwards [hφle, hφs.continuous.continuousAt.eventually
      (eventually_gt_nhds (show 0 < φ (Global.chartPt x) by rw [hφl]; exact hl0))] with z hz hz0
    rw [hγ0] at hz
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans hz)).trans_eq
      (ENNReal.toReal_ofReal hz0.le)
  · refine hφg.trans_le ?_
    linarith [show 0 ≤ (n : ℝ) / r₁ + n * √B * |R| by positivity]
  have hric : ∀ s ∈ Icc 0 l, -(n * √B) ≤ ricciAlong g γ s := fun s hs => by
    refine (hgeo s hs).neg_le_ricciAlong (hB _ (hball ?_))
    have h := hγd 0 s le_rfl hs.1 hs.2
    rw [hγ0, sub_zero] at h
    show Manifold.riemannianEDist (𝓡 n) p (γ s) < _
    rw [h]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (lt_of_le_of_lt hs.2 h₂)
  have hc := continuousOn_ricciAlong (g := g) fun s hs => (hgeo s hs).1
  have hκ : 0 ≤ (n : ℝ) * √B := by positivity
  have hi₁ : -(n * √B) * r₁ ≤ ∫ s in (0)..r₁, (s / r₁) ^ 2 * ricciAlong g γ s := by
    have h := intervalIntegral.integral_mono_on hr₁.le
      (intervalIntegrable_const (μ := volume) (c := -(n * √B)))
      ((((continuous_id.div_const r₁).pow 2).continuousOn.mul
        (hc.mono (Icc_subset_Icc_right h₁.le))).intervalIntegrable_of_Icc hr₁.le)
      (fun s hs => by
        have h01 : (s / r₁) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg hs.1 hr₁.le)
          ((div_le_one hr₁).2 hs.2)
        have := mul_le_mul_of_nonneg_left (hric s ⟨hs.1, hs.2.trans h₁.le⟩) (sq_nonneg (s / r₁))
        have := mul_le_mul_of_nonneg_right h01 hκ
        simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact (mul_comm _ _).trans_le h
  have hi₂ : -(n * √B) * (l - r₁) ≤ ∫ s in r₁..l, ricciAlong g γ s := by
    have h := intervalIntegral.integral_mono_on h₁.le
      (intervalIntegrable_const (μ := volume) (c := -(n * √B)))
      ((hc.mono (Icc_subset_Icc_left hr₁.le)).intervalIntegrable_of_Icc h₁.le)
      fun s hs => hric s ⟨hr₁.le.trans hs.1, hs.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact (mul_comm _ _).trans_le h
  refine hφlap.trans ?_
  have h1 : ((n : ℝ) - 1) / r₁ ≤ n / r₁ := div_le_div_of_nonneg_right (by linarith) hr₁.le
  have h2 : n * √B * l ≤ n * √B * |R| :=
    mul_le_mul_of_nonneg_left (h₂.le.trans (le_abs_self R)) hκ
  linarith

end Shi

end Riemannian
