/-
Smooth limits of metrics of bounded geometry and diameter on a closed manifold.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ChartLimit
import Canon.Lemmas.Riemannian.Geometrisation.ClosedLimit
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit

/-!
# Closed limits of metrics of bounded geometry

* `Riemannian.exists_diffeomorph_limit`: metrics on a connected manifold `M` with charts of
  a uniform radius at every point, coefficients at least a quarter and bounded with all
  derivatives, and bounded diameters have a subsequence which, pulled back by diffeomorphisms
  from a closed manifold to metrics isometric to them, converges with all derivatives to a Riemannian metric of it.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [ConnectedSpace M]

/-- **Closed limits.** Metrics of bounded geometry and diameter on a connected manifold
have a subsequence converging smoothly after pulling back by diffeomorphisms. -/
theorem exists_diffeomorph_limit
    (gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}
    (hχ : ∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hcentre : ∀ᶠ i in atTop, ∀ p, Metric.ball 0 ρ ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hlow : ∀ᶠ i in atTop, ∀ p, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ∀ v,
      4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (gM i).inner (χ i p).symm y v v)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        ‖iteratedFDeriv ℝ k (chartMetric (gM i).inner (χ i p).symm) y‖ ≤ C)
    {D : ℝ} (hdiam : ∀ᶠ i in atTop, ∀ y z : M,
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) y z ≤ ENNReal.ofReal D) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : TopologicalSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H) (_ : T2Space H)
      (_ : SecondCountableTopology H) (_ : ConnectedSpace H) (_ : CompactSpace H)
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x))
      (gH : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x))
      (Φ : ℕ → H ≃ₘ⟮𝓡 n, 𝓡 n⟯ M),
      StrictMono φ ∧ (∀ k, IsIsometry (gH k) (gM (φ k)) (Φ k)) ∧
        ∀ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H, ∀ y ∈ c.target,
          TendstoNear atTop (fun k => chartMetric (gH k).inner c) (chartMetric g.inner c) y := by
  obtain ⟨p₀⟩ : Nonempty M := inferInstance
  obtain ⟨κ, _, H, _, _, _, _, _, _, φ, g, p, e, ψ, hφ, hg, hlim⟩ :=
    exists_isChartPointedLimit gM (fun _ => p₀) hχ (ρ := fun _ => ρ) (fun _ => hρ)
      (fun _ => hcentre.mono fun i hi q _ => hi q) (fun _ => hlow.mono fun i hi q _ => hi q)
      (fun _ j => (hbound j).imp fun C hC => hC.mono fun i hi q _ => hi q)
  have hdiam' : ∀ᶠ i in atTop, ∀ y z : M,
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨(gM (φ i)).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) y z ≤ ENNReal.ofReal (max D 0) :=
    (hφ.tendsto_atTop.eventually hdiam).mono fun i hi y z =>
      (hi y z).trans (ENNReal.ofReal_le_ofReal (le_max_left D 0))
  have := compactSpace_of_chart_limit g (fun i => gM (φ i)) hlim.mem_maximalAtlas
    hlim.iUnion_source hlim.symm_mem_maximalAtlas hlim.eventually_mem_source
    hlim.tendstoNear_transition hlim.eventually_ne hlim.tendstoNear_metric (le_max_right D 0)
    hdiam' hg p
  have : Nonempty H := ⟨p⟩
  obtain ⟨F, V, -, hV, hF⟩ := exists_isChartApproxAt (M := fun _ => M) (ψ := ψ) (l := atTop)
    (fun b => contMDiffOn_of_mem_maximalAtlas (hlim.mem_maximalAtlas b))
    hlim.eventually_mem_source hlim.tendstoNear_transition isCompact_univ hlim.iUnion_source.ge
  have hFu : ∀ x ∈ (univ : Set H), ∃ b, x ∈ (e b).source ∧ IsChartApproxAt atTop ψ e F b x :=
    fun x hx => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hlim.iUnion_source.symm ▸ mem_univ x :
        x ∈ ⋃ b, (e b).source)
      exact ⟨b, hb, hF x (hV hx) b hb⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_injOn_of_isChartApproxAt hlim.mem_maximalAtlas hlim.symm_mem_maximalAtlas
      hlim.eventually_ne isCompact_univ hFu).and
      (eventually_bijective_mfderiv_of_isChartApproxAt hlim.mem_maximalAtlas
        hlim.symm_mem_maximalAtlas isCompact_univ hFu))
  choose Φ hΦ using fun k =>
    Manifold.exists_diffeomorph_of_injective_immersion
      (fun x => ((hN _ (Nat.le_add_left N k)).2 x (mem_univ x)).1)
      (injOn_univ.1 (hN _ (Nat.le_add_left N k)).1)
      (fun x => ((hN _ (Nat.le_add_left N k)).2 x (mem_univ x)).2.1)
  choose gH hgH using fun k => exists_metric_isIsometry (gM (φ (k + N))) (Φ k)
  refine ⟨fun k => φ (k + N), H, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, g, gH, Φ,
    hφ.comp (strictMono_id.add_const N), hgH, fun c hc y hy => ?_⟩
  obtain ⟨b, hb, h⟩ := hFu (c.symm y) (mem_univ _)
  have hT := tendstoNear_chartMetric_comapForm g (fun i => gM (φ i)) h (hlim.mem_maximalAtlas b)
    hb (fun i => hlim.symm_mem_maximalAtlas i b)
    (hlim.tendstoNear_metric b _ ((e b).map_source hb)) hc (c.map_target hy)
  rw [c.right_inv hy] at hT
  refine hT.comp_tendsto (tendsto_add_atTop_nat N) (Eventually.of_forall fun k => ?_)
  have e : comapForm (F (k + N)) (gM (φ (k + N))) = (gH k).inner := by
    funext z
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [← hΦ k]
    exact hgH k z v w
  rw [e]

end Riemannian
