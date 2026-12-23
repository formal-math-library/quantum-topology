/-
Pointed limits of Riemannian metrics with bounded geometry.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Geometrisation.ApproximateMetric
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.LimitConnected
import Canon.Lemmas.Riemannian.Geometrisation.UniformCharts

/-!
# Pointed limits of metrics with bounded geometry

Let metrics `gM i` with base points `x i` on a connected manifold have, at each point at distance
less than `m` from the base point, a parametrisation by the ball of radius `ρ m` in which the
coefficients are at least a quarter of the Euclidean ones and are bounded with all derivatives.

* `Riemannian.IsChartPointedLimit`: charts of a pointed Riemannian manifold to which
  parametrisations
  converge, with the changes of parametrisation and the coefficients.
* `Riemannian.exists_isChartPointedLimit`: a subsequence has a complete connected pointed limit.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Parametrisation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  {χ χ' : OpenPartialHomeomorph E M} (hχ : χ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)

include hχ in
/-- A bound on the speed of a segment in a parametrisation bounds the distance of its ends. -/
theorem riemannianEDist_le_of_chartMetric_segment {y y' : E} {b : ℝ} (hb : 0 ≤ b)
    (hseg : segment ℝ y y' ⊆ χ.source)
    (h : ∀ w ∈ segment ℝ y y', chartMetric g.inner χ.symm w (y' - y) (y' - y) ≤ b ^ 2) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (χ y) (χ y') ≤ ENNReal.ofReal b := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine Manifold.riemannianEDist_le_of_segment (fun w hw =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_source.mem_nhds (hseg hw))).of_le (by simp)) fun w hw => ?_
  rw [enorm_tangentSpace_eq g]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨hb, h w hw⟩)

include hχ in
/-- Where the coefficients are at least a quarter of the Euclidean ones, the image of a closed
ball contains the ball of half the radius about the image of the centre. -/
theorem mem_image_closedBall_of_riemannianEDist_lt [FiniteDimensional ℝ E] [T2Space M] {y : E}
    {s : ℝ} (hs : 0 < s) (hsrc : Metric.closedBall y s ⊆ χ.source)
    (hlow : ∀ w ∈ Metric.closedBall y s, ∀ v,
      4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric g.inner χ.symm w v v) {q : M}
    (hq : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) (χ y) q < ENNReal.ofReal (s / 2)) :
    q ∈ χ '' Metric.closedBall y s := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine Manifold.exists_eq_of_riemannianEDist_lt (c := 2⁻¹) hs (by norm_num) hsrc
    (fun w hw => ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_source.mem_nhds (hsrc hw))).mdifferentiableAt (by simp))
    ((contMDiffOn_of_mem_maximalAtlas hχ).of_le (by simp)) (fun w hw v => ?_)
    (by rwa [show (2⁻¹ : ℝ) * s = s / 2 by ring])
  rw [enorm_tangentSpace_eq g, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans (hlow w hw v)))
  ring

include hχ in
/-- A change between parametrisations is smooth and pulls the coefficients back to the
coefficients. -/
theorem pullsBackNear_transition (hχ' : χ'.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E}
    (hy : y ∈ χ.source) (hy' : χ y ∈ χ'.target) :
    ContDiffAt ℝ ∞ (χ'.symm ∘ χ) y ∧
      PullsBackNear (chartMetric g.inner χ.symm) (chartMetric g.inner χ'.symm) (χ'.symm ∘ χ) y := by
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hχ' hy').comp y
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_source.mem_nhds hy))), ?_⟩
  filter_upwards [χ.open_source.mem_nhds hy,
    (χ.continuousAt hy).preimage_mem_nhds (χ'.open_target.mem_nhds hy')] with z hz hz'
  intro u v
  rw [chartMetric_eq_bilinearComp_of_pullback g.inner g.inner (f := id) (c := χ.symm)
    (P := χ'.symm) (mdifferentiable_of_mem_maximalAtlas hχ)
    (mdifferentiable_of_mem_maximalAtlas hχ') hz hz' mdifferentiableAt_id
    fun v w => by rw [mfderiv_id]; rfl]
  rfl

/-- In a connected manifold all distances are finite. -/
theorem riemannianEDist_ne_top_of_preconnected [PreconnectedSpace M] (p q : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) p q ≠ ⊤ := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  have hnear : ∀ a : M, ∀ᶠ b in 𝓝 a, Manifold.riemannianEDist 𝓘(ℝ, E) a b ≠ ⊤ := fun a =>
    (eventually_riemannianEDist_lt 𝓘(ℝ, E) a ENNReal.zero_lt_top).mono fun b hb => hb.ne
  have hclopen : IsClopen {b | Manifold.riemannianEDist 𝓘(ℝ, E) p b ≠ ⊤} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_),
      isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
    · filter_upwards [hnear a] with b hb hb'
      refine ha (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hb', hb⟩) ?_)
      rw [Manifold.riemannianEDist_comm (x := a) (y := b)]
      exact Manifold.riemannianEDist_triangle
    · filter_upwards [hnear a] with b hb
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) Manifold.riemannianEDist_triangle
  exact (hclopen.eq_univ ⟨p, by simp [Manifold.riemannianEDist_self]⟩).ge (mem_univ q)

end Parametrisation

variable {κ : Type*} {n : ℕ} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The pointed manifold `(H, g, p)` is the limit of the `(M, gM i, x i)`: its charts `e b` are the
limits of parametrisations `ψ i b` of `M`, the changes of parametrisation and the coefficients of
the metrics converge with all derivatives, distinct points stay distinct, every point stays at
bounded distance from the base points, and these are the images of `p`. -/
structure IsChartPointedLimit
    (gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : ℕ → M)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x)) (p : H)
    (e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)))
    (ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M) : Prop where
  /-- The charts of the limit are smooth. -/
  mem_maximalAtlas : ∀ a, e a ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H
  /-- The charts cover the limit. -/
  iUnion_source : ⋃ b, (e b).source = univ
  /-- The parametrisations are smooth. -/
  symm_mem_maximalAtlas : ∀ i a, (ψ i a).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M
  /-- They are eventually defined near each parameter. -/
  eventually_mem_source : ∀ b, ∀ z ∈ (e b).target, ∀ᶠ q in atTop ×ˢ 𝓝 z, q.2 ∈ (ψ q.1 b).source
  /-- The changes of parametrisation converge to those of the charts. -/
  tendstoNear_transition : ∀ a b y, y ∈ (e a).source → y ∈ (e b).source →
    (∀ᶠ q in atTop ×ˢ 𝓝 (e b y), ψ q.1 b q.2 ∈ (ψ q.1 a).target) ∧
      TendstoNear atTop (fun i w => (ψ i a).symm (ψ i b w)) (e a ∘ (e b).symm) (e b y)
  /-- Distinct points of the limit are eventually parametrised apart. -/
  eventually_ne : ∀ a c, ∀ z ∈ (e a).target, ∀ z' ∈ (e c).target,
    (e a).symm z ≠ (e c).symm z' →
      ∀ᶠ q in atTop ×ˢ 𝓝 (z, z'), ψ q.1 a q.2.1 ≠ ψ q.1 c q.2.2
  /-- The coefficients converge to those of the limit. -/
  tendstoNear_metric : ∀ a, ∀ z ∈ (e a).target, TendstoNear atTop
    (fun i => chartMetric (gM i).inner (ψ i a).symm) (chartMetric g.inner (e a)) z
  /-- The base point of the limit is parametrised onto the base points. -/
  exists_base : ∃ o, p ∈ (e o).source ∧ ∀ᶠ i in atTop, ψ i o (e o p) = x i
  /-- Each parameter stays at bounded distance from the base points. -/
  eventually_mem_ball : ∀ a, ∀ z ∈ (e a).target,
    ∃ R, ∀ᶠ q in atTop ×ˢ 𝓝 z, ψ q.1 a q.2 ∈ ball (gM q.1) (x q.1) R

variable [T2Space M] [PreconnectedSpace M]
  (gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : ℕ → M)

omit [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] in
/-- **Pointed limits of metrics with bounded geometry.** A subsequence of metrics with charts of
uniform size on each ball about the base points, with coefficients at least a quarter and bounded
with all derivatives, has a complete connected pointed limit. -/
theorem exists_isChartPointedLimit
    {χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}
    (hχ : ∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {ρ : ℕ → ℝ}
    (hρ : ∀ m, 0 < ρ m)
    (hcentre : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (gM i) (x i) m,
      Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hlow : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (gM i) (x i) m,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m), ∀ v,
        4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (gM i).inner (χ i p).symm y v v)
    (hbound : ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (gM i) (x i) m,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m),
        ‖iteratedFDeriv ℝ k (chartMetric (gM i).inner (χ i p).symm) y‖ ≤ C) :
    ∃ (κ : Type) (_ : Countable κ) (H : Type) (_ : TopologicalSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) H) (_ : IsManifold (𝓡 n) ∞ H) (_ : T2Space H)
      (_ : SecondCountableTopology H) (_ : ConnectedSpace H) (φ : ℕ → ℕ)
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x)) (p : H)
      (e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)))
      (ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M),
      StrictMono φ ∧ IsComplete g ∧
        IsChartPointedLimit (fun i => gM (φ i)) (fun i => x (φ i)) g p e ψ := by
  classical
  let inst : ∀ _ : ℕ, MetricSpace M := fun i =>
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
    haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle (gM i)
    haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    letI := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    EMetricSpace.toMetricSpace fun p q => riemannianEDist_ne_top_of_preconnected (gM i) p q
  let dR : ℕ → M → M → ℝ≥0∞ := fun i p q =>
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) p q
  have hed : ∀ i p q, ENNReal.ofReal ((inst i).dist p q) = dR i p q := fun i p q =>
    (@edist_dist M (inst i).toPseudoMetricSpace p q).symm
  have hle : ∀ i p q b, 0 ≤ b → dR i p q ≤ ENNReal.ofReal b → (inst i).dist p q ≤ b :=
    fun i p q b hb h => (ENNReal.ofReal_le_ofReal_iff hb).1 ((hed i p q).trans_le h)
  have hlt : ∀ i p q b, (inst i).dist p q < b → dR i p q < ENNReal.ofReal b :=
    fun i p q b h => (hed i p q).symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      ((@dist_nonneg M (inst i).toPseudoMetricSpace p q).trans_lt h)).2 h)
  have hball : ∀ i p r, p ∈ @Metric.ball M (inst i).toPseudoMetricSpace (x i) r →
      p ∈ ball (gM i) (x i) r := fun i p r hp =>
    hlt i _ _ _ (lt_of_eq_of_lt (@dist_comm M (inst i).toPseudoMetricSpace _ _) hp)
  have hseg : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ @Metric.ball M (inst i).toPseudoMetricSpace (x i) m,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m),
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m), ∀ b > 0,
        (∀ w ∈ segment ℝ y y',
            chartMetric (gM i).inner (χ i p).symm w (y' - y) (y' - y) ≤ b ^ 2) →
          (inst i).dist (χ i p y) (χ i p y') ≤ b := fun m =>
    (hcentre m).mono fun i hi p hp y hy y' hy' b hb h => hle i _ _ b hb.le
      (riemannianEDist_le_of_chartMetric_segment (gM i) (hχ i p) hb.le
        (((convex_ball 0 (ρ m)).segment_subset hy hy').trans (hi p (hball i p _ hp)).1) h)
  have hlip : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ p ∈ @Metric.ball M (inst i).toPseudoMetricSpace (x i) m,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m),
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m),
        (inst i).dist (χ i p y) (χ i p y') ≤ C * ‖y - y'‖ := fun m => by
    obtain ⟨C, hC⟩ := hbound m 0
    refine ⟨√|C| + 1, ?_⟩
    filter_upwards [hC, hseg m] with i h1 h2 p hp y hy y' hy'
    exact @LimitSpace.dist_le_of_segment_bound (EuclideanSpace ℝ (Fin n)) _ _ M
      (inst i).toPseudoMetricSpace (χ i p) (chartMetric (gM i).inner (χ i p).symm) y y' C
      (fun w hw => by
        simpa only [norm_iteratedFDeriv_zero] using h1 p (hball i p _ hp) w
          ((convex_ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m)).segment_subset hy hy' hw))
      (h2 p hp y hy y' hy')
  have hinner : ∀ m : ℕ, ∀ᶠ i in atTop,
      ∀ p ∈ @Metric.ball M (inst i).toPseudoMetricSpace (x i) m, ∀ y s, 0 < s →
      Metric.closedBall y s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ m) →
        @Metric.ball M (inst i).toPseudoMetricSpace (χ i p y) (s / 2) ⊆
          χ i p '' Metric.closedBall y s := fun m =>
    ((hcentre m).and (hlow m)).mono fun i hi p hp y s hs hsub q hq =>
      mem_image_closedBall_of_riemannianEDist_lt (gM i) (hχ i p) hs
        (hsub.trans (hi.1 p (hball i p _ hp)).1) (fun w hw => hi.2 p (hball i p _ hp) w (hsub hw))
        (hlt i _ _ _ (lt_of_eq_of_lt (@dist_comm M (inst i).toPseudoMetricSpace _ _) hq))
  have hlength : ∀ i y R δ, 0 ≤ R → 0 < δ → (inst i).dist y (x i) ≤ R + δ →
      ∃ z, (inst i).dist z (x i) ≤ R ∧ (inst i).dist z y < 2 * δ := fun i y R δ hR hδ h => by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
    have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle (gM i)
    have : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    have hxy : dR i (x i) y ≤ ENNReal.ofReal (R + δ) := (hed i _ _).symm.trans_le
      (ENNReal.ofReal_le_ofReal
        (le_of_eq_of_le (@dist_comm M (inst i).toPseudoMetricSpace _ _) h))
    obtain ⟨z, hz, hzy⟩ := exists_riemannianEDist_le_of_le_add hR hδ.le (half_pos hδ) hxy
    refine ⟨z, le_of_eq_of_le (@dist_comm M (inst i).toPseudoMetricSpace _ _)
      (hle i _ _ R hR hz), ?_⟩
    replace hzy : dR i z y < ENNReal.ofReal (δ + δ / 2) := hzy
    rw [← hed, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hzy
    exact hzy.trans (by linarith)
  obtain ⟨κ, _, o, L, c, φ, H, _, _, _, gH, P, hco, hc, hφ, hproper, hgH, hP, hcovP, hG, htrans,
      hdist, hsep⟩ :=
    @LimitSpace.exists_pointedLimit_of_uniformCharts (EuclideanSpace ℝ (Fin n)) _ _ _ (fun _ => M)
      inst x χ (fun i p => chartMetric (gM i).inner (χ i p).symm) ρ hρ
      (fun m => (hcentre m).mono fun i hi p hp => ⟨(hi p (hball i p _ hp)).1,
        (hi p (hball i p _ hp)).2,
        have h := isMetricOn_chartMetric_of_smooth (gM i) (contMDiffOn_of_mem_maximalAtlas (hχ i p))
          (contMDiffOn_symm_of_mem_maximalAtlas (hχ i p))
        have hs := (hi p (hball i p _ hp)).1
        ⟨Metric.isOpen_ball, h.contDiffOn.mono hs, h.symm, fun y hy => h.pos y (hs hy)⟩⟩)
      (fun m k => (hbound m k).imp fun C hC => hC.mono fun i hi p hp => hi p (hball i p _ hp))
      (fun m => ⟨4⁻¹, by norm_num, (hlow m).mono fun i hi p hp => hi p (hball i p _ hp)⟩)
      hseg hinner hlength
      (fun m _ => (hcentre m).mono fun i hi p hp q _ y hy hyq _ =>
        pullsBackNear_transition (gM i) (hχ i p) (hχ i q) ((hi p (hball i p _ hp)).1 hy) hyq)
  have : LocallyConnectedSpace H :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) H
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (P o).source :=
    (hP o).1.ge (Metric.mem_ball_self (hρ _))
  have hbase : ∀ᶠ i in atTop, χ (φ i) (c (φ i) o) 0 = x (φ i) := by
    filter_upwards [hφ.tendsto_atTop.eventually (hcentre (L o))] with i hi
    rw [(hi _ (hball _ _ _ (hc _ o))).2, hco]
  have hpre : PreconnectedSpace H :=
    @LimitSpace.preconnectedSpace_of_tendsto_dist (EuclideanSpace ℝ (Fin n)) _ _ _ H _ _ _ κ
      (fun _ => M) (fun i => inst (φ i)) (fun i => x (φ i)) P
      (fun i a => χ (φ i) (c (φ i) a)) hcovP o 0 h0 hbase
      (fun a b y hy y' hy' => hdist a b y ((hP a).1.le hy) y' ((hP b).1.le hy'))
      (fun a z hz => by
        obtain ⟨r, hr, hrB⟩ :=
          Metric.nhds_basis_ball.mem_iff.1 (((hP a).1 ▸ (P a).open_source).mem_nhds
            ((hP a).1.le hz))
        obtain ⟨C, hC⟩ := hlip (L a)
        exact ⟨r, hr, C, (hφ.tendsto_atTop.eventually hC).mono fun i hi y hy y' hy' =>
          hi _ (hc _ a) y (hrB hy) y' (hrB hy')⟩)
      (fun a z hz s hs hsub => ⟨s / 2, half_pos hs,
        (hφ.tendsto_atTop.eventually (hinner (L a))).mono fun i hi =>
          hi _ (hc _ a) z s hs (hsub.trans (hP a).1.le)⟩)
      fun i => hlength (φ i)
  have : ConnectedSpace H := { toPreconnectedSpace := hpre, toNonempty := ⟨P o 0⟩ }
  refine ⟨κ, inferInstance, H, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, gH, P o 0, fun a => (P a).symm,
    fun i a => χ (φ i) (c (φ i) a), hφ, hgH, fun a => IsManifold.subset_maximalAtlas (hP a).2,
    hcovP, fun i a => hχ _ _, fun b z hz => ?_, fun a b y hya hyb => ?_,
    fun a b z hz z' hz' hne => hsep a b z ((hP a).1.le hz) z' ((hP b).1.le hz') hne,
    fun a z hz => hG a z ((hP a).1.le hz), ⟨o, (P o).map_source h0, ?_⟩, fun a z hz => ?_⟩
  · filter_upwards [prod_mem_prod (hφ.tendsto_atTop.eventually (hcentre (L b)))
      (Metric.isOpen_ball.mem_nhds ((hP b).1.le hz))] with q hq
    exact (hq.1 _ (hball _ _ _ (hc _ b))).1 hq.2
  · exact htrans b a _ ((hP b).1.le ((P b).map_target hyb)) (by rwa [(P b).right_inv hyb])
  · filter_upwards [hbase] with i hi
    rw [show (P o).symm (P o 0) = 0 from (P o).left_inv h0]
    exact hi
  · obtain ⟨C, hC⟩ := hlip (L a)
    refine ⟨L a + |C| * ρ (L a) + 1, ?_⟩
    filter_upwards [prod_mem_prod ((hφ.tendsto_atTop.eventually hC).and
      (hφ.tendsto_atTop.eventually (hcentre (L a))))
      (Metric.isOpen_ball.mem_nhds ((hP a).1.le hz))] with q hq
    have hca := hc (φ q.1) a
    have h1 := hq.1.1 _ hca q.2 hq.2 0 (Metric.mem_ball_self (hρ _))
    rw [(hq.1.2 _ (hball _ _ _ hca)).2, sub_zero] at h1
    have h2 : C * ‖q.2‖ ≤ |C| * ρ (L a) :=
      mul_le_mul (le_abs_self C) (mem_ball_zero_iff.1 hq.2).le (norm_nonneg _) (abs_nonneg C)
    refine hball _ _ _ (show (inst (φ q.1)).dist _ _ < _ from ?_)
    have h3 := @dist_triangle M (inst (φ q.1)).toPseudoMetricSpace
      (χ (φ q.1) (c (φ q.1) a) q.2) (c (φ q.1) a) (x (φ q.1))
    have h4 : (inst (φ q.1)).dist (c (φ q.1) a) (x (φ q.1)) < L a := hca
    change (inst (φ q.1)).dist _ _ ≤ (inst (φ q.1)).dist _ _ + (inst (φ q.1)).dist _ _ at h3
    change (inst (φ q.1)).dist _ _ < _
    linarith

end Riemannian
