/-
The model at the base points of a non-negatively curved pointed limit.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.NonnegFundamentalGroup
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.EmbeddedLoops
import Canon.Lemmas.Riemannian.Geometrisation.PointedEmbeddings

/-!
# Limit models

Let `(H, g, p)` be a complete pointed limit of `(M, gM i, x i)` such that on each ball about the
base points the sectional curvature is eventually at least any negative number.

* `Riemannian.IsChartPointedLimit.sectionalCurvature_nonneg`: the limit is non-negatively curved.
* `Riemannian.IsChartPointedLimit.exists_virtuallyAbelian_loops`: for each radius `c` there is a
  radius `C` such that eventually, in every set containing the ball of radius `C` about `x i`, the loops
  at `x i` within distance `c` lie in a finitely generated virtually abelian subgroup.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.IsChartPointedLimit

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {κ : Type*} {n : ℕ} {H : Type} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {x : ℕ → M}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)} {p : H}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
  {ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}

/-- **Lower curvature bounds pass to the pointed limit.** -/
theorem sectionalCurvature_nonneg (h : IsChartPointedLimit gM x g p e ψ)
    (hsec : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (gM i) (x i) m,
      ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, y ∈ c.source → ∀ u v,
        LinearIndependent ℝ ![u, v] →
          -ε ≤ sectionalCurvature (chartMetric (gM i).inner c) (c y) u v)
    {c : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) H) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.target)
    {u v : EuclideanSpace ℝ (Fin n)} (huv : LinearIndependent ℝ ![u, v]) :
    0 ≤ sectionalCurvature (chartMetric g.inner c) y u v := by
  obtain ⟨b, hb⟩ := mem_iUnion.1 (h.iUnion_source.ge (mem_univ (c.symm y)))
  obtain ⟨hτ, hp⟩ := pullsBackNear_transition g (χ := c.symm) (χ' := (e b).symm)
    (by simpa using IsManifold.subset_maximalAtlas hc) (by simpa using h.mem_maximalAtlas b) hy
    (by simpa using hb)
  have hm : IsMetricOn (chartMetric g.inner c) c.target := isMetricOn_chartMetric g hc
  have hmet : IsMetricOn (chartMetric g.inner (e b)) (e b).target :=
    isMetricOn_chartMetric_of_smooth g (contMDiffOn_of_mem_maximalAtlas (h.mem_maximalAtlas b))
      (contMDiffOn_symm_of_mem_maximalAtlas (h.mem_maximalAtlas b))
  have hinj := injective_fderiv_of_pullsBack hm hy hp
  set z := e b (c.symm y)
  have hz : z ∈ (e b).target := (e b).map_source hb
  rw [← sectionalCurvature_pullback hm hmet hy hz (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp u v]
  have huv' : LinearIndependent ℝ ![fderiv ℝ (e b ∘ c.symm) y u, fderiv ℝ (e b ∘ c.symm) y v] :=
    LinearIndependent.pair_iff.2 fun a a' hab => LinearIndependent.pair_iff.1 huv a a' (hinj (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact hab))
  have hmi : ∀ i, IsMetricOn (chartMetric (gM i).inner (ψ i b).symm) (ψ i b).source := fun i =>
    isMetricOn_chartMetric_of_smooth (gM i)
      (contMDiffOn_of_mem_maximalAtlas (h.symm_mem_maximalAtlas i b))
      (contMDiffOn_symm_of_mem_maximalAtlas (h.symm_mem_maximalAtlas i b))
  have hzsrc : ∀ᶠ i in atTop, z ∈ (ψ i b).source :=
    (h.eventually_mem_source b z hz).curry.mono fun i hi => hi.self_of_nhds
  have hT := h.tendstoNear_metric b z hz
  have hlim := IsMetricOn.tendsto_sectionalCurvature
    (hzsrc.mono fun i hi => ⟨hmi i, hi⟩) hmet hz hT.tendsto_apply hT.fderiv.tendsto_apply
    hT.fderiv.fderiv.tendsto_apply huv'
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨R, hR⟩ := h.eventually_mem_ball b z hz
  obtain ⟨m, hm'⟩ := exists_nat_ge R
  refine lt_of_lt_of_le (show a < a / 2 by linarith) (ge_of_tendsto hlim ?_)
  filter_upwards [hzsrc, hR.curry, hsec m (-(a / 2)) (by linarith)] with i hi hiR hik
  set y' := ψ i b z
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) y'
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  have hy' : y' ∈ c'.source := mem_chart_source _ _
  obtain ⟨hτ', hp'⟩ := pullsBackNear_transition (gM i) (χ' := c'.symm) (h.symm_mem_maximalAtlas i b)
    (by simpa using IsManifold.subset_maximalAtlas hc') hi (by simpa using hy')
  have hinj' := injective_fderiv_of_pullsBack (hmi i) hi hp'
  rw [← sectionalCurvature_pullback (hmi i) (isMetricOn_chartMetric (gM i) hc') hi
    (c'.map_source hy') (hτ'.of_le (WithTop.coe_le_coe.2 le_top)) hp']
  refine (neg_neg (a / 2)).ge.trans
    (hik y' (Riemannian.ball_subset_ball (gM i) (x i) hm' hiR.self_of_nhds) c' hc' hy' _ _ ?_)
  refine LinearIndependent.pair_iff.2 fun a₁ a₂ hab =>
    LinearIndependent.pair_iff.1 huv' a₁ a₂ (hinj' ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

/-- **Virtually abelian loops at the base points.** -/
theorem exists_virtuallyAbelian_loops (h : IsChartPointedLimit gM x g p e ψ) [T2Space H]
    [ConnectedSpace H] [T2Space M] (hg : IsComplete g)
    (hsec : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (gM i) (x i) m,
      ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, y ∈ c.source → ∀ u v,
        LinearIndependent ℝ ![u, v] →
          -ε ≤ sectionalCurvature (chartMetric (gM i).inner c) (c y) u v) (c : ℝ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ S : Set M, ball (gM i) (x i) C ⊆ S → ∀ hS : x i ∈ S,
      ∃ F : Subgroup (FundamentalGroup S ⟨x i, hS⟩), F.FG ∧
        (∀ γ : Path (⟨x i, hS⟩ : S) ⟨x i, hS⟩, (∀ t, (γ t : M) ∈ ball (gM i) (x i) c) →
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ F) ∧
        ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  obtain ⟨-, A, hA, hAc⟩ := exists_abelian_finiteIndex_of_sectionalCurvature_nonneg g hg
    (fun c hc y hy u v huv => h.sectionalCurvature_nonneg hsec hc hy huv) p
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  let _ := EMetricSpace.ofRiemannianMetric (𝓡 n) H
  let _ : MetricSpace H := EMetricSpace.toMetricSpace fun a b =>
    riemannianEDist_ne_top_of_preconnected g a b
  have hd : ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b) := fun a b =>
    (ENNReal.ofReal_toReal (riemannianEDist_ne_top_of_preconnected g a b)).symm
  have : ProperSpace H := properSpace_of_isComplete g hg hd
  have hball : ∀ r : ℝ, Metric.ball p r = ball g p r := fun r => by
    ext z
    refine (Metric.mem_ball.trans ?_)
    show dist z p < r ↔ Manifold.riemannianEDist (𝓡 n) p z < ENNReal.ofReal r
    rw [hd, dist_comm]
    rcases lt_or_ge 0 r with hr | hr
    · exact (ENNReal.ofReal_lt_ofReal_iff hr).symm
    · simp [ENNReal.ofReal_of_nonpos hr, (dist_nonneg (x := p) (y := z)).trans' hr]
  set r := 2 * (|c| + 2)
  have hr : 0 < r := by positivity
  obtain ⟨R, hrR, hR⟩ := LocalModels.exists_radius_virtuallyAbelian (EuclideanSpace ℝ (Fin n))
    (p := p) (fun s hs => by
      refine ⟨p, Metric.mem_ball_self hs, fun {z} hz => ?_⟩
      rw [hball] at hz
      obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hz
      refine JoinedIn.ofLine hγ.continuousOn hγ0 hγ1 ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [hball]
      exact ((Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0
        rfl ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen) A hAc r
  obtain ⟨Φf, U, -, hKU, hΦ, hiso, -, hbase, C, hC⟩ :=
    h.exists_embeddings (isCompact_closedBall p R)
  refine ⟨C, ?_⟩
  filter_upwards [hΦ, hiso (1 / 2) (by norm_num),
    hbase (Metric.mem_closedBall_self (hr.trans hrR).le) 1 one_pos, hC]
    with i hΦi hiso' hbi hCi S hS hxS
  obtain ⟨Φ, hΦf, hΦs, hΦc, -⟩ := hΦi
  have hBs : Metric.ball p R ⊆ Φ.source :=
    Metric.ball_subset_closedBall.trans (hKU.trans hΦs.ge)
  let f : C(Metric.ball p R, S) := ⟨fun z => ⟨Φ z, hS (hΦf ▸ hCi z (hΦs ▸ hBs z.2))⟩,
    (Φ.continuousOn.comp_continuous continuous_subtype_val fun z => hBs z.2).subtype_mk _⟩
  -- points near `x i` come from the ball of radius `r`
  have hpre : ∀ z ∈ ball (gM i) (x i) (|c| + 1), ∃ q, dist q p < r ∧ Φ q = z := by
    intro z hz
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
    have hexp : ∀ y ∈ Φ.source, ∀ v, (1 / 2 : ℝ) ^ 2 * g.inner y v v ≤
        (gM i).inner (Φ y) (mfderiv (𝓡 n) (𝓡 n) Φ y v) (mfderiv (𝓡 n) (𝓡 n) Φ y v) :=
      fun y hy v => by
      refine le_trans ?_ ((hiso' y (hΦs ▸ hy) v).1.trans_eq (by rw [← hΦf]))
      have h0 : 0 ≤ g.inner y v v := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (g.pos y v hv).le
      linarith
    have hz' : Manifold.riemannianEDist (𝓡 n) (Φ p) z <
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal r := by
      refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := x i))
        (lt_of_lt_of_eq (ENNReal.add_lt_add (Manifold.riemannianEDist_comm.trans_lt
          (hΦf ▸ hbi : Φ p ∈ ball (gM i) (x i) 1)) hz) ?_)
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      congr 1
      simp only [r]
      ring
    obtain ⟨q, hq, hqz⟩ := exists_preimage_of_riemannianEDist_lt (g := g) (h := gM i) (p := p)
      (R := ENNReal.ofReal r) hΦc (c := 1 / 2) (by norm_num) hexp
      (isCompact_closedBall p r) ((Metric.closedBall_subset_closedBall hrR.le).trans
        (hKU.trans hΦs.ge))
      (fun y hy => Metric.ball_subset_closedBall ((Set.ext_iff.1 (hball r) y).2 hy)) (z := z) hz'
    exact ⟨q, Metric.mem_ball.1 ((Set.ext_iff.1 (hball r) q).2 hq), hqz⟩
  obtain ⟨q, hq, hqx⟩ := hpre (x i) (Riemannian.mem_ball_self (gM i) (x i) (by positivity))
  have hqB : q ∈ Metric.ball p R := Metric.mem_ball.2 (hq.trans hrR)
  obtain ⟨F, hfg, hmem, B, hB, hBc⟩ := hR f ⟨q, hqB⟩ hq
  have hfq : f ⟨q, hqB⟩ = (⟨x i, hxS⟩ : S) := Subtype.ext hqx
  suffices key : ∀ z : S, z = f ⟨q, hqB⟩ → (z : M) = x i →
      ∃ F : Subgroup (FundamentalGroup S z), F.FG ∧
        (∀ γ : Path z z, (∀ t, (γ t : M) ∈ ball (gM i) (x i) c) →
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ F) ∧
        ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a from
    key _ hfq.symm rfl
  rintro _ rfl -
  refine ⟨F, hfg, fun γ hγ => ?_, B, hB, hBc⟩
  have hγ' : ∀ t, ∃ a, dist a p < r ∧ Φ a = (γ t : M) := fun t =>
    hpre _ (Riemannian.ball_subset_ball (gM i) (x i) (by linarith [le_abs_self c]) (hγ t))
  choose a ha haΦ using hγ'
  have has : ∀ t, a t = Φ.symm (γ t : M) := fun t => by
    rw [← haΦ t, Φ.left_inv (hBs (Metric.mem_ball.2 ((ha t).trans hrR)))]
  have hac : Continuous a := by
    rw [funext has]
    exact Φ.continuousOn_symm.comp_continuous (continuous_subtype_val.comp γ.continuous)
      fun t => haΦ t ▸ Φ.map_source (hBs (Metric.mem_ball.2 ((ha t).trans hrR)))
  let δ : Path (⟨q, hqB⟩ : Metric.ball p R) ⟨q, hqB⟩ :=
    { toFun := fun t => ⟨a t, Metric.mem_ball.2 ((ha t).trans hrR)⟩
      continuous_toFun := hac.subtype_mk _
      source' := Subtype.ext (show a 0 = q by
        rw [has, γ.source]; exact Φ.left_inv (hBs hqB))
      target' := Subtype.ext (show a 1 = q by
        rw [has, γ.target]; exact Φ.left_inv (hBs hqB)) }
  have hγδ : δ.map f.continuous = γ := Path.ext (funext fun t => Subtype.ext (haΦ t))
  exact hγδ ▸ hmem δ ha

end Riemannian.IsChartPointedLimit
