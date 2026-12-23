import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Skein.Stated.EdgeChartDirection
import Canon.Lemmas.Skein.Stated.SquareEdgeReverse

/-!
# An edge and the same edge run backwards are not both positive

A positive edge is the bottom side of a cube of the orientation. Shrunk off its other three sides,
the cube is an edge chart along which the edge parameter increases. All edge charts at an edge run
the same way, so the edge run backwards is not positive.

## Main results

* `SkeinFrame.exists_isEdgeChart_of_isPositive`: a positive edge has an edge chart along which it
  runs forwards.
* `SkeinFrame.not_isPositive_of_reverse`: of an edge and its reverse at most one is positive.
-/

noncomputable section

open Set Module unitInterval
open scoped Manifold ContDiff

namespace SkeinFrame

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝₀ : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E]

/-- A continuous injection of an open set of the plane into a surface misses the boundary. -/
theorem notMem_boundary_of_injOn (hE : finrank ℝ E = 2) {f : ℂ → F} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) {z : ℂ} (hz : z ∈ U) : f z ∉ 𝓝₀.boundary F := by
  intro hb
  set e := extChartAt 𝓝₀ (f z)
  set V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source (f z))
  have hopen : IsOpen ((fun w => e (f w)) '' V) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (Complex.finrank_real_complex.trans hE.symm) hV
      ((continuousOn_extChartAt (f z)).comp (hc.mono inter_subset_left) fun w hw => hw.2)
      fun a ha b hb h => hi ha.1 hb.1 (e.injOn ha.2 hb.2 h)
  have hint : 𝓝₀.IsInteriorPoint (f z) :=
    interior_maximal (by
      rintro _ ⟨w, hw, rfl⟩
      exact extChartAt_target_subset_range (f z) (e.map_source hw.2))
      hopen ⟨z, ⟨hz, mem_extChartAt_source _⟩, rfl⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb

/-- A cube over a surface, with the height kept and the vertical segments kept vertical, meets the
boundary at most over the four sides of its planar square. -/
theorem notMem_boundary_of_cube (hE : finrank ℝ E = 2) {T : C(SkeinCube, F × Icc (-1 : ℝ) 1)}
    (hT : Topology.IsEmbedding T)
    (hv : ∀ p q : SkeinCube, ((T p).2 : ℝ) = p.1.2.2 ∧
      (p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 → (T p).1 = (T q).1))
    {p : SkeinCube} (hx : p.1.1 ∈ Ioo (-1 : ℝ) 1) (hy : p.1.2.1 ∈ Ioo (-1 : ℝ) 1) :
    (T p).1 ∉ 𝓝₀.boundary F := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval : ∀ z ∈ openSquare, (SquareEdgeChart.cubeRetract (z.re, z.im, 0)).1 = (z.re, z.im, 0) :=
    fun z hz => cubeRetract_val (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hz.2) h0
  have hp : planar T ⟨p.1.1, p.1.2.1⟩ = (T p).1 := by
    have hz := hval ⟨p.1.1, p.1.2.1⟩ ⟨hx, hy⟩
    exact (hv _ p).2 (congrArg Prod.fst hz :) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hz :)
  rw [← hp]
  refine notMem_boundary_of_injOn hE openSquare_topology.1 (continuous_planar T).continuousOn
    (fun z hz w hw h => ?_) (z := ⟨p.1.1, p.1.2.1⟩) ⟨hx, hy⟩
  have h2 : (T (SquareEdgeChart.cubeRetract (z.re, z.im, 0))).2 =
      (T (SquareEdgeChart.cubeRetract (w.re, w.im, 0))).2 := Subtype.ext (by
    rw [(hv _ p).1, (hv _ p).1, hval z hz, hval w hw])
  have h3 := congrArg Subtype.val (hT.injective (Prod.ext h h2))
  rw [hval z hz, hval w hw] at h3
  exact Complex.ext (congrArg Prod.fst h3) (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h3)

variable [IsManifold 𝓝₀ ∞ F] [Fact (Module.finrank ℝ E = 2)] [SecondCountableTopology F]
  {o : ManifoldOrientation (𝓝₀.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {S : ArcMarkedSurface 𝓝₀ F}

/-- **A positive edge has an edge chart along which it runs forwards.** -/
theorem exists_isEdgeChart_of_isPositive (hS : S.IsPositive o) (b : S.Edge) :
    ∃ T, S.IsEdgeChart o b T ∧ ∃ p q : SkeinCube, p.1.2.1 = -1 ∧ q.1.2.1 = -1 ∧ p.1.1 < q.1.1 ∧
      ∃ s t : I, s < t ∧ (T p).1 = S.edge b s ∧ (T q).1 = S.edge b t := by
  obtain ⟨T, hT, hchart, hv, hb⟩ := hS b
  have hbot : ∀ r : SkeinCube, r.1.2.1 = -1 → ∃ t : I,
      2 * (t : ℝ) - 1 = r.1.1 ∧ (T r).1 = S.edge b t := fun r hr => by
    refine ⟨⟨(r.1.1 + 1) / 2, ?_, ?_⟩, by ring, ?_⟩
    · have := r.2.1.1
      simp only [Prod.fst_neg, Prod.fst_one] at this
      linarith
    · have := r.2.2.1
      simp only [Prod.fst_one] at this
      linarith
    · refine ((hv _ _).2 ?_ hr).trans (hb _)
      show r.1.1 = 2 * ((r.1.1 + 1) / 2) - 1
      ring
  have hy' : ∀ p : SkeinCube, p.1.2.1 = -1 → (SquareEdgeChart.shrink p).1.2.1 = -1 := fun p hp => by
    rw [(SquareEdgeChart.shrink_coord p).2.1, hp, SquareEdgeChart.squeeze_of_le (by norm_num)]
  refine ⟨T.comp SquareEdgeChart.shrink,
    ⟨hT.comp (SquareEdgeChart.shrink.continuous.isClosedEmbedding
      SquareEdgeChart.injective_shrink).isEmbedding, ?_, fun p q => ⟨?_, fun hx hy => ?_,
        ⟨fun hp => ?_, fun hp => ?_⟩, fun hp => ?_⟩⟩,
    SkeinCube.bottomEdge 0, SkeinCube.bottomEdge 1, rfl, rfl, by simp [SkeinCube.bottomEdge], ?_⟩
  · convert hchart using 1
    exact ContinuousMap.ext fun r => congrArg T (SquareEdgeChart.shrink_halfBall r)
  · exact ((hv _ (SquareEdgeChart.shrink p)).1).trans (SquareEdgeChart.shrink_coord p).2.2
  · exact (hv _ _).2
      (by rw [(SquareEdgeChart.shrink_coord p).1, (SquareEdgeChart.shrink_coord q).1, hx])
      (by rw [(SquareEdgeChart.shrink_coord p).2.1, (SquareEdgeChart.shrink_coord q).2.1, hy])
  · by_contra hne
    refine notMem_boundary_of_cube (𝓝₀ := 𝓝₀) Fact.out hT hv ?_ ?_ hp
    · rw [(SquareEdgeChart.shrink_coord p).1]
      exact SquareEdgeChart.squeezeBoth_mem ⟨p.2.1.1, p.2.2.1⟩
    · rw [(SquareEdgeChart.shrink_coord p).2.1]
      have h1 : -1 < p.1.2.1 := lt_of_le_of_ne p.2.1.2.1 fun e => hne e.symm
      exact ⟨lt_min h1 (by linarith), SquareEdgeChart.squeeze_lt_one p.2.2.2.1⟩
  · obtain ⟨t, -, ht⟩ := hbot _ (hy' p hp)
    exact ht ▸ S.edge_mem b t
  · obtain ⟨t, -, ht⟩ := hbot _ (hy' p hp)
    exact ⟨t, ht.symm⟩
  · obtain ⟨s, hs, hs'⟩ := hbot _ (hy' (SkeinCube.bottomEdge 0) rfl)
    obtain ⟨t, ht, ht'⟩ := hbot _ (hy' (SkeinCube.bottomEdge 1) rfl)
    refine ⟨s, t, ?_, hs', ht'⟩
    rw [(SquareEdgeChart.shrink_coord _).1] at hs ht
    have hlt := SquareEdgeChart.strictMono_squeezeBoth
      (show (SkeinCube.bottomEdge 0).1.1 < (SkeinCube.bottomEdge 1).1.1 by
        simp [SkeinCube.bottomEdge])
    show (s : ℝ) < t
    linarith

/-- **Of an edge and its reverse at most one is positive.** -/
theorem not_isPositive_of_reverse (hS : S.IsPositive o) {S' : ArcMarkedSurface 𝓝₀ F} (b : S.Edge)
    (b' : S'.Edge) (h : ∀ t, S'.edge b' t = S.edge b (σ t)) : ¬ S'.IsPositive o := by
  intro hS'
  obtain ⟨T, hT, p, q, hp, hq, hpq, s, t, hst, hps, hqt⟩ := exists_isEdgeChart_of_isPositive hS b
  obtain ⟨T', hT', p', q', hp', hq', hpq', s', t', hst', hps', hqt'⟩ :=
    exists_isEdgeChart_of_isPositive hS' b'
  have hr : range (S'.edge b') = range (S.edge b) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨σ u, (h u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨σ u, by rw [h, symm_symm]⟩
  have hT'' : S.IsEdgeChart o b T' := ⟨hT'.1, hT'.2.1, fun x y => ⟨(hT'.2.2 x y).1,
    (hT'.2.2 x y).2.1, (hT'.2.2 x y).2.2.1, fun hx => hr ▸ (hT'.2.2 x y).2.2.2 hx⟩⟩
  obtain ⟨ε, hε⟩ := edgeChart_direction o S b
  have h1 := hε T hT p q hp hq hpq s t hps hqt
  have h2 := hε T' hT'' p' q' hp' hq' hpq' (σ s') (σ t') (by rw [hps', h]) (by rw [hqt', h])
  have h3 : σ t' < σ s' := by
    rw [← Subtype.coe_lt_coe, coe_symm_eq, coe_symm_eq]
    have : (s' : ℝ) < t' := hst'
    linarith
  cases ε
  · exact absurd h1 hst.not_gt
  · exact absurd h2 h3.not_gt

end SkeinFrame
