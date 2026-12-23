import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.DartMap

/-!
# Points in the regions of darts at a site

Near a crossing on a foot of a site or on the slid circle along one, the region of a dart holds
the points on the sides named by its direction and side. At other crossings the old darts share
points with their regions before the slide.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.DartAt.eventually_mem_regionSet`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.eventually_mem_regionSet_foot`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.eventually_mem_regionSet_oldDart`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.eventually_mem_regionSet_topDart`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.exists_mem_regionSet_oldDart`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem

open Slide Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

/-- The quadrant of a dart in a chart with axes is in its region near the crossing. -/
theorem CurveFrame.DartAt.eventually_mem_regionSet {a : Bool} {i : Fin m} {t : ℝ} {σ v ε : Bool}
    {d : H.Dart} {c : OpenPartialHomeomorph S E2} (h : F.DartAt a i t σ v d)
    (hc : H.IsAxesAt o c (F.core a i t)) (hε : F.AxisSign a i c t ε) :
    ∀ᶠ z in 𝓝 (F.core a i t), c z ∈ openQuadrant (quad a (ε == σ) (ε == v)) →
      z ∈ H.regionSet (dartRegion F.isTransverse d) := by
  set c₀ := dartChart F.isTransverse d.1 with hc₀
  have hp₀ : F.core a i t ∈ c₀.chart.source := h.1 ▸ c₀.mem_source
  have hall : ∀ q : Fin 4, ∀ᶠ z in 𝓝 (F.core a i t), c₀.chart z ∈ openQuadrant q →
      c z ∈ openQuadrant (quad a (ε == σ) (ε == v)) → q = d.2 := fun q => by
    obtain ⟨j, s, τ, w, hd⟩ := F.exists_dartAt a (d.1, q)
    obtain ⟨rfl, n, hn⟩ := F.eq_of_core_eq (hd.1.symm.trans h.1)
    replace hd : F.DartAt a j t τ w (d.1, q) := hn ▸ hd.add_int n
    filter_upwards [hd.eventually_quad hc hε] with z hz hzq hzc
    obtain ⟨h1, h2⟩ := quad_injective _ _ _ _ _ (eq_of_mem_openQuadrant (hz hzq) hzc)
    rw [beq_cancel h1, beq_cancel h2] at hd
    exact congrArg Prod.snd (hd.eq h)
  filter_upwards [eventually_all.2 hall, hc.eventually_iff false, hc.eventually_iff true,
    c₀.chart.open_source.mem_nhds hp₀] with z hz hb ha hzs hzc
  obtain ⟨h0, h1⟩ := hzc
  rw [(axisMap_false_apply _).2, neg_eq_zero] at hb
  obtain ⟨q, hq⟩ := exists_mem_openQuadrant (v := c₀.chart z)
    (fun e => left_ne_zero_of_mul h0.ne' (hb.1 ((c₀.beta_iff z hzs).2 e)))
    (fun e => left_ne_zero_of_mul h1.ne' (ha.1 ((c₀.alpha_iff z hzs).2 e)))
  refine mem_regionSet_dartRegion _ d hzs ?_
  rwa [← hz q hq ⟨h0, h1⟩]

namespace SlideSite

variable (site : H.SlideSite o)

/-- Near a crossing of a site the region of a dart has the points on its sides. -/
theorem eventually_mem_regionSet_site {K : CurveSystem S m k} (G : K.CurveFrame o) {i : Fin m}
    {t x h : ℝ} {σ v ε : Bool} {D : K.Dart} {c : OpenPartialHomeomorph S E2}
    (hD : G.DartAt false i t σ v D) (hp : G.core false i t = site.map (x, h))
    (hh : h < 1 ∨ 2 < h) (hc : K.IsAxesAt o c (site.map (x, h)))
    (hcm : ∀ z ∈ c.source, site.map ((x, h) + quarterTurn (c z)) = z)
    (hε : G.AxisSign false i c t ε) :
    ∀ᶠ p in 𝓝 (x, h), 0 < sgn ((!ε) == σ) * (p.1 - x) → 0 < sgn ((!ε) == v) * (p.2 - h) →
      site.map p ∈ K.regionSet (dartRegion G.isTransverse D) := by
  have hev := hD.eventually_mem_regionSet (hp ▸ hc) hε
  rw [hp] at hev
  have hmem := site.mem_bridgeDomain_of_outside (x := x) hh
  filter_upwards [(site.contMDiffAt _ hmem).continuousAt.eventually hev,
    site.eventually_chart_eq hmem hc.mem_source hc.apply_eq_zero hcm] with p hp hchart h1 h2
  refine hp ?_
  rw [hchart]
  refine mem_openQuadrant_quad ?_ ?_
  · rw [(axisMap_false_apply _).1, quarterTurn_symm_apply_one]
    cases ε <;> cases σ <;> simp at h1 ⊢ <;> linarith
  · rw [(axisMap_false_apply _).2, quarterTurn_symm_apply_zero]
    cases ε <;> cases v <;> simp at h2 ⊢ <;> linarith

variable [T2Space S]

/-- The regions at a crossing on a foot. -/
theorem eventually_mem_regionSet_foot (hf : site.HasFootBands F) {b : Bool} {x : ℝ} {σ v : Bool}
    {d : H.Dart} (h : F.DartAt false (site.foot b) x σ v d) :
    ∀ᶠ p in 𝓝 (x, footHeight b), 0 < sgn σ * (p.1 - x) → 0 < sgn v * (p.2 - footHeight b) →
      site.map p ∈ H.regionSet (dartRegion F.isTransverse d) := by
  have hα : site.map (x, footHeight b) ∈ H.alphaUnion :=
    (site.mem_times_foot hf b x).1 h.mem_times
  obtain ⟨c, hc, hcm⟩ := site.isAxesAt_foot F.finite_crossings hα
  filter_upwards [site.eventually_mem_regionSet_site F h (site.core_foot hf b x)
    (footHeight_outside b) hc hcm
    (site.axisSign_foot hf hc.mem_source hc.apply_eq_zero hcm)] with p hp h1 h2
  exact hp (by simpa using h1) (by simpa using h2)

/-- The slid regions at a crossing left on the slid circle along the first foot. -/
theorem eventually_mem_regionSet_oldDart (hf : site.HasFootBands F) {x : ℝ} {σ v : Bool}
    {d : H.Dart} (hx : x ∈ Ioo (0 : ℝ) 1) (h : F.DartAt false site.src x σ v d) :
    ∀ᶠ p in 𝓝 (x, (0 : ℝ)), 0 < sgn σ * (p.1 - x) → 0 < sgn v * p.2 → site.map p ∈
      site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F d)) := by
  have hα : site.map (x, footHeight false) ∈ H.alphaUnion :=
    (site.mem_times_foot hf false x).1 h.mem_times
  obtain ⟨c, hc, hcm⟩ :=
    site.isAxesAt_slidSystem (F.disjoint false) F.finite_crossings (b := false) hα
  have hε := site.axisSign_slid F false (site.width_le_of_mem_alpha hα) hx hc.mem_source
    hc.apply_eq_zero hcm
  filter_upwards [site.eventually_mem_regionSet_site (site.slidFrame F)
    (site.oldDart_dartAt_src hf hx h) (site.slidTime_mem_times F hx hα).2
    (slideHeight_outside false) hc hcm hε] with p hp h1 h2
  refine hp ?_ ?_ <;> cases σ <;> cases v <;> simp at h1 h2 ⊢ <;> linarith

/-- The slid regions at a crossing on the parallel. -/
theorem eventually_mem_regionSet_topDart (hf : site.HasFootBands F) {x : ℝ} {σ v : Bool}
    {d : H.Dart} (hx : x ∈ Ioo (0 : ℝ) 1) (h : F.DartAt false site.over x σ v d) :
    ∀ᶠ p in 𝓝 (x, (5 / 2 : ℝ)), 0 < sgn σ * (p.1 - x) → 0 < sgn v * (p.2 - 5 / 2) →
      site.map p ∈ site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse
        (site.topDart hf d (congrArg Prod.fst h.sideOf_eq))) := by
  have hα : site.map (x, footHeight true) ∈ H.alphaUnion :=
    (site.mem_times_foot hf true x).1 h.mem_times
  obtain ⟨c, hc, hcm⟩ :=
    site.isAxesAt_slidSystem (F.disjoint false) F.finite_crossings (b := true) hα
  have hε := site.axisSign_slid F true (site.width_le_of_mem_alpha hα) hx hc.mem_source
    hc.apply_eq_zero hcm
  filter_upwards [site.eventually_mem_regionSet_site (site.slidFrame F)
    (site.topDart_dartAt hf _ hx h) (site.slidTime_mem_times F hx hα).2
    (slideHeight_outside true) hc hcm hε] with p hp h1 h2
  exact hp (by simpa using h1) (by simpa [slideHeight] using h2)

/-- The slid frame keeps the bands of the circles which are not slid. -/
theorem slidFrame_band_of_ne {l : Fin m} (hl : l ≠ site.src) :
    (site.slidFrame F).band false l = F.band false l :=
  update_of_ne hl _ _

/-- On a circle which is not slid an old dart keeps the points beside its edge. -/
theorem eventually_band_mem_regionSet_oldDart {l : Fin m} (hl : l ≠ site.src) {t : ℝ} {σ v : Bool}
    {d : H.Dart} (h : F.DartAt false l t σ v d) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < sgn σ * u → ∀ᶠ w in 𝓝[>] (0 : ℝ),
      F.band false l (t + u, sgn v * w) ∈ H.regionSet (dartRegion F.isTransverse d) ∧
        F.band false l (t + u, sgn v * w) ∈ site.slidSystem.regionSet
          (dartRegion (site.slidFrame F).isTransverse (site.oldDart F d)) := by
  filter_upwards [h.eventually_sideMem, (site.oldDart_dartAt hl h).eventually_sideMem]
    with u hu hu' hpos
  have h2 := hu' hpos
  simp only [CurveFrame.SideMem, site.slidFrame_band_of_ne hl] at h2
  exact (hu hpos).and h2

/-- The regions of a dart before and after the slide share a point. -/
theorem exists_mem_regionSet_oldDart (hf : site.HasFootBands F) (d : H.Dart) :
    ∃ z, z ∈ H.regionSet (dartRegion F.isTransverse d) ∧ z ∈ site.slidSystem.regionSet
      (dartRegion (site.slidFrame F).isTransverse (site.oldDart F d)) := by
  by_cases hl : (F.sideOf false d).1 = site.src
  · obtain ⟨x, σ, v, hx, h⟩ := site.exists_dartAt_foot hf (b := false) hl
    have hlim : Tendsto (fun u : ℝ => (x + sgn σ * u, sgn v * u)) (𝓝[>] 0)
        (𝓝 (x, (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    have hev := (site.eventually_mem_regionSet_foot hf (b := false) h).and
      (site.eventually_mem_regionSet_oldDart hf hx h)
    obtain ⟨u, hu, (hu0 : 0 < u)⟩ :=
      ((hlim.eventually hev).and self_mem_nhdsWithin).exists
    have hσ : 0 < sgn σ * (x + sgn σ * u - x) := by
      rwa [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
    have hv : 0 < sgn v * (sgn v * u) := by rwa [← mul_assoc, sgn_mul_self, one_mul]
    exact ⟨_, hu.1 hσ (by simpa [footHeight] using hv), hu.2 hσ hv⟩
  · obtain ⟨l, t, σ, v, h⟩ := F.exists_dartAt false d
    rw [h.sideOf_eq] at hl
    obtain ⟨u, hu, hpos⟩ := (((CurveFrame.tendsto_sgn_mul σ).eventually
      (site.eventually_band_mem_regionSet_oldDart hl h)).and
        (CurveFrame.eventually_sgn_mul_pos σ)).exists
    obtain ⟨w, hw⟩ := (hu hpos).exists
    exact ⟨_, hw.1, hw.2⟩

end SlideSite

end Canon.Floer.Heegaard.CurveSystem

end
