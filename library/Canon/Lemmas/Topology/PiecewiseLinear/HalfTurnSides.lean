/-
Line fields of the half-turn triangle near its sides.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.PiecewiseLinear.GleamIndexUnique
import Canon.Lemmas.Topology.PiecewiseLinear.HalfTurnCollar

/-!
# Line fields of the half-turn triangle near its sides

The cut-open surface of any line field on the region of the half-turn triangle is the closed
triangle again, and near a side the two pushed-off points start on the two wings of the band:
were they on one wing, the plane of the chart would be the triangle continued by the other wing,
and the first wing would lie on one side of it.

* `Geometry.SimplicialComplex.GleamIndex.continuousOn_lift_pushes`: symmetric functions of the
  pushes are continuous in the point and the length.
* `Geometry.SimplicialComplex.HalfTurnTriangle.exists_back`: the surface is the triangle.
* `Geometry.SimplicialComplex.HalfTurnTriangle.exists_patch`: the pushes near a side.
-/

noncomputable section

namespace Geometry.SimplicialComplex.GleamIndex

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {W X : Set E}
  {C B A : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E}

omit [NormedSpace ℝ E] in
/-- A symmetric function of the two pushed-off points is continuous in the point and the length. -/
theorem continuousOn_lift_pushes {ε : ℝ}
    (hloc : ∀ y ∈ A, ∃ N ∈ 𝓝[A] y, ∃ α β : (Fin k → ℝ) × ℝ → E,
      ContinuousOn α (N ×ˢ Ioc 0 ε) ∧ ContinuousOn β (N ×ˢ Ioc 0 ε) ∧
        ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, P z s = s(α (z, s), β (z, s)))
    {U : Set E} (hmem : ∀ y ∈ A, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ e ∈ P y s, e ∈ U)
    {op : {f : E → E → ℂ // ∀ a b, f a b = f b a}}
    (hop : ContinuousOn (fun p : E × E => op.1 p.1 p.2) (U ×ˢ U)) :
    ContinuousOn (fun w : (Fin k → ℝ) × ℝ => Sym2.lift op (P w.1 w.2)) (A ×ˢ Ioc 0 ε) := by
  rintro ⟨y, s⟩ ⟨hy, hs⟩
  obtain ⟨N, hN, α, β, hα, hβ, hP⟩ := hloc y hy
  have hyN := mem_of_mem_nhdsWithin hy hN
  have hU : ∀ w ∈ (N ∩ A) ×ˢ Ioc (0 : ℝ) ε, (α w, β w) ∈ U ×ˢ U := fun w hw => by
    have := hP w.1 hw.1.1 w.2 hw.2
    exact ⟨hmem _ hw.1.2 _ hw.2 _ (this ▸ Sym2.mem_mk_left _ _),
      hmem _ hw.1.2 _ hw.2 _ (this ▸ Sym2.mem_mk_right _ _)⟩
  have hc : ContinuousOn (fun w : (Fin k → ℝ) × ℝ => Sym2.lift op (P w.1 w.2))
      ((N ∩ A) ×ˢ Ioc 0 ε) :=
    (hop.comp ((hα.mono (prod_mono_left inter_subset_left)).prodMk
      (hβ.mono (prod_mono_left inter_subset_left))) hU).congr fun w hw => by
      simp [hP w.1 hw.1.1 w.2 hw.2]
  refine (hc (y, s) ⟨⟨hyN, hy⟩, hs⟩).mono_of_mem_nhdsWithin ?_
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod (inter_mem hN self_mem_nhdsWithin) self_mem_nhdsWithin

end Geometry.SimplicialComplex.GleamIndex

namespace Geometry.SimplicialComplex.HalfTurnTriangle

open Set Topology Filter Metric

variable {W : SimplicialComplex ℝ (Fin 4 → ℝ)}
  (L : RegionLineField (euclideanOrientation W) polyhedron inner)

theorem continuousOn_map : ContinuousOn L.map L.surface.space := by
  obtain ⟨-, T, hT, hTs, haff⟩ := L.map_isPL
  exact continuousOn_iff_continuous_domRestrict.2
    (continuous_of_forall_faces_exists_affineMap T hT hTs (fun z : L.surface.space => L.map z) haff)

/-- A point of the surface over a point of the plane is a boundary point off the inside. -/
theorem mem_boundary_iff_triGauge {y : Fin L.ambientDim → ℝ} (hy : y ∈ L.surface.space) {w : ℂ}
    (hw : triGauge w ≤ 1) (h : L.map y = planePt w) :
    y ∈ (L.surface.boundary 2).space ↔ triGauge w = 1 := by
  refine ⟨fun hB => hw.antisymm (not_lt.1 fun hlt => ?_), fun h1 => by_contra fun hB => ?_⟩
  · exact (L.map_boundary hB).2
      (inner_subset_discPoints (mem_inner_iff.2 (by simp [h, across_planePt, base_planePt, hlt])))
  · have := mem_inner_iff.1 (h ▸ L.map_interior.mapsTo ⟨hy, hB⟩)
    rw [base_planePt] at this
    exact this.2.ne h1

/-- The cut-open surface is the closed triangle: there is a continuous inverse of the map. -/
theorem exists_back :
    ∃ back : ℂ → Fin L.ambientDim → ℝ, ContinuousOn back {w | triGauge w ≤ 1} ∧
      (∀ w, triGauge w ≤ 1 → back w ∈ L.surface.space ∧ L.map (back w) = planePt w ∧
        (back w ∈ (L.surface.boundary 2).space ↔ triGauge w = 1)) ∧
      ∀ y ∈ L.surface.space, y ∉ (L.surface.boundary 2).space → back (base (L.map y)) = y := by
  classical
  set C := L.surface.space
  set B := (L.surface.boundary 2).space
  have hf := continuousOn_map L
  have hC : IsCompact C := isCompact_space_of_finite_faces L.map_isPL.1
  let D : Set ℂ := {w | triGauge w < 1}
  let inv : ℂ → Fin L.ambientDim → ℝ := fun w => Function.invFunOn L.map (C \ B) (planePt w)
  have hinv : ∀ w ∈ D, inv w ∈ C \ B ∧ L.map (inv w) = planePt w := fun w hw => by
    have : planePt w ∈ L.map '' (C \ B) := L.map_interior.surjOn
      (mem_inner_iff.2 ⟨across_planePt w, by rw [base_planePt]; exact hw⟩)
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have honly : ∀ w ∈ D, ∀ y ∈ C, L.map y = planePt w → y = inv w := fun w hw y hy h =>
    L.map_interior.injOn ⟨hy, fun hB => hw.ne ((mem_boundary_iff_triGauge L hy hw.le h).1 hB)⟩
      (hinv w hw).1 (h.trans (hinv w hw).2.symm)
  have hwd : ∀ w : ℂ, triGauge w ≤ 1 → ∀ r ∈ Ico (0 : ℝ) 1, r • w ∈ D := fun w hw r hr => by
    show triGauge (r • w) < 1
    rw [triGauge_smul hr.1]
    nlinarith [hr.1, hr.2, triGauge_nonneg w]
  have hcl : ∀ w : ℂ, triGauge w ≤ 1 → w ∈ closure D := fun w hw => by
    exact mem_closure_of_tendsto (f := fun r : ℝ => r • w) (b := 𝓝[<] (1 : ℝ))
      (((continuous_id.smul continuous_const).tendsto' (1 : ℝ) w (one_smul ℝ w)).mono_left
        nhdsWithin_le_nhds)
      (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr => hwd w hw r ⟨hr.1.le, hr.2⟩)
  -- limits at all points of the closed triangle
  have hlim : ∀ w : ℂ, triGauge w ≤ 1 → ∃ y ∈ C, L.map y = planePt w ∧
      Tendsto inv (𝓝[D] w) (𝓝 y) := by
    intro w hw
    have hne : (𝓝[D] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl w hw)
    have hevC : ∀ᶠ z in 𝓝[D] w, inv z ∈ C :=
      eventually_mem_nhdsWithin.mono fun z hz => (hinv z hz).1.1
    have hval : ∀ y, MapClusterPt y (𝓝[D] w) inv → y ∈ C ∧ L.map y = planePt w := fun y hy => by
      have hyC : y ∈ C := hC.isClosed.closure_eq ▸ mem_closure_iff_clusterPt.2
        (ClusterPt.mono hy (le_principal_iff.2 (mem_map.2 hevC)))
      refine ⟨hyC, by_contra fun hne' => ?_⟩
      obtain ⟨U, V, hU, hV, hyU, hwV, hUV⟩ := t2_separation hne'
      obtain ⟨O, hO, hyO, hOsub⟩ := mem_nhdsWithin.1 ((hf y hyC) (hU.mem_nhds hyU))
      have hfreq := hy.frequently (hO.mem_nhds hyO)
      obtain ⟨z, hzO, hzC, hzD, hzV⟩ := (hfreq.and_eventually (hevC.and
        (eventually_mem_nhdsWithin.and (((continuous_planePt.tendsto w).mono_left
          nhdsWithin_le_nhds).eventually (hV.mem_nhds hwV))))).exists
      exact disjoint_left.1 hUV (hOsub ⟨hzO, hzC⟩) ((hinv z hzD).2 ▸ hzV)
    obtain ⟨y, -, hy⟩ := hC.exists_mapClusterPt (le_principal_iff.2 (mem_map.2 hevC))
    refine ⟨y, (hval y hy).1, (hval y hy).2, hC.tendsto_nhds_of_unique_mapClusterPt hevC
      fun y' hy'C hy' => by_contra fun hne' => ?_⟩
    -- otherwise the connected inverse images of the inside cross a small sphere about `y`
    obtain ⟨hyC, hfy⟩ := hval y hy
    obtain ⟨N, hN, hinj⟩ := L.map_immersive y hyC
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hN
    set r := min (r₀ / 2) (dist y' y / 2) with hr
    have hr0 : 0 < r := lt_min (half_pos hr₀) (half_pos (dist_pos.2 hne'))
    have hK : IsCompact (C ∩ sphere y r) := hC.inter_right isClosed_sphere
    have hwK : planePt w ∉ L.map '' (C ∩ sphere y r) := by
      rintro ⟨z, ⟨hzC, hzr⟩, hz⟩
      rw [mem_sphere] at hzr
      have hzN : z ∈ N := hball ⟨by
        rw [Metric.mem_ball, hzr]; linarith [min_le_left (r₀ / 2) (dist y' y / 2)], hzC⟩
      rw [hinj hzN (mem_of_mem_nhdsWithin hyC hN) (hz.trans hfy.symm), dist_self] at hzr
      exact hr0.ne hzr
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
      (continuous_planePt.continuousAt.preimage_mem_nhds
      (((hK.image_of_continuousOn (hf.mono inter_subset_left)).isClosed.isOpen_compl).mem_nhds hwK))
    have hcont : ContinuousOn inv D := fun z hz => by
      refine Filter.tendsto_def.2 fun V hV => ?_
      obtain ⟨O, hO, hzO, hOV⟩ := GleamIndex.exists_open_preimage_subset (x := inv z) hC hf
        (fun v hv e => honly z hz v hv (e.trans (hinv z hz).2)) (mem_nhdsWithin_of_mem_nhds hV)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_planePt.continuousAt.preimage_mem_nhds (hO.mem_nhds ((hinv z hz).2 ▸ hzO)))]
        with v hv hvO
      exact hOV _ (hinv v hv).1.1 ((hinv v hv).2.symm ▸ hvO)
    have hS : IsPreconnected (D ∩ ball w δ) :=
      (convex_triGauge_lt.inter (convex_ball w δ)).isPreconnected
    have hnear : ∀ v, MapClusterPt v (𝓝[D] w) inv → ∀ η > 0,
        ∃ z ∈ D ∩ ball w δ, dist (inv z) v < η := fun v hv η hη => by
      obtain ⟨z, hzv, hzD, hzb⟩ := ((hv.frequently (Metric.ball_mem_nhds v hη)).and_eventually
        (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds w hδ)))).exists
      exact ⟨z, ⟨hzD, hzb⟩, hzv⟩
    obtain ⟨z₁, hz₁, h1⟩ := hnear y hy r hr0
    obtain ⟨z₂, hz₂, h2⟩ := hnear y' hy' r hr0
    have h2' : r ≤ dist (inv z₂) y := by
      linarith [dist_triangle_left y' y (inv z₂), min_le_right (r₀ / 2) (dist y' y / 2)]
    obtain ⟨z, hz, hzr⟩ := hS.intermediate_value hz₁ hz₂
      (f := fun z => dist (inv z) y)
      (continuous_dist.comp_continuousOn
        ((hcont.mono inter_subset_left).prodMk (continuousOn_const (c := y))))
      (show r ∈ Icc _ _ from ⟨h1.le, h2'⟩)
    exact hδsub hz.2 ⟨inv z, ⟨(hinv z hz.1).1.1, mem_sphere.2 hzr⟩, (hinv z hz.1).2⟩
  have hback : ∀ w : ℂ, triGauge w ≤ 1 →
      extendFrom D inv w ∈ C ∧ L.map (extendFrom D inv w) = planePt w := fun w hw => by
    obtain ⟨y, hyC, hfy, hy⟩ := hlim w hw
    rw [extendFrom_eq (hcl w hw) hy]
    exact ⟨hyC, hfy⟩
  refine ⟨extendFrom D inv, continuousOn_extendFrom (fun w hw => hcl w hw) fun w hw => ?_,
    fun w hw => ⟨(hback w hw).1, (hback w hw).2,
      mem_boundary_iff_triGauge L (hback w hw).1 hw (hback w hw).2⟩, fun y hy hB => ?_⟩
  · obtain ⟨y, -, -, hy⟩ := hlim w hw
    exact ⟨y, hy⟩
  · obtain ⟨h0, hg⟩ := mem_inner_iff.1 (L.map_interior.mapsTo ⟨hy, hB⟩)
    obtain ⟨hC', hf'⟩ := hback _ hg.le
    exact (honly _ hg _ hC' hf').trans (honly _ hg y hy (eq_planePt h0)).symm

omit L in
/-- A function without zeros on a connected set keeps its sign. -/
theorem pos_of_isPreconnected {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S)
    {r : T → ℝ} (hr : ContinuousOn r S) (h0 : ∀ x ∈ S, r x ≠ 0) {x y : T} (hx : x ∈ S)
    (hy : y ∈ S) (h : 0 < r x) : 0 < r y := by
  by_contra hny
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hx hr (show (0 : ℝ) ∈ Icc _ _ from
    ⟨not_lt.1 hny, h.le⟩)
  exact h0 z hz hz0

omit L in
/-- Near a boundary point the boundary is connected. -/
theorem eventually_isPreconnected_rim {p : ℂ} (hp : triGauge p = 1) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), IsPreconnected ({w : ℂ | triGauge w = 1} ∩ closedBall p R) := by
  let ℓ : Fin 3 → ℂ → ℝ :=
    ![fun w => -3 * w.re, fun w => -3 * w.im, fun w => 3 * (w.re + w.im)]
  have hle : ∀ (w : ℂ) (a : ℝ), triGauge w ≤ a ↔ ∀ j, ℓ j w ≤ a := fun w a => by
    simp [triGauge_le_iff, Fin.forall_fin_succ, ℓ]
  have hmax : ∀ w : ℂ, triGauge w = 1 → ∃ j, ℓ j w = 1 := fun w hw => by
    by_contra! h
    have hlt : ∀ j, ℓ j w < 1 := fun j => lt_of_le_of_ne ((hle w 1).1 hw.le j) (h j)
    have := hlt 0; have := hlt 1; have := hlt 2
    simp [ℓ] at *
    simp only [triGauge] at hw
    grind
  have hc : ∀ j, Continuous (ℓ j) := fun j => by fin_cases j <;> simp [ℓ] <;> fun_prop
  have hev : ∀ᶠ w in 𝓝 p, ∀ j, ℓ j p = 1 ∨ ℓ j w < 1 := eventually_all.2 fun j => by
    rcases eq_or_ne (ℓ j p) 1 with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (((hc j).tendsto p).eventually
        (Iio_mem_nhds (lt_of_le_of_ne ((hle p 1).1 hp.le j) h))).mono fun _ => Or.inr
  obtain ⟨R₀, hR₀, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
  refine isPreconnected_of_forall p fun w ⟨hw, hwR⟩ => ⟨segment ℝ p w, ?_,
    left_mem_segment ℝ p w, right_mem_segment ℝ p w, (convex_segment p w).isPreconnected⟩
  rintro v hv
  refine ⟨?_, (convex_closedBall p R).segment_subset (mem_closedBall_self hR.1.le) hwR hv⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  refine le_antisymm (convex_triGauge_le 1 (show triGauge p ≤ 1 from hp.le)
    (show triGauge w ≤ 1 from hw.le)
    ha hb hab) ?_
  obtain ⟨j, hj⟩ := hmax w hw
  have hjp : ℓ j p = 1 := (hsub w (closedBall_subset_ball hR.2 hwR) j).resolve_right (by simp [hj])
  have e : ℓ j (a • p + b • w) = a * ℓ j p + b * ℓ j w := by
    fin_cases j <;> simp [ℓ] <;> ring
  have := (hle (a • p + b • w) _).1 le_rfl j
  rw [e, hjp, hj] at this
  linarith

omit L in
/-- Short vectors across leave the coordinates of a side small. -/
theorem sideCoord_small {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ}
    (h : ‖across e‖ ≤ 1 / 200) :
    |(across e).re + σ * (across e).im| ≤ 1 / 100 ∧ |(sideCoord σ e).re| ≤ 1 / 16 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans h)
  have hr : |(across e).re + σ * (across e).im| ≤ 1 / 100 := by
    rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨hr, ?_⟩
  have hc := abs_le.1 ((abs_crease_le ((across e).re + σ * (across e).im) (base e).im).trans hr)
  have hk : |knob (base e).im| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hh : |(across e).im - σ * crease ((across e).re + σ * (across e).im) (base e).im| ≤
      3 / 200 := by
    rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  simp only [sideCoord]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, hs, one_mul]
  nlinarith [mul_le_mul hk hh (abs_nonneg _) zero_le_one]

/-- A chart at a boundary point, whose plane holds the triangle near the point. -/
structure IsSideChart (σ : ℝ) (p : ℂ) (g : (Fin 4 → ℝ) → Fin 4 → ℝ) (Gd : Set (Fin 4 → ℝ)) :
    Prop where
  chart : IsPLEmbeddingOn (Icc (-1) 1) g
  zero : g 0 = planePt p
  flat : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ polyhedron → q 3 = 0
  isOpen : IsOpen Gd
  mem : planePt p ∈ Gd
  small : ∀ e ∈ Gd, -(1 / 8) ≤ σ * (base e).re ∧ |(sideCoord σ e).re| ≤ 1 / 16
  inPlane : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ Gd → across (g q) = 0 →
    triGauge (base (g q)) ≤ 1 → normalCoord q = 0
  band : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ Gd → g q ∈ polyhedron → normalCoord q ≠ 0 →
    triGauge (base (g q)) = 1 ∧ (sideCoord σ (g q)).im = 0 ∧ (sideCoord σ (g q)).re ≠ 0

omit L in
/-- If both sides of the chart start on one wing, the other wing is in its plane. -/
theorem IsSideChart.normalCoord_eq_zero {σ τ : ℝ} {p : ℂ} {g : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Gd : Set (Fin 4 → ℝ)} (hw : IsSideChart σ p g Gd) (hτ : τ = 1 ∨ τ = -1)
    (htwo : IsTwoSided polyhedron g)
    (hsmall : ∀ η > (0 : ℝ), ∃ A B : Fin 4 → ℝ, ‖A‖ < η ∧ ‖B‖ < η ∧ A 2 * B 2 < 0 ∧
      (g A ∈ polyhedron ∧ 0 < τ * (sideCoord σ (g A)).re) ∧
        g B ∈ polyhedron ∧ 0 < τ * (sideCoord σ (g B)).re) :
    ∃ δ > (0 : ℝ), ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g q ∈ Gd ∧
      (g q ∈ polyhedron → τ * (sideCoord σ (g q)).re < 0 → normalCoord q = 0) := by
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 hcube0).and
    ((hw.chart.continuousOn.continuousAt hcube0).eventually
      (hw.isOpen.mem_nhds (hw.zero ▸ hw.mem))))
  obtain ⟨δ, ⟨hpos, hneg⟩, hδ, hδlt⟩ :=
    (htwo.and (Ioo_mem_nhdsGT hδ₀ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), _)).exists
  have hcδ : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g q ∈ Gd := fun q hq =>
    hδ₀sub q (mem_ball_zero_iff.2 (hq.trans_lt hδlt))
  obtain ⟨A, B, hna, hnb, hprod, ⟨hXa, hτa⟩, hXb, hτb⟩ := hsmall δ hδ
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have hrc : ContinuousOn (fun q => τ * (sideCoord σ (g q)).re) (Icc (-1 : Fin 4 → ℝ) 1) :=
    continuousOn_const.mul
      ((Complex.continuous_re.comp (continuous_sideCoord σ)).comp_continuousOn
        hw.chart.continuousOn)
  have hq1 : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → g q ∈ polyhedron → τ * (sideCoord σ (g q)).re < 0 →
      normalCoord q = 0 := by
    intro q hq hX hneg'
    have h3 : q 3 = 0 := hw.flat q (hcδ q hq).1 hX
    by_contra hn
    have h2 : q 2 ≠ 0 := fun h => hn (Complex.ext h h3)
    have hne : ∀ q' : Fin 4 → ℝ, ‖q'‖ ≤ δ → g q' ∈ polyhedron → q' 2 ≠ 0 →
        τ * (sideCoord σ (g q')).re ≠ 0 := fun q' hq' hX' h2' =>
      mul_ne_zero hτ0 (hw.band q' (hcδ q' hq').1 (hcδ q' hq').2 hX'
        fun h => h2' (congrArg Complex.re h)).2.2
    rcases h2.lt_or_gt with h2 | h2
    · have hS := hneg
      have hsub : ∀ q' ∈ {q' | ‖q'‖ ≤ δ ∧ g q' ∈ polyhedron ∧ q' 2 < 0},
          q' ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q' hq' => (hcδ q' hq'.1).1
      have key : ∀ q' : Fin 4 → ℝ, ‖q'‖ ≤ δ → g q' ∈ polyhedron → q' 2 < 0 →
          0 < τ * (sideCoord σ (g q')).re → False := fun q' hn' hX' h2' hp' =>
        absurd (pos_of_isPreconnected hS (hrc.mono hsub)
          (fun z hz => hne z hz.1 hz.2.1 hz.2.2.ne) ⟨hn', hX', h2'⟩ ⟨hq, hX, h2⟩ hp')
          hneg'.not_gt
      rcases mul_neg_iff.1 hprod with ⟨-, h⟩ | ⟨h, -⟩
      · exact key _ hnb.le hXb h hτb
      · exact key _ hna.le hXa h hτa
    · have hsub : ∀ q' ∈ {q' | ‖q'‖ ≤ δ ∧ g q' ∈ polyhedron ∧ 0 < q' 2},
          q' ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q' hq' => (hcδ q' hq'.1).1
      have key : ∀ q' : Fin 4 → ℝ, ‖q'‖ ≤ δ → g q' ∈ polyhedron → 0 < q' 2 →
          0 < τ * (sideCoord σ (g q')).re → False := fun q' hn' hX' h2' hp' =>
        absurd (pos_of_isPreconnected hpos (hrc.mono hsub)
          (fun z hz => hne z hz.1 hz.2.1 hz.2.2.ne') ⟨hn', hX', h2'⟩ ⟨hq, hX, h2⟩ hp')
          hneg'.not_gt
      rcases mul_neg_iff.1 hprod with ⟨h, -⟩ | ⟨-, h⟩
      · exact key _ hna.le hXa h hτa
      · exact key _ hnb.le hXb h hτb
  exact ⟨δ, hδ, fun q hq => ⟨(hcδ q hq).1, (hcδ q hq).2, hq1 q hq⟩⟩

/-- The triangle continued by the wing of the sign of `-τ`, as a map of the plane. -/
def fold (σ τ : ℝ) (w : ℂ) : Fin 4 → ℝ :=
  bandPt σ ((max 1 (triGauge w))⁻¹ • w) (-τ * max 0 (triGauge w - 1))

omit L in
/-- Where the plane of the chart holds the triangle and a wing, it holds nothing else near the
point. -/
theorem IsSideChart.exists_fill {σ τ : ℝ} {p : ℂ} {g : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Gd : Set (Fin 4 → ℝ)} (hw : IsSideChart σ p g Gd) (hp : triGauge p = 1)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {δ : ℝ} (hδ : 0 < δ)
    (hq1 : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → g q ∈ polyhedron → τ * (sideCoord σ (g q)).re < 0 →
      normalCoord q = 0) :
    ∃ η > (0 : ℝ), ∀ q : Fin 4 → ℝ, ‖q‖ < η → normalCoord q = 0 →
      τ * (sideCoord σ (g q)).re ≤ 0 := by
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hz0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_of_mem_nhds hcube0
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  set ψ := Function.invFunOn g (Icc (-1) 1)
  have hψc : ContinuousOn ψ (g '' Icc (-1) 1) := hw.chart.continuousOn_invFunOn isCompact_Icc
  have himg : g '' Icc (-1) 1 ∈ 𝓝 (planePt p) := mem_interior_iff_mem_nhds.1
    (hw.zero ▸ mem_interior_image_cube (Module.finrank_fin_fun ℝ) hw.chart)
  have hψ0 : ψ (planePt p) = 0 := by rw [← hw.zero]; exact hw.chart.1.leftInvOn_invFunOn hz0
  have hψev : ∀ η > (0 : ℝ), ∀ᶠ e in 𝓝 (planePt p), e ∈ g '' Icc (-1) 1 ∧ ‖ψ e‖ < η ∧ e ∈ Gd :=
    fun η hη => (eventually_mem_set.2 himg).and (((hψc.continuousAt himg).norm.eventually
      (Iio_mem_nhds (by simpa [hψ0] using hη))).and (hw.isOpen.mem_nhds hw.mem))
  have hgc := continuous_triGauge
  have hfoldc : Continuous (fold σ τ) := (continuous_bandPt σ).comp
    (((continuous_const.max hgc).inv₀ fun w =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id |>.prodMk (by fun_prop))
  have hfold0 : ∀ w : ℂ, triGauge w ≤ 1 → fold σ τ w = planePt w := fun w hw => by
    simp [fold, hw, bandPt_zero]
  have hev : ∀ᶠ w in 𝓝 p, fold σ τ w ∈ g '' Icc (-1) 1 ∧ ‖ψ (fold σ τ w)‖ < δ ∧ fold σ τ w ∈ Gd :=
    (hfoldc.tendsto' p (planePt p) (hfold0 p hp.le)).eventually (hψev δ hδ)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hinU : ∀ w ∈ ball p ρ, ψ (fold σ τ w) ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      g (ψ (fold σ τ w)) = fold σ τ w ∧ normalCoord (ψ (fold σ τ w)) = 0 := by
    intro w hwb
    obtain ⟨hwi, hwn, hwG⟩ := hρsub w hwb
    have hq := Function.invFunOn_mem hwi
    have hgq : g (ψ (fold σ τ w)) = fold σ τ w := Function.invFunOn_eq hwi
    refine ⟨hq, hgq, ?_⟩
    rcases le_or_gt (triGauge w) 1 with h | h
    · exact hw.inPlane _ hq (hgq.symm ▸ hwG) (by rw [hgq, hfold0 w h, across_planePt])
        (by rw [hgq, hfold0 w h, base_planePt]; exact h)
    · refine hq1 _ hwn.le ?_ ?_ <;> rw [hgq]
      · refine (mem_polyhedron_iff hσ (hw.small _ hwG).1 (hw.small _ hwG).2).2
          (Or.inr ⟨?_, ?_⟩)
        · simp only [fold, base_bandPt, max_eq_right h.le,
            triGauge_smul (inv_nonneg.2 (zero_le_one.trans h.le))]
          exact inv_mul_cancel₀ (zero_lt_one.trans h).ne'
        · simp only [fold, sideCoord_bandPt hσ, Complex.ofReal_im]
      · simp only [fold, sideCoord_bandPt hσ, Complex.ofReal_re]
        rw [max_eq_right (sub_nonneg.2 h.le), ← mul_assoc]
        rcases hτ with rfl | rfl <;> linarith
  have hfinj : InjOn (fold σ τ) (ball p ρ) := fun v _ w _ h => by
    have hb' := congrArg base h
    have hr' := congrArg (fun e => (sideCoord σ e).re) h
    simp only [fold, base_bandPt, sideCoord_bandPt hσ, Complex.ofReal_re] at hb' hr'
    have hm : max 0 (triGauge v - 1) = max 0 (triGauge w - 1) :=
      mul_left_cancel₀ (neg_ne_zero.2 hτ0) hr'
    have hmax : max 1 (triGauge v) = max 1 (triGauge w) := by
      rcases le_or_gt (triGauge v) 1 with h1 | h1 <;>
        rcases le_or_gt (triGauge w) 1 with h2 | h2 <;>
        simp [max_def] at hm ⊢ <;> grind
    rw [hmax] at hb'
    exact smul_right_injective ℂ (inv_ne_zero (lt_max_of_lt_left one_pos).ne') hb'
  let m : ℂ → ℂ := fun w => ⟨ψ (fold σ τ w) 0, ψ (fold σ τ w) 1⟩
  have hmc : ContinuousOn m (ball p ρ) := by
    have hc : ContinuousOn (fun w => ψ (fold σ τ w)) (ball p ρ) :=
      hψc.comp hfoldc.continuousOn fun w hwb => (hρsub w hwb).1
    have : m = fun w =>
        ((ψ (fold σ τ w) 0 : ℝ) : ℂ) + ((ψ (fold σ τ w) 1 : ℝ) : ℂ) * Complex.I := by
      funext w; apply Complex.ext <;> simp [m]
    rw [this]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply 0).comp_continuousOn hc)).add ((Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply 1).comp_continuousOn hc)).mul continuousOn_const)
  have hminj : InjOn m (ball p ρ) := fun v hv w hv' h => by
    refine hfinj hv hv' ?_
    rw [← (hinU v hv).2.1, ← (hinU w hv').2.1]
    refine congrArg g (funext fun l => ?_)
    fin_cases l
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · exact (congrArg Complex.re (hinU v hv).2.2).trans (congrArg Complex.re (hinU w hv').2.2).symm
    · exact (congrArg Complex.im (hinU v hv).2.2).trans (congrArg Complex.im (hinU w hv').2.2).symm
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hmc hminj
  have hm0 : m p = 0 := by
    apply Complex.ext <;> simp [m, hfold0 p hp.le, hψ0]
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := Metric.isOpen_iff.1 hopen 0 ⟨p, mem_ball_self hρ, hm0⟩
  refine ⟨ρ₂ / 3, by linarith, fun q hq hn => ?_⟩
  have hmem : (⟨q 0, q 1⟩ : ℂ) ∈ ball (0 : ℂ) ρ₂ := by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have := (norm_le_pi_norm q 0).trans_lt hq
    have := (norm_le_pi_norm q 1).trans_lt hq
    simp only [Real.norm_eq_abs] at *
    linarith
  obtain ⟨v, hv, hmv⟩ := hρ₂sub hmem
  have heq : ψ (fold σ τ v) = q := funext fun l => by
    fin_cases l
    · exact congrArg Complex.re hmv
    · exact congrArg Complex.im hmv
    · exact (congrArg Complex.re (hinU v hv).2.2).trans (congrArg Complex.re hn).symm
    · exact (congrArg Complex.im (hinU v hv).2.2).trans (congrArg Complex.im hn).symm
  rw [← heq, (hinU v hv).2.1, fold, sideCoord_bandPt hσ, Complex.ofReal_re]
  have := le_max_left (0 : ℝ) (triGauge v - 1)
  rcases hτ with rfl | rfl <;> linarith

omit L in
/-- **Two wings.**  The two points cannot both start on one wing. -/
theorem IsSideChart.not_one_wing {σ τ : ℝ} {p : ℂ} {g : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {Gd : Set (Fin 4 → ℝ)} (hw : IsSideChart σ p g Gd) (hp : triGauge p = 1)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (htwo : IsTwoSided polyhedron g)
    (hsmall : ∀ η > (0 : ℝ), ∃ A B : Fin 4 → ℝ, ‖A‖ < η ∧ ‖B‖ < η ∧ A 2 * B 2 < 0 ∧
      (g A ∈ polyhedron ∧ 0 < τ * (sideCoord σ (g A)).re) ∧
        g B ∈ polyhedron ∧ 0 < τ * (sideCoord σ (g B)).re) :
    False := by
  obtain ⟨δ, hδ, hδq⟩ := hw.normalCoord_eq_zero hτ htwo hsmall
  obtain ⟨η, hη, hfill⟩ :=
    hw.exists_fill hp hσ hτ hδ fun q hq => (hδq q hq).2.2
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hz0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_of_mem_nhds hcube0
  set ψ := Function.invFunOn g (Icc (-1) 1)
  have hψc : ContinuousOn ψ (g '' Icc (-1) 1) := hw.chart.continuousOn_invFunOn isCompact_Icc
  have himg : g '' Icc (-1) 1 ∈ 𝓝 (planePt p) := mem_interior_iff_mem_nhds.1
    (hw.zero ▸ mem_interior_image_cube (Module.finrank_fin_fun ℝ) hw.chart)
  have hψ0 : ψ (planePt p) = 0 := by
    rw [← hw.zero]; exact hw.chart.1.leftInvOn_invFunOn hz0
  have hev3 : ∀ᶠ z : ℂ × ℝ in 𝓝 (p, 0), bandPt σ z.1 z.2 ∈ g '' Icc (-1) 1 ∧
      ‖ψ (bandPt σ z.1 z.2)‖ < η ∧ bandPt σ z.1 z.2 ∈ Gd :=
    ((continuous_bandPt σ).tendsto' (p, (0 : ℝ)) (planePt p) (bandPt_zero σ p)).eventually
      ((eventually_mem_set.2 himg).and (((hψc.continuousAt himg).norm.eventually
        (Iio_mem_nhds (by simpa [hψ0] using hη))).and (hw.isOpen.mem_nhds hw.mem)))
  obtain ⟨ρ₃, hρ₃, hρ₃sub⟩ := Metric.eventually_nhds_iff_ball.1 hev3
  obtain ⟨R₃, hR₃pre, hR₃0, hR₃lt⟩ :=
    ((eventually_isPreconnected_rim hp).and (Ioo_mem_nhdsGT hρ₃ : ∀ᶠ R in 𝓝[>] (0 : ℝ), _)).exists
  let Φ : ℂ × ℝ → Fin 4 → ℝ := fun z => bandPt σ z.1 (τ * z.2)
  have hV : ∀ z ∈ ({w | triGauge w = 1} ∩ closedBall p R₃) ×ˢ Ioo (0 : ℝ) ρ₃,
      Φ z ∈ g '' Icc (-1) 1 ∧ ψ (Φ z) 2 ≠ 0 := by
    rintro ⟨w, r⟩ ⟨⟨hwg, hwR⟩, hr⟩
    have hz : ((w, τ * r) : ℂ × ℝ) ∈ ball (p, (0 : ℝ)) ρ₃ := by
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ((mem_closedBall.1 hwR).trans_lt hR₃lt) ?_
      rw [Real.dist_eq, sub_zero]
      rcases hτ with rfl | rfl <;> simp [abs_of_pos hr.1, hr.2]
    obtain ⟨hi, hn, hG⟩ := hρ₃sub _ hz
    refine ⟨hi, fun h2 => ?_⟩
    have hq := Function.invFunOn_mem hi
    have hgq : g (ψ (Φ (w, r))) = Φ (w, r) := Function.invFunOn_eq hi
    have hX : Φ (w, r) ∈ polyhedron :=
      (mem_polyhedron_iff hσ (hw.small _ hG).1 (hw.small _ hG).2).2
        (Or.inr ⟨by rw [base_bandPt]; exact hwg,
          by rw [sideCoord_bandPt hσ]; exact Complex.ofReal_im _⟩)
    have hle := hfill _ hn (Complex.ext h2 (hw.flat _ hq (hgq.symm ▸ hX)))
    rw [hgq] at hle
    simp only [Φ, sideCoord_bandPt hσ, Complex.ofReal_re] at hle
    rcases hτ with rfl | rfl <;> linarith [hr.1]
  have hVc : ContinuousOn (fun z => ψ (Φ z) 2)
      (({w | triGauge w = 1} ∩ closedBall p R₃) ×ˢ Ioo (0 : ℝ) ρ₃) :=
    (continuous_apply 2).comp_continuousOn (hψc.comp
      ((continuous_bandPt σ).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
        ).continuousOn fun z hz => (hV z hz).1)
  have hmap : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), dist (base (g q)) p < R₃ ∧
      τ * (sideCoord σ (g q)).re < ρ₃ := by
    have hg' := hw.chart.continuousOn.continuousAt hcube0
    refine (hg'.eventually (p := fun e => dist (base e) p < R₃) ?_).and
      (hg'.eventually (p := fun e => τ * (sideCoord σ e).re < ρ₃) ?_)
    · exact ((continuous_base.dist continuous_const).tendsto' (g 0) 0 (by
        simp [hw.zero, base_planePt])).eventually (Iio_mem_nhds hR₃0)
    · exact ((continuous_const.mul (Complex.continuous_re.comp (continuous_sideCoord σ))).tendsto'
        (g 0) 0 (by simp [hw.zero, sideCoord_zero (across_planePt p)])).eventually
        (Iio_mem_nhds hρ₃)
  obtain ⟨κ, hκ, hκsub⟩ := Metric.eventually_nhds_iff_ball.1 hmap
  obtain ⟨A, B, hnA, hnB, hprod, ⟨hXA, hτA⟩, hXB, hτB⟩ := hsmall (min κ δ) (lt_min hκ hδ)
  have hon : ∀ q : Fin 4 → ℝ, ‖q‖ < min κ δ → g q ∈ polyhedron → q 2 ≠ 0 →
      0 < τ * (sideCoord σ (g q)).re →
      (base (g q), τ * (sideCoord σ (g q)).re) ∈
          ({w | triGauge w = 1} ∩ closedBall p R₃) ×ˢ Ioo (0 : ℝ) ρ₃ ∧
        ψ (Φ (base (g q), τ * (sideCoord σ (g q)).re)) = q := by
    intro q hq hX h2 hpos'
    obtain ⟨hd, hlt⟩ := hκsub q (mem_ball_zero_iff.2 (hq.trans_le (min_le_left _ _)))
    obtain ⟨hqc, hG, -⟩ := hδq q (hq.le.trans (min_le_right _ _))
    obtain ⟨hgq, him, -⟩ := hw.band q hqc hG hX fun h => h2 (congrArg Complex.re h)
    refine ⟨⟨⟨hgq, hd.le⟩, hpos', hlt⟩, ?_⟩
    have : Φ (base (g q), τ * (sideCoord σ (g q)).re) = g q := by
      simp only [Φ, ← mul_assoc]
      rw [show τ * τ = 1 by rcases hτ with rfl | rfl <;> norm_num, one_mul, ← eq_bandPt hσ him]
    rw [this]
    exact hw.chart.1.leftInvOn_invFunOn hqc
  obtain ⟨za, ea⟩ := hon _ hnA hXA (left_ne_zero_of_mul hprod.ne) hτA
  obtain ⟨zb, eb⟩ := hon _ hnB hXB (right_ne_zero_of_mul hprod.ne) hτB
  have hsides : ∀ z ∈ ({w | triGauge w = 1} ∩ closedBall p R₃) ×ˢ Ioo (0 : ℝ) ρ₃,
      ∀ z' ∈ ({w | triGauge w = 1} ∩ closedBall p R₃) ×ˢ Ioo (0 : ℝ) ρ₃,
        0 < ψ (Φ z) 2 → 0 < ψ (Φ z') 2 := fun z hz z' hz' h =>
    pos_of_isPreconnected (hR₃pre.prod isPreconnected_Ioo) hVc (fun x hx => (hV x hx).2) hz hz' h
  rcases mul_neg_iff.1 hprod with ⟨h, h'⟩ | ⟨h', h⟩
  · have := hsides _ za _ zb (by rw [ea]; exact h)
    rw [eb] at this
    linarith
  · have := hsides _ zb _ za (by rw [eb]; exact h)
    rw [ea] at this
    linarith

/-- **The pushes near a side.**  Near a boundary point they are two continuous points, which over
the boundary lie on the two wings of the band. -/
theorem exists_patch {back : ℂ → Fin L.ambientDim → ℝ}
    (hbc : ContinuousOn back {w | triGauge w ≤ 1})
    (hb : ∀ w, triGauge w ≤ 1 → back w ∈ L.surface.space ∧ L.map (back w) = planePt w ∧
      (back w ∈ (L.surface.boundary 2).space ↔ triGauge w = 1))
    {p : ℂ} (hp : triGauge p = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpu : 0 ≤ σ * p.re) :
    ∃ R ∈ Ioc (0 : ℝ) (1 / 24), ∃ ε > (0 : ℝ), ∃ α β : ℂ × ℝ → Fin 4 → ℝ,
      ContinuousOn α (({w | triGauge w ≤ 1} ∩ closedBall p R) ×ˢ Ioc 0 ε) ∧
      ContinuousOn β (({w | triGauge w ≤ 1} ∩ closedBall p R) ×ˢ Ioc 0 ε) ∧
      ∀ w, triGauge w ≤ 1 → dist w p ≤ R → ∀ s ∈ Ioc (0 : ℝ) ε,
        L.pair (back w) s = s(α (w, s), β (w, s)) ∧ α (w, s) ≠ β (w, s) ∧
        (∀ e ∈ s(α (w, s), β (w, s)), dist (base e) p ≤ 1 / 48 ∧ ‖across e‖ ≤ 1 / 200) ∧
        (triGauge w < 1 → α (w, s) ∉ polyhedron ∧ β (w, s) ∉ polyhedron) ∧
        (triGauge w = 1 → (∀ e ∈ s(α (w, s), β (w, s)),
          triGauge (base e) = 1 ∧ (sideCoord σ e).im = 0) ∧
          0 < (sideCoord σ (α (w, s))).re ∧ (sideCoord σ (β (w, s))).re < 0) := by
  classical
  set B := (L.surface.boundary 2).space
  obtain ⟨hyC, hfy, hyB⟩ := hb p hp.le
  have hyB' := hyB.2 hp
  obtain ⟨g, N, ε₀, a, b, ⟨hg, -, -, hg0, -, hN, -, hplane, hX3⟩, htwo, hε₀, hab, hab0, hrest⟩ :=
    L.isPushOffAt (back p) hyC fun hS => (L.singular_interior hS).2 hyB'
  rw [hfy] at hg0
  have hyN : back p ∈ N := mem_of_mem_nhdsWithin hyC hN
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hz0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_of_mem_nhds hcube0
  -- the part of space where the triangle is in the plane of the chart
  obtain ⟨R₁, hR₁, hR₁sub⟩ := Metric.mem_nhdsWithin_iff.1
    (tendsto_nhdsWithin_iff.2 ⟨hbc p (show p ∈ {w | triGauge w ≤ 1} from hp.le),
      eventually_mem_nhdsWithin.mono fun w hw => (hb w hw).1⟩ hN)
  let Gd : Set (Fin 4 → ℝ) := {e | dist (base e) p < min R₁ (1 / 48) ∧ ‖across e‖ < 1 / 200}
  have hGd : IsOpen Gd := (isOpen_lt (continuous_base.dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_across.norm continuous_const)
  have hpGd : planePt p ∈ Gd := by
    refine ⟨?_, by rw [across_planePt, norm_zero]; norm_num⟩
    rw [base_planePt, dist_self]
    exact lt_min hR₁ (by norm_num)
  have hin : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ Gd → across (g q) = 0 →
      triGauge (base (g q)) ≤ 1 → normalCoord q = 0 := fun q hq hG h0 hle => by
    obtain ⟨q', hq', hn, hgq'⟩ := hplane _ (hR₁sub ⟨hG.1.trans_le (min_le_left _ _), hle⟩)
    rw [(hb _ hle).2.1, ← eq_planePt h0] at hgq'
    rwa [hg.1 hq hq' hgq'.symm]
  have hGu : ∀ e ∈ Gd, -(1 / 8) ≤ σ * (base e).re := fun e he => by
    have h := ((Complex.abs_re_le_norm (base e - p)).trans_lt
      (dist_eq_norm (base e) p ▸ he.1.trans_le (min_le_right _ _))).le
    rw [Complex.sub_re, abs_le] at h
    rcases hσ with rfl | rfl <;> linarith
  have hband : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ Gd → g q ∈ polyhedron → normalCoord q ≠ 0 →
      triGauge (base (g q)) = 1 ∧ (sideCoord σ (g q)).im = 0 ∧ (sideCoord σ (g q)).re ≠ 0 := by
    intro q hq hG hX hn
    rcases (mem_polyhedron_iff hσ (hGu _ hG) (sideCoord_small hσ hG.2.le).2).1 hX with h | ⟨h1, h2⟩
    · exact absurd (hin q hq hG h.1 h.2) hn
    · refine ⟨h1, h2, fun h0 => hn (hin q hq hG ?_ h1.le)⟩
      rw [eq_bandPt hσ h2, h0, bandPt_zero, across_planePt]
  -- the two points
  let T : Set ℂ := {w | triGauge w ≤ 1}
  have hdom : T ∩ ball p R₁ ⊆ T ∧ MapsTo back (T ∩ ball p R₁) N :=
    ⟨inter_subset_left, fun w hw => hR₁sub ⟨hw.2, hw.1⟩⟩
  have hpair : ContinuousOn (fun z : ℂ × ℝ => (a (back z.1) z.2, b (back z.1) z.2))
      ((T ∩ ball p R₁) ×ˢ Icc 0 ε₀) :=
    hab.comp (((hbc.mono hdom.1).comp continuousOn_fst fun z hz => hz.1).prodMk continuousOn_snd)
      fun z hz => ⟨hdom.2 hz.1, hz.2⟩
  have hcube : ∀ z ∈ (T ∩ ball p R₁) ×ˢ Icc 0 ε₀,
      a (back z.1) z.2 ∈ Icc (-1) 1 ∧ b (back z.1) z.2 ∈ Icc (-1) 1 := fun z hz => by
    rcases hz.2.1.eq_or_lt with h | h
    · exact h ▸ ⟨(hab0 _ (hdom.2 hz.1)).1, (hab0 _ (hdom.2 hz.1)).2.1⟩
    · exact ⟨(hrest _ (hdom.2 hz.1) _ ⟨h, hz.2.2⟩).1, (hrest _ (hdom.2 hz.1) _ ⟨h, hz.2.2⟩).2.1⟩
  have hga : ContinuousOn (fun z : ℂ × ℝ => g (a (back z.1) z.2)) ((T ∩ ball p R₁) ×ˢ Icc 0 ε₀) :=
    hg.continuousOn.comp (continuous_fst.comp_continuousOn hpair) fun z hz => (hcube z hz).1
  have hgb : ContinuousOn (fun z : ℂ × ℝ => g (b (back z.1) z.2)) ((T ∩ ball p R₁) ×ˢ Icc 0 ε₀) :=
    hg.continuousOn.comp (continuous_snd.comp_continuousOn hpair) fun z hz => (hcube z hz).2
  have hmem0 : (p, (0 : ℝ)) ∈ (T ∩ ball p R₁) ×ˢ Icc 0 ε₀ :=
    ⟨⟨hp.le, mem_ball_self hR₁⟩, le_rfl, hε₀.le⟩
  have hzero : a (back p) 0 = 0 ∧ b (back p) 0 = 0 := by
    obtain ⟨ha, hb', h1, h2⟩ := hab0 _ hyN
    exact ⟨hg.1 ha hz0 (by rw [h1, hfy, hg0]), hg.1 hb' hz0 (by rw [h2, hfy, hg0])⟩
  have hnear : ∀ᶠ z in 𝓝[(T ∩ ball p R₁) ×ˢ Icc 0 ε₀] (p, (0 : ℝ)),
      g (a (back z.1) z.2) ∈ Gd ∧ g (b (back z.1) z.2) ∈ Gd := by
    refine ((hga _ hmem0).eventually (hGd.mem_nhds ?_)).and
      ((hgb _ hmem0).eventually (hGd.mem_nhds ?_)) <;> simpa [hzero, hg0] using hpGd
  obtain ⟨t, ht, htsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  obtain ⟨R, hRpre, hR0, hRlt⟩ := ((eventually_isPreconnected_rim hp).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min t R₁) (1 / 24) by
      simp [ht, hR₁]) : ∀ᶠ R in 𝓝[>] (0 : ℝ), _)).exists
  obtain ⟨⟨hRt, hRR⟩, hR24⟩ := by simpa [lt_min_iff] using hRlt
  set ε := min ε₀ (t / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (half_pos ht)
  have hdomain : ∀ w, triGauge w ≤ 1 → dist w p ≤ R → ∀ s ∈ Ioc (0 : ℝ) ε,
      ((w, s) : ℂ × ℝ) ∈ (T ∩ ball p R₁) ×ˢ Icc 0 ε₀ ∧
        g (a (back w) s) ∈ Gd ∧ g (b (back w) s) ∈ Gd := fun w hw hd s hs => by
    have hmem : ((w, s) : ℂ × ℝ) ∈ (T ∩ ball p R₁) ×ˢ Icc 0 ε₀ :=
      ⟨⟨hw, hd.trans_lt hRR⟩, hs.1.le, hs.2.trans (min_le_left _ _)⟩
    refine ⟨hmem, htsub ⟨?_, hmem⟩⟩
    rw [mem_ball, Prod.dist_eq]
    refine max_lt (hd.trans_lt hRt) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2.trans (min_le_right _ _)]
  let K : Set (ℂ × ℝ) := ({w | triGauge w = 1} ∩ closedBall p R) ×ˢ Ioc 0 ε
  have hKpre : IsPreconnected K := hRpre.prod isPreconnected_Ioc
  let rα : ℂ × ℝ → ℝ := fun z => (sideCoord σ (g (a (back z.1) z.2))).re
  let rβ : ℂ × ℝ → ℝ := fun z => (sideCoord σ (g (b (back z.1) z.2))).re
  have hKfact : ∀ z ∈ K, rα z ≠ 0 ∧ rβ z ≠ 0 ∧ triGauge (base (g (a (back z.1) z.2))) = 1 ∧
      (sideCoord σ (g (a (back z.1) z.2))).im = 0 ∧
      triGauge (base (g (b (back z.1) z.2))) = 1 ∧ (sideCoord σ (g (b (back z.1) z.2))).im = 0 := by
    rintro ⟨w, s⟩ ⟨⟨hw, hd⟩, hs⟩
    obtain ⟨hm, hGa, hGb⟩ := hdomain w (le_of_eq hw) hd s hs
    obtain ⟨h1, h2, -, h3, h4, h5, -⟩ :=
      hrest _ (hdom.2 hm.1) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    obtain ⟨hXa, hXb, -⟩ := h5 ((hb w (le_of_eq hw)).2.2.2 hw)
    obtain ⟨a1, a2, a3⟩ := hband _ h1 hGa hXa h3
    obtain ⟨b1, b2, b3⟩ := hband _ h2 hGb hXb h4
    exact ⟨a3, b3, a1, a2, b1, b2⟩
  have hKc : ContinuousOn rα K ∧ ContinuousOn rβ K := by
    have hsub : K ⊆ (T ∩ ball p R₁) ×ˢ Icc 0 ε₀ := fun z hz =>
      (hdomain z.1 (le_of_eq hz.1.1) hz.1.2 z.2 hz.2).1
    exact ⟨(Complex.continuous_re.comp (continuous_sideCoord σ)).comp_continuousOn (hga.mono hsub),
      (Complex.continuous_re.comp (continuous_sideCoord σ)).comp_continuousOn (hgb.mono hsub)⟩
  have hpK : (p, ε) ∈ K := ⟨⟨hp, mem_closedBall_self hR0.le⟩, hε, le_rfl⟩
  -- they are not on one wing
  have hchart : IsSideChart σ p g Gd := ⟨hg, hg0, hX3, hGd, hpGd,
    fun e he => ⟨hGu e he, (sideCoord_small hσ he.2.le).2⟩, hin, hband⟩
  have hwings : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ¬∀ z ∈ K, 0 < τ * rα z ∧ 0 < τ * rβ z := by
    intro τ hτ hsame
    refine hchart.not_one_wing hp hσ hτ (htwo hyB') fun η hη => ?_
    have hc : ContinuousWithinAt (fun s => (a (back p) s, b (back p) s)) (Icc 0 ε₀) 0 :=
      ((hpair _ hmem0).comp (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun s hs => ⟨hmem0.1, hs⟩))
    have hev := hc.eventually (Metric.ball_mem_nhds _ hη)
    simp only [hzero.1, hzero.2] at hev
    rw [Prod.mk_zero_zero] at hev
    obtain ⟨s, hs1, hs2⟩ := ((hev.filter_mono (nhdsWithin_le_iff.2
      (mem_of_superset (Ioc_mem_nhdsGT hε₀) Ioc_subset_Icc_self) :
        𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 ε₀] 0)).and (Ioc_mem_nhdsGT hε)).exists
    rw [dist_zero_right, Prod.norm_def, max_lt_iff] at hs1
    obtain ⟨-, -, -, -, -, h5, -⟩ := hrest _ hyN s ⟨hs2.1, hs2.2.trans (min_le_left _ _)⟩
    obtain ⟨hXa, hXb, hprod⟩ := h5 hyB'
    obtain ⟨hτa, hτb⟩ := hsame (p, s) ⟨⟨hp, mem_closedBall_self hR0.le⟩, hs2⟩
    exact ⟨_, _, hs1.1, hs1.2, hprod, ⟨hXa, hτa⟩, hXb, hτb⟩
  -- so they are on the two wings
  have hsign : ∀ τ : ℝ, τ ≠ 0 → 0 < τ * rα (p, ε) → ∀ z ∈ K, 0 < τ * rα z := fun τ hτ h z hz =>
    pos_of_isPreconnected hKpre (continuousOn_const.mul hKc.1)
      (fun x hx => mul_ne_zero hτ (hKfact x hx).1) hpK hz h
  have hsignβ : ∀ τ : ℝ, τ ≠ 0 → 0 < τ * rβ (p, ε) → ∀ z ∈ K, 0 < τ * rβ z := fun τ hτ h z hz =>
    pos_of_isPreconnected hKpre (continuousOn_const.mul hKc.2)
      (fun x hx => mul_ne_zero hτ (hKfact x hx).2.1) hpK hz h
  have hsplit : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ z ∈ K, 0 < τ * rα z ∧ τ * rβ z < 0 := by
    obtain ⟨τ, hτ, hτα⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * rα (p, ε) := by
      rcases (hKfact _ hpK).1.lt_or_gt with h | h
      exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
    have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    have hne : 0 < (-τ) * rβ (p, ε) := by
      by_contra hnot
      refine hwings τ hτ fun z hz => ⟨hsign τ hτ0 hτα z hz, hsignβ τ hτ0 ?_ z hz⟩
      exact lt_of_le_of_ne (by linarith) (mul_ne_zero hτ0 (hKfact _ hpK).2.1).symm
    exact ⟨τ, hτ, fun z hz => ⟨hsign τ hτ0 hτα z hz, by
      linarith [hsignβ (-τ) (neg_ne_zero.2 hτ0) hne z hz]⟩⟩
  have hDsub : (T ∩ closedBall p R) ×ˢ Ioc 0 ε ⊆ (T ∩ ball p R₁) ×ˢ Icc 0 ε₀ := fun z hz =>
    (hdomain z.1 hz.1.1 hz.1.2 z.2 hz.2).1
  have hall : ∀ w, triGauge w ≤ 1 → dist w p ≤ R → ∀ s ∈ Ioc (0 : ℝ) ε,
      L.pair (back w) s = s(g (a (back w) s), g (b (back w) s)) ∧
      g (a (back w) s) ≠ g (b (back w) s) ∧
      (∀ e ∈ s(g (a (back w) s), g (b (back w) s)),
        dist (base e) p ≤ 1 / 48 ∧ ‖across e‖ ≤ 1 / 200) ∧
      (triGauge w < 1 → g (a (back w) s) ∉ polyhedron ∧ g (b (back w) s) ∉ polyhedron) := by
    intro w hw hd s hs
    obtain ⟨hm, hGa, hGb⟩ := hdomain w hw hd s hs
    obtain ⟨h1, h2, hP, -, -, -, h6⟩ :=
      hrest _ (hdom.2 hm.1) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    refine ⟨hP, fun heq => ?_, fun e he => ?_, fun hlt => ?_⟩
    · rcases hw.lt_or_eq with hlt | hrim
      · exact (h6 fun h => hlt.ne ((hb w hw).2.2.1 h)).2.2 (hg.1 h1 h2 heq)
      · obtain ⟨τ, -, hτ⟩ := hsplit
        have := hτ (w, s) ⟨⟨hrim, hd⟩, hs⟩
        simp only [rα, rβ, heq] at this
        linarith
    · rcases Sym2.mem_iff.1 he with rfl | rfl
      exacts [⟨(hGa.1.trans_le (min_le_right _ _)).le, hGa.2.le⟩,
        ⟨(hGb.1.trans_le (min_le_right _ _)).le, hGb.2.le⟩]
    · obtain ⟨hXa, hXb, -⟩ := h6 fun h => hlt.ne ((hb w hw).2.2.1 h)
      exact ⟨hXa, hXb⟩
  obtain ⟨τ, hτ, hτK⟩ := hsplit
  rcases hτ with rfl | rfl
  · refine ⟨R, ⟨hR0, by rw [one_div]; exact hR24.le⟩, ε, hε,
      fun z => g (a (back z.1) z.2), fun z => g (b (back z.1) z.2),
      hga.mono hDsub, hgb.mono hDsub, fun w hw hd s hs => ?_⟩
    obtain ⟨hP, hne, hsm, hoff⟩ := hall w hw hd s hs
    refine ⟨hP, hne, hsm, hoff, fun hrim => ⟨fun e he => ?_, ?_⟩⟩
    · obtain ⟨-, -, a1, a2, b1, b2⟩ := hKfact (w, s) ⟨⟨hrim, hd⟩, hs⟩
      rcases Sym2.mem_iff.1 he with rfl | rfl
      exacts [⟨a1, a2⟩, ⟨b1, b2⟩]
    · simpa [rα, rβ] using hτK (w, s) ⟨⟨hrim, hd⟩, hs⟩
  · refine ⟨R, ⟨hR0, by rw [one_div]; exact hR24.le⟩, ε, hε,
      fun z => g (b (back z.1) z.2), fun z => g (a (back z.1) z.2),
      hgb.mono hDsub, hga.mono hDsub, fun w hw hd s hs => ?_⟩
    obtain ⟨hP, hne, hsm, hoff⟩ := hall w hw hd s hs
    refine ⟨hP.trans Sym2.eq_swap, hne.symm, fun e he => hsm e (by rwa [Sym2.eq_swap]),
      fun h => (hoff h).symm, fun hrim => ⟨fun e he => ?_, ?_⟩⟩
    · obtain ⟨-, -, a1, a2, b1, b2⟩ := hKfact (w, s) ⟨⟨hrim, hd⟩, hs⟩
      rcases Sym2.mem_iff.1 he with rfl | rfl
      exacts [⟨b1, b2⟩, ⟨a1, a2⟩]
    · have := hτK (w, s) ⟨⟨hrim, hd⟩, hs⟩
      simp only [rα, rβ] at this
      constructor <;> linarith

end Geometry.SimplicialComplex.HalfTurnTriangle

end
