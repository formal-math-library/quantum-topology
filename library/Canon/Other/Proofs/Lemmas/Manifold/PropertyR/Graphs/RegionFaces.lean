import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions

/-!
# The faces of a fat-vertex graph with shrunk vertices

The spoked graph of a fat-vertex graph in the sphere has a point for each vertex, and each arc
carried on along its rays to the centres. Its complement is the disjoint union of the extended
sectors, each a region of the fat-vertex graph with the open sectors of the discs at its corners.
Their closures cover the sphere and meet only in the spoked graph. If a region has connected
complement, its corners are joined in the extended sector off any set that meets the region in a
closed set and misses the open sectors of the discs.

## Main definitions

* `Canon.PropertyR.SphereGraph.spoked`, `Canon.PropertyR.SphereGraph.innerWedge`,
  `Canon.PropertyR.SphereGraph.extendedSector`

## Main results

* `Canon.PropertyR.SphereGraph.exists_mem_closure_extendedSector`
* `Canon.PropertyR.SphereGraph.closure_extendedSector_inter_subset`
* `Canon.PropertyR.SphereGraph.exists_joining`
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology Real

namespace Canon.PropertyR.SphereGraph

variable {V D : Type*} (G : SphereGraph V D)

/-- The arcs carried on along their rays to the centres of their vertices. -/
def spoked : Set Sphere2 :=
  (⋃ d, G.chart (G.base d) '' ((fun r : ℝ => (r : ℂ) * G.point d) '' Icc 0 1)) ∪
    ⋃ d, G.arc d '' Icc 0 1

/-- The open sector after a dart, down to the centre of its vertex. -/
def innerWedge (d : D) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * (exp ((p.2 : ℝ) * I) * G.point d)) ''
    (Ioo 0 2 ×ˢ Ioo 0 (G.gap d))

/-- The region after a dart with the open sectors of the discs at its corners. -/
def extendedSector (d : D) : Set Sphere2 :=
  G.sector d ∪ ⋃ e ∈ {e | G.sector e = G.sector d}, G.chart (G.base e) '' G.innerWedge e

theorem wedge_subset_innerWedge (d : D) : G.wedge d ⊆ G.innerWedge d :=
  image_mono (prod_mono (Ioo_subset_Ioo_left zero_le_one) subset_rfl)

theorem innerWedge_subset_ball (d : D) : G.innerWedge d ⊆ ball 0 2 := by
  rintro _ ⟨⟨ρ, φ⟩, ⟨hρ, -⟩, rfl⟩
  rw [mem_ball_zero_iff, G.norm_of_wedge d ρ φ hρ.1.le]
  exact hρ.2

theorem isPreconnected_innerWedge (d : D) : IsPreconnected (G.innerWedge d) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

theorem isOpen_innerWedge (d : D) : IsOpen (G.innerWedge d) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩
  set w₀ := (ρ : ℂ) * (exp ((φ : ℝ) * I) * G.point d)
  have hne : w₀ ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hρ.1.ne') (mul_ne_zero (exp_ne_zero _) (G.point_ne_zero d))
  have hn : ‖w₀‖ = ρ := G.norm_of_wedge d ρ φ hρ.1.le
  have hc : ContinuousAt (fun w : ℂ => (‖w‖, φ + (w / w₀).arg)) w₀ :=
    continuous_norm.continuousAt.prodMk (continuousAt_const.add
      ((continuousAt_arg (by rw [div_self hne]; exact one_mem_slitPlane)).comp
        (continuousAt_id.div_const _)))
  filter_upwards [hc.eventually_mem (prod_mem_nhds (Ioo_mem_nhds (hn ▸ hρ.1) (hn ▸ hρ.2))
    (Ioo_mem_nhds (by simpa [div_self hne] using hφ.1) (by simpa [div_self hne] using hφ.2)))]
    with w hw
  refine ⟨(‖w‖, φ + (w / w₀).arg), hw, ?_⟩
  have e := norm_mul_exp_arg_mul_I (w / w₀)
  rw [norm_div, hn] at e
  show (‖w‖ : ℂ) * (exp (((φ + (w / w₀).arg : ℝ) : ℂ) * I) * G.point d) = w
  calc (‖w‖ : ℂ) * (exp (((φ + (w / w₀).arg : ℝ) : ℂ) * I) * G.point d)
      = (((‖w‖ / ρ : ℝ) : ℂ) * exp (((w / w₀).arg : ℝ) * I)) * w₀ := by
        have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.1.ne'
        generalize (w / w₀).arg = α
        simp only [w₀]
        push_cast
        rw [add_mul, exp_add]
        field_simp
    _ = w := by rw [e, div_mul_cancel₀ _ hne]

theorem continuousOn_chart_innerWedge (d : D) :
    ContinuousOn (G.chart (G.base d)) (G.innerWedge d) :=
  (G.continuousOn_chart _).mono (G.innerWedge_subset_ball d)

/-- An open sector of a disc meets no ray of its vertex. -/
theorem innerWedge_ne_ray {d e : D} (he : G.base e = G.base d) {w : ℂ} (hw : w ∈ G.innerWedge d)
    {r : ℝ} (hr : 0 ≤ r) : w ≠ (r : ℂ) * G.point e := by
  obtain ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩ := hw
  intro h
  have hn := congrArg (‖·‖) h
  simp only [G.norm_of_wedge d ρ φ hρ.1.le] at hn
  rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg hr, mul_one] at hn
  subst hn
  exact G.gap_free d he hφ (mul_left_cancel₀ (ofReal_ne_zero.2 hρ.1.ne') h).symm

theorem disjoint_innerWedge_spoked (d : D) :
    Disjoint (G.chart (G.base d) '' G.innerWedge d) G.spoked := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ (h | h)
  · obtain ⟨e, _, ⟨r, hr, rfl⟩, he⟩ := mem_iUnion.1 h
    have hball : (r : ℂ) * G.point e ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg hr.1]
      linarith [hr.2]
    have hv : G.base e = G.base d := G.disjoint_chart.eq fun hd => hd.ne_of_mem
      (mem_image_of_mem _ hball) (mem_image_of_mem _ (G.innerWedge_subset_ball d hw)) he
    rw [hv] at he
    exact G.innerWedge_ne_ray hv hw hr.1
      (G.injOn_chart _ hball (G.innerWedge_subset_ball d hw) he).symm
  · obtain ⟨e, r, he, hr, hwr⟩ := (G.chart_mem_arcs _ w (G.innerWedge_subset_ball d hw)).1 h
    exact G.innerWedge_ne_ray he hw (zero_le_one.trans hr.1) hwr

/-- Outside the disc an open sector of the disc is in the region after its dart. -/
theorem chart_innerWedge_mem_sector {d : D} {w : ℂ} (hw : w ∈ G.innerWedge d) (h1 : 1 < ‖w‖) :
    G.chart (G.base d) w ∈ G.sector d := by
  refine G.chart_wedge_subset_sector d (mem_image_of_mem _ ?_)
  obtain ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩ := hw
  rw [G.norm_of_wedge d ρ φ hρ.1.le] at h1
  exact ⟨(ρ, φ), ⟨⟨h1, hρ.2⟩, hφ⟩, rfl⟩

/-- An open sector of a disc meets the regions only in that after its dart. -/
theorem sector_eq_of_mem {d e : D} {y : Sphere2} (hy : y ∈ G.chart (G.base d) '' G.innerWedge d)
    (hye : y ∈ G.sector e) : G.sector d = G.sector e := by
  obtain ⟨w, hw, rfl⟩ := hy
  have h1 : 1 < ‖w‖ := by
    by_contra! hle
    exact connectedComponentIn_subset _ _ hye
      (Or.inl (mem_iUnion.2 ⟨_, w, mem_closedBall_zero_iff.2 hle, rfl⟩))
  exact (connectedComponentIn_eq (G.chart_innerWedge_mem_sector hw h1)).trans
    (connectedComponentIn_eq hye).symm

/-- Open sectors of the discs that meet lie at corners of one region. -/
theorem sector_eq_of_innerWedge {d e : D} {y : Sphere2}
    (hd : y ∈ G.chart (G.base d) '' G.innerWedge d)
    (he : y ∈ G.chart (G.base e) '' G.innerWedge e) : G.sector d = G.sector e := by
  obtain ⟨w, hw, rfl⟩ := hd
  obtain ⟨w', hw', h⟩ := he
  have hv : G.base e = G.base d := G.disjoint_chart.eq fun hd => hd.ne_of_mem
    (mem_image_of_mem _ (G.innerWedge_subset_ball e hw'))
    (mem_image_of_mem _ (G.innerWedge_subset_ball d hw)) h
  rw [hv] at h
  obtain rfl := G.injOn_chart _ (G.innerWedge_subset_ball e hw') (G.innerWedge_subset_ball d hw) h
  -- both contain the point of radius three halves in that direction
  obtain ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, hp⟩ := hw
  obtain ⟨⟨ρ', φ'⟩, ⟨hρ', hφ'⟩, hp'⟩ := hw'
  simp only at hp hp'
  have hn := congrArg (‖·‖) (hp.trans hp'.symm)
  simp only [G.norm_of_wedge d ρ φ hρ.1.le, G.norm_of_wedge e ρ' φ' hρ'.1.le] at hn
  subst hn
  have hq := mul_left_cancel₀ (ofReal_ne_zero.2 hρ.1.ne') (hp.trans hp'.symm)
  refine G.sector_eq_of_mem (y := G.chart (G.base d)
    ((3 / 2 : ℝ) * (exp ((φ : ℝ) * I) * G.point d)))
    (mem_image_of_mem _ ⟨(3 / 2, φ), ⟨⟨by norm_num, by norm_num⟩, hφ⟩, rfl⟩) ?_
  rw [hq, ← hv]
  exact G.chart_wedge_subset_sector e
    (mem_image_of_mem _ ⟨(3 / 2, φ'), ⟨⟨by norm_num, by norm_num⟩, hφ'⟩, rfl⟩)

theorem disjoint_extendedSector {d e : D} (h : G.sector d ≠ G.sector e) :
    Disjoint (G.extendedSector d) (G.extendedSector e) := by
  rw [disjoint_left]
  rintro y (hd | hd) (he | he)
  · exact h ((connectedComponentIn_eq hd).trans (connectedComponentIn_eq he).symm)
  · obtain ⟨b, hb, hy⟩ := mem_iUnion₂.1 he
    exact h ((G.sector_eq_of_mem hy hd).symm.trans hb)
  · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hd
    exact h ((ha : G.sector a = _).symm.trans (G.sector_eq_of_mem hy he))
  · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hd
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 he
    exact h ((ha : G.sector a = _).symm.trans ((G.sector_eq_of_innerWedge hya hyb).trans hb))

theorem chart_innerWedge_subset_extendedSector {d e : D} (h : G.sector e = G.sector d) :
    G.chart (G.base e) '' G.innerWedge e ⊆ G.extendedSector d := fun _ hy =>
  Or.inr (mem_iUnion₂.2 ⟨e, h, hy⟩)

theorem isPreconnected_extendedSector (d : D) : IsPreconnected (G.extendedSector d) := by
  have hR : IsPreconnected (G.sector d) := isPreconnected_connectedComponentIn
  refine isPreconnected_of_forall (G.sectorPoint d) fun y hy => ?_
  rcases hy with hy | hy
  · exact ⟨G.sector d, subset_union_left, mem_connectedComponentIn (G.sectorPoint_notMem d), hy,
      hR⟩
  obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
  refine ⟨G.sector d ∪ G.chart (G.base e) '' G.innerWedge e,
    union_subset subset_union_left (G.chart_innerWedge_subset_extendedSector he),
    Or.inl (mem_connectedComponentIn (G.sectorPoint_notMem d)), Or.inr hy, ?_⟩
  obtain ⟨w, hw, hwp⟩ := G.sectorPoint_mem e
  exact hR.union (G.sectorPoint e) (he ▸ mem_connectedComponentIn (G.sectorPoint_notMem e))
    ⟨w, G.wedge_subset_innerWedge e hw, hwp⟩
    ((G.isPreconnected_innerWedge e).image _ (G.continuousOn_chart_innerWedge e))

variable [Finite V] [Finite D]

theorem isOpen_extendedSector (d : D) : IsOpen (G.extendedSector d) :=
  G.isClosed_carrier.isOpen_compl.connectedComponentIn.union
    (isOpen_biUnion fun e _ => G.isOpen_image_chart _ (G.isOpen_innerWedge e)
      (G.innerWedge_subset_ball e))

variable [Nonempty V] (hbase : Surjective G.base)
include hbase

/-- Off the spoked graph the extended sectors fill the sphere. -/
theorem exists_mem_extendedSector {y : Sphere2} (hy : y ∉ G.spoked) :
    ∃ d, y ∈ G.extendedSector d := by
  by_cases hc : y ∈ G.carrier
  · rcases hc with h | h
    · obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 h
      have hray : ∀ d, G.base d = v → w ≠ (‖w‖ : ℂ) * G.point d := fun d hd e => hy <| Or.inl <|
        mem_iUnion.2 ⟨d, w, ⟨‖w‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hw⟩, e.symm⟩,
          by rw [hd]⟩
      obtain ⟨d₀, hd₀⟩ := hbase v
      have hw0 : w ≠ 0 := fun h => hray d₀ hd₀ (by simp [h])
      obtain ⟨d, hd, φ, ⟨hφ0, hφ⟩, he⟩ := G.exists_angle (S := {d | G.base d = v}) ⟨d₀, hd₀⟩
        (fun d hd => (G.base_rotation d).trans hd) hw0
      refine ⟨d, G.chart_innerWedge_subset_extendedSector rfl ⟨w, ⟨(‖w‖, φ), ⟨⟨norm_pos_iff.2 hw0,
        (mem_closedBall_zero_iff.1 hw).trans_lt one_lt_two⟩, hφ0.lt_of_ne ?_, hφ⟩, he.symm⟩,
        by rw [show G.base d = v from hd]⟩⟩
      rintro rfl
      exact hray d hd (by simpa using he)
    · exact absurd (Or.inr h) hy
  · obtain ⟨d, hd⟩ := G.exists_sector_eq hbase hc
    exact ⟨d, Or.inl (hd ▸ mem_connectedComponentIn hc)⟩

/-- The closures of two different extended sectors meet only in the spoked graph. -/
theorem closure_extendedSector_inter_subset {d e : D} (h : G.sector d ≠ G.sector e) :
    closure (G.extendedSector d) ∩ closure (G.extendedSector e) ⊆ G.spoked := by
  rintro y ⟨hd, he⟩
  by_contra hy
  obtain ⟨c, hc⟩ := G.exists_mem_extendedSector hbase hy
  have key : ∀ a, y ∈ closure (G.extendedSector a) → G.sector c = G.sector a := fun a ha => by
    by_contra hne
    obtain ⟨z, hzc, hza⟩ := mem_closure_iff.1 ha _ (G.isOpen_extendedSector c) hc
    exact disjoint_left.1 (G.disjoint_extendedSector hne) hzc hza
  exact h ((key d hd).symm.trans (key e he))

/-- The closures of the extended sectors fill the sphere. -/
theorem exists_mem_closure_extendedSector (y : Sphere2) :
    ∃ d, y ∈ closure (G.extendedSector d) := by
  have hseg : ∀ d, ∀ r ∈ Icc (0 : ℝ) 1,
      G.chart (G.base d) ((r : ℂ) * G.point d) ∈ closure (G.extendedSector d) := fun d r hr => by
    obtain ⟨hg, -⟩ := G.gap_mem d
    set f : ℝ → ℂ := fun t => ((r + t : ℝ) : ℂ) * (exp ((t : ℝ) * I) * G.point d)
    have hf : Tendsto f (𝓝[>] 0) (𝓝 ((r : ℂ) * G.point d)) :=
      ((show Continuous f by fun_prop).tendsto' 0 _ (by simp [f])).mono_left nhdsWithin_le_nhds
    have hball : (r : ℂ) * G.point d ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg hr.1]
      linarith [hr.2]
    refine mem_closure_of_tendsto
      (((G.continuousOn_chart _).continuousAt (isOpen_ball.mem_nhds hball)).tendsto.comp hf) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hg one_pos))] with t ht (ht' : t < min (G.gap d) 1)
    have ht'' : 0 < t := ht
    refine G.chart_innerWedge_subset_extendedSector rfl (mem_image_of_mem _
      ⟨(r + t, t), ⟨⟨by linarith [hr.1], ?_⟩, ht'', lt_of_lt_of_le ht' (min_le_left _ _)⟩, rfl⟩)
    linarith [hr.2, lt_of_lt_of_le ht' (min_le_right _ _)]
  by_cases hy : y ∈ G.spoked
  · rcases hy with h | h
    · obtain ⟨d, _, ⟨r, hr, rfl⟩, rfl⟩ := mem_iUnion.1 h
      exact ⟨d, hseg d r hr⟩
    · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact ⟨d, by simpa [G.arc_zero] using hseg d 1 ⟨zero_le_one, le_rfl⟩⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact ⟨G.flip d, by simpa [G.arc_one] using hseg (G.flip d) 1 ⟨zero_le_one, le_rfl⟩⟩
      · exact ⟨d, closure_mono subset_union_left (G.arc_mem_closure ⟨h0, h1⟩).1⟩
  · obtain ⟨d, hd⟩ := G.exists_mem_extendedSector hbase hy
    exact ⟨d, subset_closure hd⟩

omit hbase [Nonempty V] in
/-- If a region has connected complement, the open sectors of the discs at its corners are joined
in its extended sector off a set that misses them and is closed off the carrier. -/
theorem exists_joining {d : D} (hd : IsPreconnected (G.sector d)ᶜ) {Z : Set Sphere2}
    (hZ : IsClosed (Z \ G.carrier))
    (hZw : ∀ e, Disjoint (G.chart (G.base e) '' G.innerWedge e) Z) :
    ∃ A, IsPreconnected A ∧ A ⊆ G.extendedSector d \ Z ∧
      ∀ e, G.sector e = G.sector d → G.chart (G.base e) '' G.innerWedge e ⊆ A := by
  set R := G.sector d
  have hRo : IsOpen R := G.isClosed_carrier.isOpen_compl.connectedComponentIn
  have hC : IsClosed ((Z \ G.carrier) ∩ R) := by
    have : (Z \ G.carrier) ∩ R = (Z \ G.carrier) ∩ closure R :=
      Subset.antisymm (inter_subset_inter_right _ subset_closure) fun y hy => ⟨hy.1,
        closure_connectedComponentIn_inter_subset_of_isOpen G.isClosed_carrier.isOpen_compl _
          ⟨hy.2, hy.1.2⟩⟩
    rw [this]
    exact hZ.inter isClosed_closure
  obtain ⟨W, hWo, hRW, hWC, hW⟩ := Sphere2.exists_isPreconnected_inter_of_isPreconnected_compl
    hRo isPreconnected_connectedComponentIn hd hC inter_subset_right
  let T : D → Set Sphere2 := fun e => G.chart (G.base e) '' G.innerWedge e
  -- every open sector of a disc at a corner reaches the collar
  have hmeet : ∀ e, G.sector e = R → ((W ∩ R) ∩ T e).Nonempty := fun e he => by
    obtain ⟨hg, -⟩ := G.gap_mem e
    set q : ℂ := exp ((G.gap e / 2 : ℝ) * I) * G.point e
    have hq : ‖q‖ = 1 := by rw [norm_mul, G.norm_point, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hball : q ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, hq]; norm_num
    have hqR : G.chart (G.base e) q ∈ W := hRW fun h => connectedComponentIn_subset _ _ h
      (Or.inl (mem_iUnion.2 ⟨_, q, by simp [hq], rfl⟩))
    have hlim : Tendsto (fun t : ℝ => G.chart (G.base e) (((1 + t : ℝ) : ℂ) * q)) (𝓝[>] 0)
        (𝓝 (G.chart (G.base e) q)) :=
      ((G.continuousOn_chart _).continuousAt (isOpen_ball.mem_nhds hball)).tendsto.comp
        (((show Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * q by fun_prop).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds)
    obtain ⟨t, ⟨hW', ht⟩, ht'⟩ := (((hlim.eventually_mem (hWo.mem_nhds hqR)).and
      self_mem_nhdsWithin).and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).exists
    have ht0 : (0 : ℝ) < t := ht
    have ht1 : t < 1 := ht'
    have hmem : ((1 + t : ℝ) : ℂ) * q ∈ G.innerWedge e :=
      ⟨(1 + t, G.gap e / 2), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
    refine ⟨_, ⟨hW', he ▸ G.chart_innerWedge_mem_sector hmem ?_⟩, mem_image_of_mem _ hmem⟩
    rw [norm_mul, hq, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨(W ∩ R) ∪ ⋃ e ∈ {e | G.sector e = R}, T e, ?_, ?_,
    fun e he => subset_union_of_subset_right (subset_biUnion_of_mem (u := T)
      (show e ∈ _ from he)) _⟩
  · obtain ⟨x₀, hx₀⟩ := hmeet d rfl
    refine isPreconnected_of_forall x₀ fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨W ∩ R, subset_union_left, hx₀.1, hy, hW⟩
    obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨(W ∩ R) ∪ T e, union_subset_union_right _ (subset_biUnion_of_mem (u := T) he),
      Or.inl hx₀.1, Or.inr hy, hW.union' (hmeet e he)
        ((G.isPreconnected_innerWedge e).image _ (G.continuousOn_chart_innerWedge e))⟩
  · rintro y (hy | hy)
    · exact ⟨Or.inl hy.2, fun h => disjoint_left.1 hWC hy.1
        ⟨⟨h, connectedComponentIn_subset _ _ hy.2⟩, hy.2⟩⟩
    · obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
      exact ⟨G.chart_innerWedge_subset_extendedSector he hy, disjoint_left.1 (hZw e) hy⟩

end Canon.PropertyR.SphereGraph

end
