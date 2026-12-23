/-
The ends of a capped surface are the pairs of neighbouring cusps.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.BoundarySuccessor
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCapped
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcPairs
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# Ends and neighbouring cusps

Let an ideal triangulation on a Farey set live in the universal cover of a capped surface without
its free boundary. The boundary of this surface consists of the open segments of the half plane
charts. They are the boundary edges of every ideal triangulation. So two cusps are neighbours
exactly when they are the ends of a lift of the half circle around such a segment.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.exists_equiv_edgeSet`: segments are boundary edges.
* `StatementNotions.OpenModuli.neighbours_iff_end`: neighbours are the ends of lifted half circles.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT FareySet FareySet.IdealTriangulation Surface GarsideBaxter.DonaldsonThomas

/-- The points of a side of the ideal triangle. -/
def onSide (k : Fin 3) (t : Ioo (0 : ℝ) 1) : idealTriangle := ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩

/-- The points of a side are those where a coordinate vanishes. -/
theorem range_onSide (k : Fin 3) :
    range (onSide k) = {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  ext x
  refine ⟨fun ⟨t, ht⟩ => ht ▸ sideAt_add_two k t, fun hx => ?_⟩
  exact ⟨⟨(x : Fin 3 → ℝ) (k + 1), (idealTriangle_pos_of_side x.2 hx).2,
    idealTriangle_lt_one x.2 _⟩, Subtype.ext (eq_sideAt x.2 hx).symm⟩

/-- A side is closed in the ideal triangle. -/
theorem isClosedEmbedding_onSide (k : Fin 3) : IsClosedEmbedding (onSide k) := by
  refine ⟨.of_comp ((continuous_pi fun i => ?_).subtype_mk _)
    ((continuous_apply (k + 1)).comp continuous_subtype_val) ?_, ?_⟩
  · unfold sideAt
    split_ifs <;> fun_prop
  · have h : (fun x : idealTriangle => (x : Fin 3 → ℝ) (k + 1)) ∘ onSide k = Subtype.val :=
      funext fun t => sideAt_add_one k t
    exact h ▸ IsEmbedding.subtypeVal
  · rw [range_onSide]
    exact isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val) continuous_const

/-- A side of a face of an ideal triangulation is a closed arc of the surface. -/
theorem isClosedEmbedding_faceMap_onSide {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) (f : F) (k : Fin 3) :
    IsClosedEmbedding (T.faceMap f ∘ onSide k) :=
  .of_continuous_injective_isClosedMap
    ((T.continuous_faceMap f).comp (isClosedEmbedding_onSide k).continuous)
    (fun s t h => Subtype.ext ((T.isSidePoint_faceMap_sideAt f k s.2.1 s.2.2).param_eq
      (h.symm.subst (motive := T.IsSidePoint f k t)
        (T.isSidePoint_faceMap_sideAt f k t.2.1 t.2.2))))
    ((T.isClosedMap_faceMap f).comp (isClosedEmbedding_onSide k).isClosedMap)

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι)

/-- The open segment of a half plane chart, run by decreasing edge coordinate. -/
def segment (i : ι) (t : Ioo (0 : ℝ) 1) : {x : M.carrier // x ∉ M.free} :=
  ⟨M.cap i (edgePoint (1 - 2 * t)), fun h => h.2 i _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ rfl⟩

/-- A segment is embedded. -/
theorem isEmbedding_segment (i : ι) : IsEmbedding (M.segment i) := by
  have hc : Continuous fun t : Ioo (0 : ℝ) 1 => edgePoint (1 - 2 * t) :=
    continuous_edgePoint.comp (by fun_prop)
  have he : IsEmbedding fun t : Ioo (0 : ℝ) 1 => edgePoint (1 - 2 * t) := by
    refine .of_comp hc (g := fun y : EuclideanHalfSpace 2 => (1 - y.1 1) / 2) ?_ ?_
    · have : Continuous fun y : EuclideanHalfSpace 2 => y.1 := continuous_subtype_val
      fun_prop
    · convert IsEmbedding.subtypeVal using 1
      funext t
      show (1 - (1 - 2 * (t : ℝ))) / 2 = t
      ring
  have h := ((M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenEmbedding_of_injective
    (M.injective_cap i)).isEmbedding.comp he
  exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h

/-- The points of a segment. -/
theorem mem_range_segment_iff {i : ι} {x : {x : M.carrier // x ∉ M.free}} :
    x ∈ range (M.segment i) ↔ ∃ u ∈ Ioo (-1 : ℝ) 1, M.cap i (edgePoint u) = x.1 := by
  refine ⟨fun ⟨t, ht⟩ => ht ▸ ⟨_, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, rfl⟩,
    fun ⟨u, hu, hx⟩ => ⟨⟨(1 - u) / 2, by linarith [hu.2], by linarith [hu.1]⟩, Subtype.ext ?_⟩⟩
  rw [← hx]
  exact congrArg (fun u => M.cap i (edgePoint u)) (by ring)

/-- The boundary of the surface without the free boundary consists of the segments. -/
theorem mem_boundary_iff_exists_segment {x : {x : M.carrier // x ∉ M.free}} :
    x.1 ∈ (𝓡∂ 2).boundary M.carrier ↔ ∃ i, x ∈ range (M.segment i) := by
  refine ⟨fun hx => ?_, fun ⟨i, t, ht⟩ => ht ▸ ?_⟩
  · by_contra h
    exact x.2 ⟨hx, fun i u hu hux => h ⟨i, M.mem_range_segment_iff.2 ⟨u, hu, hux⟩⟩⟩
  · show M.cap i _ ∈ _
    rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      Manifold.HalfSpace.mem_boundary_iff]
    rfl

/-- **Segments are boundary edges** of the surface without the free boundary. -/
theorem exists_equiv_edgeSet [Finite ι] {F E : Type*}
    (T : Surface.IdealTriangulation {x : M.carrier // x ∉ M.free} F E) :
    ∃ e : ι ≃ {e // T.IsBoundaryEdge e}, ∀ i, range (M.segment i) = T.edgeSet (e i) := by
  have := T.finite_edges
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : ConnectedSpace (Ioo (0 : ℝ) 1) := ⟨‹_›⟩
  let U : TopologicalSpace.Opens M.carrier := ⟨M.freeᶜ, M.isClosed_free.isOpen_compl⟩
  refine FinitePieces.exists_equiv (D := fun e : {e // T.IsBoundaryEdge e} => T.edgeSet e)
    (fun i => isConnected_range (M.isEmbedding_segment i).continuous) (fun i => ?_)
    (fun i j hij => ?_) (fun e => T.isConnected_edgeSet e) (fun e => T.isClosed_edgeSet e)
    (fun e e' hne => T.edgeSet_disjoint (Subtype.coe_injective.ne hne)) ?_
  · have h : range (M.segment i) = Subtype.val ⁻¹'
        ((𝓡∂ 2).boundary M.carrier ∩ M.cap i '' {y | ‖y.1‖ ≤ 1}) := by
      ext x
      refine ⟨fun hx => ⟨M.mem_boundary_iff_exists_segment.2 ⟨i, hx⟩, ?_⟩, fun ⟨hx, y, _, hy⟩ => ?_⟩
      · obtain ⟨u, hu, hux⟩ := M.mem_range_segment_iff.1 hx
        refine ⟨_, ?_, hux⟩
        simpa [edgePoint_val, norm_smul] using (abs_lt.2 hu).le
      · obtain ⟨j, t, rfl⟩ := M.mem_boundary_iff_exists_segment.1 hx
        obtain rfl : j = i := by_contra fun hji =>
          Set.disjoint_left.1 (M.disjoint_cap hji) ⟨_, rfl⟩ ⟨y, hy⟩
        exact ⟨t, rfl⟩
    rw [h]
    exact ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).inter ((isCompact_halfPlane
      1).image (M.isLocalDiffeomorph_cap i).contMDiff.continuous).isClosed).preimage
      continuous_subtype_val
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact Set.disjoint_left.1 (M.disjoint_cap hij) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val ht⟩
  · ext x
    rw [mem_iUnion, ← M.mem_boundary_iff_exists_segment, mem_iUnion]
    exact (Surface.IdealTriangulation.coe_mem_boundary_iff (U := U) T x).trans
      ⟨fun ⟨e, he, hx⟩ => ⟨⟨e, he⟩, hx⟩, fun ⟨e, hx⟩ => ⟨e.1, e.2, hx⟩⟩

/-- Half a circle of radius `5 / 4`, flattened to the segment. -/
private def swing (s t : I) : EuclideanHalfSpace 2 :=
  ⟨!₂[s * (5 / 4 * Real.sin (π * t)),
    (1 - s) * (1 - 2 * t) + s * (5 / 4 * Real.cos (π * t))],
    mul_nonneg s.2.1 (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)))⟩

private theorem swing_zero (t : I) : swing 0 t = edgePoint (1 - 2 * t) := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [swing, edgePoint]

private theorem continuous_swing : Continuous fun q : I × I => swing q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The ends slide in the free boundary. -/
private theorem swing_mem_free (i : ι) (s : I) :
    M.cap i (swing s 0) ∈ M.free ∧ M.cap i (swing s 1) ∈ M.free := by
  have key : ∀ t, Real.sin (π * (t : I)) = 0 → 1 ≤ |(swing s t).1 1| →
      M.cap i (swing s t) ∈ M.free := fun t h0 h1 => M.cap_mem_free.2
    ⟨by show (s : ℝ) * (5 / 4 * _) = 0; rw [h0]; simp,
      h1.trans (PiLp.norm_apply_le (swing s t).1 1)⟩
  have hs := s.2.1
  refine ⟨key 0 (by simp) ?_, key 1 (by simp) ?_⟩
  · refine le_abs.2 (.inl ?_)
    simp [swing]
    linarith
  · refine le_abs.2 (.inr ?_)
    simp [swing]
    linarith

/-- The inside stays off the free boundary. -/
private theorem swing_notMem_free (i : ι) (s : I) (t : Ioo (0 : ℝ) 1) :
    M.cap i (swing s (toUnitInterval t)) ∉ M.free := fun h => by
  by_cases hs : s = 0
  · subst hs
    rw [swing_zero] at h
    exact (M.segment i t).2 h
  · have h0 : (s : ℝ) * (5 / 4 * Real.sin (π * t)) = 0 := (M.cap_mem_free.1 h).1
    have h1 : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos t.2.1) (mul_lt_of_lt_one_right Real.pi_pos t.2.2)
    have h2 : (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.2 hs
    exact (mul_pos h2 (mul_pos (by norm_num) h1)).ne' h0

/-- The half circle around a segment. -/
private theorem exists_halfCircle (i : ι) : ∃ γ : I → M.carrier, ∀ (t : I)
    (x : EuclideanHalfSpace 2), x.1 = !₂[5 / 4 * Real.sin (π * t), 5 / 4 * Real.cos (π * t)] →
      γ t = M.cap i x :=
  ⟨fun t => M.cap i (swing 1 t), fun t x hx => congrArg _ (Subtype.ext (by simp [swing, hx]))⟩

variable {M} {E G C κ : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] {p : E → {x : M.carrier // x ∉ M.free}}
  {cusp : C → Filter E}

/-- The half circle around a segment has the same lifts as the segment, up to homotopy. -/
theorem exists_isLiftedArc_iff (T : FareySet.IdealTriangulation G p cusp κ) {i : ι}
    {γ : I → M.carrier} (hγ : ∀ (t : I) (x : EuclideanHalfSpace 2),
      x.1 = !₂[5 / 4 * Real.sin (π * t), 5 / 4 * Real.cos (π * t)] → γ t = M.cap i x)
    {a b : C} : (∃ u, IsLiftedArc p cusp γ u a b) ↔
      ∃ u, IsLiftedArc p cusp (fun t => M.cap i (edgePoint (1 - 2 * t))) u a b := by
  have h1 : ∀ t, M.cap i (swing 1 t) = γ t := fun t => (hγ t _ (by simp [swing])).symm
  have hH : Continuous fun q : I × I => M.cap i (swing q.1 q.2) :=
    (M.isLocalDiffeomorph_cap i).contMDiff.continuous.comp continuous_swing
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv, hpv, h⟩ := exists_lift_homotopy T (H := fun q => M.cap i (swing (σ q.1) q.2))
      (hH.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      (fun s t => M.swing_notMem_free i _ t) hu.continuous
      (fun t => by rw [hu.proj_eq, ← h1, unitInterval.symm_zero])
    refine ⟨v, hv, fun t => ?_, h.1 a (fun s => (M.swing_mem_free i _).1) hu.tendsto_zero,
      h.2 b (fun s => (M.swing_mem_free i _).2) hu.tendsto_one⟩
    rw [hpv, unitInterval.symm_one, swing_zero]
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv, hpv, h⟩ := exists_lift_homotopy T (H := fun q => M.cap i (swing q.1 q.2)) hH
      (fun s t => M.swing_notMem_free i _ t) hu.continuous
      (fun t => by rw [hu.proj_eq, swing_zero])
    exact ⟨v, hv, fun t => (hpv t).trans (h1 _),
      h.1 a (fun s => (M.swing_mem_free i _).1) hu.tendsto_zero,
      h.2 b (fun s => (M.swing_mem_free i _).2) hu.tendsto_one⟩

/-- A segment that is the first side of a face lifts to a path between the cusps of this side. -/
private theorem exists_isLiftedArc_of_side (T : FareySet.IdealTriangulation G p cusp κ)
    {F E' : Type*} {μ : Surface.IdealTriangulation {x : M.carrier // x ∉ M.free} F E'} {f : F}
    {k : Fin 3} {L : idealTriangle → E} (hL : Continuous L)
    (hpL : ∀ z, p (L z) = μ.faceMap f z) {v x : C} (hvx : v ≠ x)
    (hv : Tendsto L (vertexFilter k) (cusp v)) (hx : Tendsto L (vertexFilter (k + 1)) (cusp x))
    {i : ι} (hi : range (M.segment i) = μ.edgeSet (μ.side f k)) :
    ∃ u a b, IsLiftedArc p cusp (fun t => M.cap i (edgePoint (1 - 2 * t))) u a b ∧
      s(a, b) = s(v, x) := by
  have hs := (isClosedEmbedding_faceMap_onSide μ f k).isEmbedding
  have hg := M.isEmbedding_segment i
  have hr : range (M.segment i) = range (μ.faceMap f ∘ onSide k) := by
    rw [hi, μ.edgeSet_side, range_comp, range_onSide]
  let φ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
    hg.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hs.toHomeomorph.symm)
  have hφ : ∀ t, μ.faceMap f (onSide k (φ t)) = M.segment i t := fun t => congrArg Subtype.val
    (hs.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hr (hg.toHomeomorph t)))
  have hj := (isClosedEmbedding_onSide k).continuous
  have hfree : ∀ u : ℝ, 1 ≤ |u| → M.cap i (edgePoint u) ∈ M.free := fun u hu =>
    M.cap_mem_free.2 ⟨rfl, by simpa [edgePoint_val, norm_smul] using hu⟩
  obtain ⟨a, b, h⟩ := T.exists_isLiftedArc_of_continuous (u := fun t => L (onSide k (φ t)))
    (γ := fun t => M.cap i (edgePoint (1 - 2 * t))) ((M.isLocalDiffeomorph_cap
      i).contMDiff.continuous.comp (continuous_edgePoint.comp (by fun_prop)))
    (hfree _ (by simp)) (hfree _ (by norm_num)) (by fun_prop) fun t => by rw [hpL, hφ]; rfl
  refine ⟨_, a, b, h, ?_⟩
  have := neBot_comap_zero
  have := neBot_comap_one
  have hv' : Tendsto (fun t => L (onSide k t)) (comap Subtype.val (𝓝 0)) (cusp v) := by
    have h : Tendsto (fun t : Ioo (0 : ℝ) 1 => 1 - (t : ℝ)) (comap Subtype.val (𝓝 0)) (𝓝 1) := by
      simpa using (tendsto_comap (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) (x := 𝓝 0)).const_sub 1
    exact hv.comp (tendsto_comap_iff.2 (h.congr fun t => (sideAt_self k t).symm))
  have hx' : Tendsto (fun t => L (onSide k t)) (comap Subtype.val (𝓝 1)) (cusp x) :=
    hx.comp (tendsto_comap_iff.2 (tendsto_comap.congr fun t => (sideAt_add_one k t).symm))
  have h0 : v = a ∨ v = b :=
    T.eq_or_eq_of_tendsto_comp h φ.symm (x := 0) (by simp) (by simpa [comp_def] using hv')
  have h1 : x = a ∨ x = b :=
    T.eq_or_eq_of_tendsto_comp h φ.symm (x := 1) (by simp) (by simpa [comp_def] using hx')
  grind

end CappedSurface

open CappedSurface

/-- **The ends of a capped surface** are the pairs of neighbouring cusps: two cusps are neighbours
exactly when they are the ends of a lift of the half circle around a segment. -/
theorem neighbours_iff_end {ι : Type} [Finite ι] (M : CappedSurface ι) {E G C κ : Type*}
    [TopologicalSpace E] [SimplyConnectedSpace E] [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] {p : E → {x : M.carrier // x ∉ M.free}} {cusp : C → Filter E}
    (T : FareySet.IdealTriangulation G p cusp κ) (a b : C) :
    (a ≠ b ∧ ((∀ z, ¬ sbtw a z b) ∨ ∀ z, ¬ sbtw b z a)) ↔ ∃ i, ∃ γ : I → M.carrier,
      (∀ (t : I) (x : EuclideanHalfSpace 2), x.1 = !₂[5 / 4 * Real.sin (π * t),
        5 / 4 * Real.cos (π * t)] → γ t = M.cap i x) ∧
      ∃ u, IsLiftedArc p cusp γ u a b ∨ IsLiftedArc p cusp γ u b a := by
  have := T.isFareyAction
  obtain ⟨n, μ, f, h1, h2, h3, h4, h5⟩ := T.exists_surface
  have hf : IsCornerMap G T.label μ.side f := ⟨h1, h2, h3, h4⟩
  obtain ⟨e, he⟩ := M.exists_equiv_edgeSet μ
  -- the lifts of the first side of a face
  have key : ∀ {v x y : C}, IsCorner T.label v x y → ∀ i,
      μ.side (f (v, x, y)).1 (f (v, x, y)).2 = e i → ∃ u a b,
        IsLiftedArc p cusp (fun t => M.cap i (edgePoint (1 - 2 * t))) u a b ∧
          s(a, b) = s(v, x) := by
    intro v x y h i hi
    obtain ⟨L, hL, hpL, hv, hx, -⟩ := h5 v x y h
    exact exists_isLiftedArc_of_side T hL hpL (fun e => sbtw_irrefl_left (e ▸ h.1)) hv hx
      (by rw [hi, he])
  have hab : (a ≠ b ∧ ((∀ z, ¬ sbtw a z b) ∨ ∀ z, ¬ sbtw b z a)) ↔
      IsFollower a b ∨ IsFollower b a := by
    rw [and_or_left, IsFollower, IsFollower, ne_comm (a := b)]
  rw [hab]
  constructor
  · have h : ∀ {c d : C}, IsFollower c d → ∃ i u,
        IsLiftedArc p cusp (fun t => M.cap i (edgePoint (1 - 2 * t))) u c d ∨
          IsLiftedArc p cusp (fun t => M.cap i (edgePoint (1 - 2 * t))) u d c := by
      intro c d h
      obtain ⟨z, hzc, hzd⟩ : ∃ z, c ≠ z ∧ d ≠ z := by
        obtain ⟨x, y, z, hxy, hyz, hxz⟩ := T.exists_three
        by_contra hno
        push Not at hno
        rcases eq_or_ne c x with rfl | hx
        · exact hyz ((hno y hxy).symm.trans (hno z hxz))
        rcases eq_or_ne c y with rfl | hy
        exacts [hxz ((hno x hx).symm.trans (hno z hyz)), hxy ((hno x hx).symm.trans (hno y hy))]
      obtain ⟨y, hy, h₁, h₂⟩ := T.exists_face (Sym2.eq_swap ▸ h.isEdge T)
        ((sbtw_or_sbtw h.1 hzc hzd).resolve_right (h.2 z)).cyclic_left
      have hc : IsCorner T.label c d y := ⟨hy.cyclic_right, h.isEdge T, h₁, h₂⟩
      obtain ⟨u, a', b', hu, hs⟩ := key hc
        (e.symm ⟨_, (isFollower_iff_isBoundaryEdge T hf hc).1 h⟩) (by simp)
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨_, u, .inl hu⟩, ⟨_, u, .inr hu⟩]
    have h' : ∀ {c d : C}, IsFollower c d → ∃ i, ∃ γ : I → M.carrier,
        (∀ (t : I) (x : EuclideanHalfSpace 2), x.1 = !₂[5 / 4 * Real.sin (π * t),
          5 / 4 * Real.cos (π * t)] → γ t = M.cap i x) ∧
        ∃ u, IsLiftedArc p cusp γ u c d ∨ IsLiftedArc p cusp γ u d c := by
      intro c d hcd
      obtain ⟨i, u, hu⟩ := h hcd
      obtain ⟨γ, hγ⟩ := exists_halfCircle M i
      refine ⟨i, γ, hγ, ?_⟩
      rcases hu with hu | hu
      · exact ((exists_isLiftedArc_iff T hγ).2 ⟨u, hu⟩).imp fun _ => .inl
      · exact ((exists_isLiftedArc_iff T hγ).2 ⟨u, hu⟩).imp fun _ => .inr
    rintro (hab | hab)
    · exact h' hab
    · simpa only [or_comm] using h' hab
  · rintro ⟨i, γ, hγ, u, hu⟩
    have h : ∀ {c d : C}, IsLiftedArc p cusp γ u c d → IsFollower c d ∨ IsFollower d c := by
      intro c d hu
      obtain ⟨u', hu'⟩ := (exists_isLiftedArc_iff T hγ).1 ⟨u, hu⟩
      obtain ⟨q, hq, -⟩ := (e i).2
      obtain ⟨v, x, y, hc, rfl⟩ := hf.surj q
      obtain ⟨w, c', d', hw, hs⟩ := key hc i hq
      obtain ⟨g, -, rfl, rfl⟩ := T.exists_smul_eq_of_isLiftedArc hw hu'
      have hvx := (isFollower_iff_isBoundaryEdge T hf hc).2 (hq ▸ (e i).2)
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl (hvx.smul g), .inr (hvx.smul g)]
    rcases hu with hu | hu
    exacts [h hu, (h hu).symm]

end StatementNotions.OpenModuli
