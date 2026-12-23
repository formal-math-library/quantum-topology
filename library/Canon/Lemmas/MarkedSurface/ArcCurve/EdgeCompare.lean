/-
Lifts of the faces and sides of any triangulation of a surface without its marked points.
-/
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulationEnds

/-!
# Faces and sides of a second triangulation in the universal cover

Let the complement of a finite set `P` of points of a compact surface have a Farey set with its
universal cover. Every face of any triangulation of the complement lifts to a triangle with a
cusp at each vertex, sides with one image have translated pairs of cusps, glued sides have
reversed ones, and two triangulations have the same boundary edges.

## Main results

* `FareySet.IdealTriangulation.exists_lift_faceMap`, `exists_smul_eq_of_range_edgeArc_eq`,
  `exists_smul_eq_of_side_eq`.
* `Surface.IdealTriangulation.exists_edgeSet_eq_of_isBoundaryEdge`.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace Surface.IdealTriangulation

variable {X : Type*} [TopologicalSpace X] {F ι : Type*}

/-- A side and a side glued to it run through their edge in opposite directions. -/
theorem edgeArc_eq_edgeArc_of_side_eq (T : IdealTriangulation X F ι) {f g : F} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (he : T.side f k = T.side g l) (t : Ioo (0 : ℝ) 1) :
    FareySet.edgeArc T f k t = FareySet.edgeArc T g l
      ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩ :=
  ((T.isSidePoint_faceMap_sideAt f k t.2.1 t.2.2).opposite hne he).eq
    (T.isSidePoint_faceMap_sideAt g l (by linarith [t.2.2]) (by linarith [t.2.1]))

variable {K : Type*} [TopologicalSpace K] [T1Space K] [ChartedSpace (EuclideanHalfSpace 2) K]
  {P : Set K} {F' ι' : Type*}

/-- A boundary edge of one triangulation lies in a boundary edge of any other. -/
theorem exists_edgeSet_subset_of_isBoundaryEdge (hP : P.Finite) [Finite ι']
    (T : IdealTriangulation {x : K // x ∉ P} F ι) (T' : IdealTriangulation {x : K // x ∉ P} F' ι')
    {e : ι} (he : T.IsBoundaryEdge e) :
    ∃ e', T'.IsBoundaryEdge e' ∧ T.edgeSet e ⊆ T'.edgeSet e' := by
  let U : TopologicalSpace.Opens K := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  have hcover : ∀ x ∈ T.edgeSet e, ∃ e', T'.IsBoundaryEdge e' ∧ x ∈ T'.edgeSet e' := fun x hx =>
    (coe_mem_boundary_iff (U := U) T' x).1 ((coe_mem_boundary_iff (U := U) T x).2 ⟨e, he, hx⟩)
  obtain ⟨x, hx⟩ := T.edgeSet_nonempty e
  obtain ⟨e', he', hx'⟩ := hcover x hx
  refine ⟨e', he', ?_⟩
  intro y hy
  by_contra hyn
  have hsplit : ∀ z ∈ T.edgeSet e,
      z ∈ T'.edgeSet e' ∨ z ∈ ⋃ d ∈ {d | d ≠ e'}, T'.edgeSet d := by
    intro z hz
    obtain ⟨d, -, hzd⟩ := hcover z hz
    by_cases hd : d = e'
    · exact Or.inl (hd ▸ hzd)
    · exact Or.inr (mem_biUnion (s := {d | d ≠ e'}) hd hzd)
  obtain ⟨z, -, hz, hz'⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_edgeSet_of_isBoundaryEdge he) _ _
      (T'.isClosed_edgeSet e')
      ((Set.toFinite _).isClosed_biUnion fun d _ => T'.isClosed_edgeSet d) hsplit ⟨x, hx, hx'⟩
      ⟨y, hy, (hsplit y hy).resolve_left hyn⟩
  obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp hz'
  exact Set.disjoint_left.1 (T'.edgeSet_disjoint hd) hzd hz

/-- **Two triangulations have the same boundary edges.** -/
theorem exists_edgeSet_eq_of_isBoundaryEdge (hP : P.Finite) [Finite ι] [Finite ι']
    (T : IdealTriangulation {x : K // x ∉ P} F ι) (T' : IdealTriangulation {x : K // x ∉ P} F' ι')
    {e : ι} (he : T.IsBoundaryEdge e) :
    ∃ e', T'.IsBoundaryEdge e' ∧ T.edgeSet e = T'.edgeSet e' := by
  obtain ⟨e', he', h⟩ := exists_edgeSet_subset_of_isBoundaryEdge hP T T' he
  obtain ⟨e'', -, h'⟩ := exists_edgeSet_subset_of_isBoundaryEdge hP T' T he'
  obtain ⟨x, hx⟩ := T.edgeSet_nonempty e
  have hee : e'' = e := by
    by_contra hne
    exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) (h' (h hx)) hx
  exact ⟨e', he', h.antisymm (hee ▸ h')⟩

end Surface.IdealTriangulation

namespace FareySet.IdealTriangulation

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] {P : Set K}
  {G C E ι F ι' F'' ι'' : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}

omit [T2Space K] [CompactSpace K] in
/-- **Every face lifts to a triangle with cusps at its vertices.** -/
theorem exists_lift_faceMap (T : IdealTriangulation G p cusp ι)
    (T₁ : Surface.IdealTriangulation {x : K // x ∉ P} F ι') (f : F) :
    ∃ (L : Surface.idealTriangle → E) (v : Fin 3 → C), Continuous L ∧
      (∀ z, p (L z) = T₁.faceMap f z) ∧ ∀ k, Tendsto L (vertexFilter k) (cusp (v k)) := by
  have hne : Surface.idealTriangle.Nonempty :=
    ⟨_, Surface.sideAt_mem 0 (t := 1 / 2) (by norm_num) (by norm_num)⟩
  have : ContractibleSpace Surface.idealTriangle :=
    Surface.convex_idealTriangle.contractibleSpace hne
  have : LocallyPathConnectedSpace Surface.idealTriangle :=
    Surface.convex_idealTriangle.locallyPathConnectedSpace
  obtain ⟨L, hL, hLp⟩ := T.exists_lift (T₁.continuous_faceMap f)
  have hcusp : ∀ k, ∃ c, Tendsto L (vertexFilter k) (cusp c) := fun k => by
    have : (vertexFilter k).NeBot := Surface.neBot_comap_apply_idealTriangle k
    have hb := Surface.hasBasis_comap_apply_idealTriangle k
    refine (T.existsUnique_tendsto_cusp (l := vertexFilter k) (fun s hs => ?_) hL ?_).exists
    · obtain ⟨ε, hε, hsub⟩ := hb.mem_iff.mp hs
      refine ⟨_, hb.mem_of_mem hε, hsub, ?_⟩
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (Surface.convex_idealTriangle.inter
        (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).isLinear
          (1 - ε))).isPreconnected using 1
      ext x
      simp [and_comm]
    · simp only [hLp]
      exact (T₁.toHomeomorph.map_cocompact.le.trans' (map_mono
        (Surface.IdealRealization.tendsto_mk_comap_apply f k)) :)
  choose v hv using hcusp
  exact ⟨L, v, hL, hLp, hv⟩

omit [T2Space K] [CompactSpace K] [CircularOrder C] [TopologicalSpace E]
  [SimplyConnectedSpace E] in
/-- The pair of cusps of a lifted side, from a lifted face. -/
theorem tendsto_comp_sideArc {L : Surface.idealTriangle → E} {v : Fin 3 → C}
    (hv : ∀ k, Tendsto L (vertexFilter k) (cusp (v k))) (k : Fin 3) :
    Tendsto (fun t => L (sideArc k t)) (comap Subtype.val (𝓝 0)) (cusp (v k)) ∧
      Tendsto (fun t => L (sideArc k t)) (comap Subtype.val (𝓝 1)) (cusp (v (k + 1))) :=
  ⟨(hv k).comp (tendsto_sideArc_zero k), (hv (k + 1)).comp (tendsto_sideArc_one k)⟩

/-- Lifts of sides with one image, in two triangulations, have translated pairs of cusps. -/
theorem exists_smul_eq_of_range_edgeArc_eq (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    {T₁ : Surface.IdealTriangulation {x : K // x ∉ P} F ι'}
    {T₂ : Surface.IdealTriangulation {x : K // x ∉ P} F'' ι''} {f : F} {k : Fin 3} {f' : F''}
    {k' : Fin 3} (he : range (edgeArc T₁ f k) = range (edgeArc T₂ f' k'))
    {u u' : Ioo (0 : ℝ) 1 → E} {a b a' b' : C} (hu : Continuous u) (hu' : Continuous u')
    (hup : ∀ t, p (u t) = edgeArc T₁ f k t) (hup' : ∀ t, p (u' t) = edgeArc T₂ f' k' t)
    (ha : Tendsto u (comap Subtype.val (𝓝 0)) (cusp a))
    (hb : Tendsto u (comap Subtype.val (𝓝 1)) (cusp b))
    (ha' : Tendsto u' (comap Subtype.val (𝓝 0)) (cusp a'))
    (hb' : Tendsto u' (comap Subtype.val (𝓝 1)) (cusp b')) :
    ∃ g : G, s(g • a, g • b) = s(a', b') := by
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hγu⟩ := T₁.exists_path_closure_edgeArc hP f k
  obtain ⟨γ', hγ', hr', h0', h1', hinj', hγu'⟩ := T₂.exists_path_closure_edgeArc hP f' k'
  have inj : ∀ {δ : I → K}, (∀ x y, δ x = δ y → x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) →
      ∀ s t, δ (toUnitInterval s) = δ (toUnitInterval t) → s = t := by
    intro δ hδ s t e
    rcases hδ _ _ e with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact Subtype.ext (congrArg Subtype.val h :)
    · exact absurd h (toUnitInterval_ne_zero s)
    · exact absurd h (toUnitInterval_ne_one s)
  refine T.exists_smul_eq_of_range_eq hP hγ hγ' h0 h1 h0' h1' (inj hinj) (inj hinj') ?_
    ⟨hu, fun t => ?_, ha, hb⟩ ⟨hu', fun t => ?_, ha', hb'⟩
  · rw [hr, hr', ← range_edgeArc, ← range_edgeArc, he]
  · rw [hup, hγu _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)]
    rfl
  · rw [hup', hγu' _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)]
    rfl

omit [T2Space K] [CompactSpace K] in
/-- Glued sides have lifts with reversed cusps. -/
theorem exists_smul_eq_of_side_eq (T : IdealTriangulation G p cusp ι)
    (T₁ : Surface.IdealTriangulation {x : K // x ∉ P} F ι') {f g : F} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (he : T₁.side f k = T₁.side g l)
    {u u' : Ioo (0 : ℝ) 1 → E} {a b a' b' : C} (hu : Continuous u) (hu' : Continuous u')
    (hup : ∀ t, p (u t) = edgeArc T₁ f k t) (hup' : ∀ t, p (u' t) = edgeArc T₁ g l t)
    (ha : Tendsto u (comap Subtype.val (𝓝 0)) (cusp a))
    (hb : Tendsto u (comap Subtype.val (𝓝 1)) (cusp b))
    (ha' : Tendsto u' (comap Subtype.val (𝓝 0)) (cusp a'))
    (hb' : Tendsto u' (comap Subtype.val (𝓝 1)) (cusp b')) :
    ∃ h : G, h • a = b' ∧ h • b = a' := by
  let rev : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun t =>
    ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩
  have hrev : Continuous rev := by fun_prop
  have hrev0 : Tendsto rev (comap Subtype.val (𝓝 0)) (comap Subtype.val (𝓝 1)) := by
    rw [tendsto_comap_iff]
    exact ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) 1 (by simp)).comp tendsto_comap
  have hrev1 : Tendsto rev (comap Subtype.val (𝓝 1)) (comap Subtype.val (𝓝 0)) := by
    rw [tendsto_comap_iff]
    exact ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (by simp)).comp tendsto_comap
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
  obtain ⟨h, hh⟩ := T.exists_smul_eq_lift hu (hu'.comp hrev) fun t => by
    rw [hup, Function.comp_apply, hup', T₁.edgeArc_eq_edgeArc_of_side_eq hne he]
  have := neBot_comap_zero
  have := neBot_comap_one
  exact ⟨h, T.eq_of_tendsto_cusp ((T.tendsto_smul_cusp h ha).congr hh) (hb'.comp hrev0),
    T.eq_of_tendsto_cusp ((T.tendsto_smul_cusp h hb).congr hh) (ha'.comp hrev1)⟩

end FareySet.IdealTriangulation
