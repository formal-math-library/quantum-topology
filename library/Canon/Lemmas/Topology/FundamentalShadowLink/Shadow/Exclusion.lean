/-
The kinds of points of a simple polyhedron exclude each other.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Kinds

/-!
# The kinds of points exclude each other

Near a surface point there are only surface points, and near a boundary point of a surface only
surface points and boundary points.  No surface point and no boundary point lies on a triple line,
by invariance of domain.  A vertex lies on no triple line, as six sectors meet there and three wings
along the line.

## Main results

* `SimplePolyhedron.notMem_of_mem_edge`, `notMem_of_mem_vertex`, `notMem_of_mem_plane`: exclusion.
* `SimplePolyhedron.mem_plane_iff_edge`, `mem_plane_iff_vertex`: the surface points of the models.
-/

noncomputable section

open Set Topology Filter

namespace SimplePolyhedron

variable {X : Type} [TopologicalSpace X] {x : X}

/-- All points of the plane are surface points. -/
theorem mem_plane_of_plane (y : LocalModel.plane.carrier) :
    y ∈ pointsOf LocalModel.plane.carrier .plane := by
  let f : LocalModel.plane.carrier → LocalModel.plane.carrier := fun z =>
    ⟨y + z, mem_plane_carrier_iff.2 (by
      simp [mem_plane_carrier_iff.1 y.2, mem_plane_carrier_iff.1 z.2])⟩
  refine mem_pointsOf_of_inverse (f := f) (g := fun z => (z : Fin 3 → ℝ) - y) one_pos
    ((continuous_const.add continuous_subtype_val).subtype_mk _)
    (continuous_subtype_val.sub continuous_const) (sub_self _) (fun z _ => add_sub_cancel_left _ _)
    (Eventually.of_forall fun z => ⟨mem_plane_carrier_iff.2 ?_, Subtype.ext (add_sub_cancel _ _)⟩)
  simp [mem_plane_carrier_iff.1 y.2, mem_plane_carrier_iff.1 z.2]

/-- The points of the half-plane off its boundary are surface points. -/
theorem mem_plane_of_boundaryPlane {y : LocalModel.boundaryPlane.carrier}
    (h1 : 0 < (y : Fin 3 → ℝ) 1) : y ∈ pointsOf LocalModel.boundaryPlane.carrier .plane := by
  have hc := continuous_coord_carrier .boundaryPlane
  let f : LocalModel.plane.carrier → LocalModel.boundaryPlane.carrier := fun z =>
    ⟨![(y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0, max ((y : Fin 3 → ℝ) 1 + (z : Fin 3 → ℝ) 1) 0, 0],
      mem_boundaryPlane_carrier_iff.2 ⟨rfl, le_max_right _ _⟩⟩
  let g : LocalModel.boundaryPlane.carrier → Fin 3 → ℝ := fun z =>
    ![(z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0, (z : Fin 3 → ℝ) 1 - (y : Fin 3 → ℝ) 1, 0]
  have hcf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    exacts [continuous_const.add (continuous_coord_carrier _ 0),
      (continuous_const.add (continuous_coord_carrier _ 1)).max continuous_const,
      continuous_const]
  have hcg : Continuous g := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [(hc 0).sub continuous_const, (hc 1).sub continuous_const, continuous_const]
  refine mem_pointsOf_of_inverse (half_pos h1) hcf hcg ?_ (fun z hz => ?_) ?_
  · funext i
    fin_cases i <;> simp [g]
  · have h3 := abs_le.1 (abs_coord_le hz 1)
    have h4 := mem_plane_carrier_iff.1 z.2
    have h5 : max ((y : Fin 3 → ℝ) 1 + (z : Fin 3 → ℝ) 1) 0 =
        (y : Fin 3 → ℝ) 1 + (z : Fin 3 → ℝ) 1 := max_eq_left (by linarith)
    funext i
    fin_cases i <;> simp [g, f, h4, h5]
  · refine Eventually.of_forall fun z => ⟨mem_plane_carrier_iff.2 rfl, Subtype.ext ?_⟩
    obtain ⟨h3, h4⟩ := mem_boundaryPlane_carrier_iff.1 z.2
    funext i
    fin_cases i <;> simp [g, f, h3, h4]

/-- The points of the half-plane are surface points and boundary points. -/
theorem mem_or_mem_of_boundaryPlane (y : LocalModel.boundaryPlane.carrier) :
    y ∈ pointsOf LocalModel.boundaryPlane.carrier .plane ∨
      y ∈ pointsOf LocalModel.boundaryPlane.carrier .boundaryPlane := by
  obtain ⟨h2, h1⟩ := mem_boundaryPlane_carrier_iff.1 y.2
  rcases h1.eq_or_lt with h1 | h1
  · right
    let f : LocalModel.boundaryPlane.carrier → LocalModel.boundaryPlane.carrier := fun z =>
      ⟨y + z, mem_boundaryPlane_carrier_iff.2 (by
        have := mem_boundaryPlane_carrier_iff.1 z.2
        simp [h2, ← h1, this])⟩
    refine mem_pointsOf_of_inverse (f := f) (g := fun z => (z : Fin 3 → ℝ) - y) one_pos
      ((continuous_const.add continuous_subtype_val).subtype_mk _)
      (continuous_subtype_val.sub continuous_const) (sub_self _)
      (fun z _ => add_sub_cancel_left _ _) (Eventually.of_forall fun z =>
        ⟨mem_boundaryPlane_carrier_iff.2 ?_, Subtype.ext (add_sub_cancel _ _)⟩)
    have := mem_boundaryPlane_carrier_iff.1 z.2
    simp [h2, ← h1, this]
  · exact Or.inl (mem_plane_of_boundaryPlane h1)

/-- The points of the line of the triple line model are points of a triple line. -/
theorem mem_edge_of_edgeCoord_eq_zero {y : LocalModel.edge.carrier} (hy : edgeCoord y = 0) :
    y ∈ pointsOf LocalModel.edge.carrier .edge := by
  let f : LocalModel.edge.carrier → LocalModel.edge.carrier := fun z =>
    ⟨edgePoint ((y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0) (edgeCoord z),
      edgePoint_mem (mem_edge_iff.1 z.2) _⟩
  let g : LocalModel.edge.carrier → Fin 3 → ℝ := fun z =>
    edgePoint ((z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0) (edgeCoord z)
  have hf : ∀ z, edgeCoord (f z) = edgeCoord z := fun z =>
    edgeCoord_edgePoint (mem_edge_iff.1 z.2) _
  refine mem_pointsOf_of_inverse (f := f) (g := g) one_pos
    ((continuous_edgePoint.comp ((continuous_const.add (continuous_coord_carrier _ 0)).prodMk
      (continuous_edgeCoord_carrier _))).subtype_mk _)
    (continuous_edgePoint.comp (((continuous_coord_carrier _ 0).sub continuous_const).prodMk
      (continuous_edgeCoord_carrier _))) ?_ (fun z _ => ?_) (Eventually.of_forall fun z =>
        ⟨edgePoint_mem (mem_edge_iff.1 z.2) _, Subtype.ext ?_⟩)
  · simp only [g, sub_self, hy, edgePoint_zero]
  · have h : (f z : Fin 3 → ℝ) 0 = (y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0 := rfl
    simp only [g, hf, h, add_sub_cancel_left, edgePoint_edgeCoord]
  · have h : (g z) 0 = (z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0 := rfl
    have h' : edgeCoord (g z) = edgeCoord z := edgeCoord_edgePoint (mem_edge_iff.1 z.2) _
    simp only [f, h, h', add_sub_cancel, edgePoint_edgeCoord]

/-- Points of a triple line are no surface points and no boundary points of a surface. -/
theorem notMem_of_edgeCoord_eq_zero {y : LocalModel.edge.carrier} (hy : edgeCoord y = 0) :
    y ∉ pointsOf LocalModel.edge.carrier .plane ∧
      y ∉ pointsOf LocalModel.edge.carrier .boundaryPlane := by
  have hw : ∀ s : ℝ, IsWingVector ![max s 0, max (-s) 0, 0] := fun s => by
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · fin_cases k <;> simp
    · rcases le_total 0 s with h | h <;> fin_cases k <;> fin_cases l <;> simp [h] at hkl ⊢
  let j : ℝ × ℝ → LocalModel.edge.carrier := fun p =>
    ⟨edgePoint ((y : Fin 3 → ℝ) 0 + p.1) ![max p.2 0, max (-p.2) 0, 0], edgePoint_mem (hw _) _⟩
  have hv : Continuous fun p : ℝ × ℝ => (![max p.2 0, max (-p.2) 0, 0] : Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [continuous_snd.max continuous_const, continuous_snd.neg.max continuous_const,
      continuous_const]
  have hj : Continuous j :=
    (continuous_edgePoint.comp ((continuous_const.add continuous_fst).prodMk hv)).subtype_mk _
  have hjc : ∀ p, edgeCoord (j p) = ![max p.2 0, max (-p.2) 0, 0] := fun p =>
    edgeCoord_edgePoint (hw _) _
  have hi : Function.Injective j := by
    intro p q h
    have h0 : (y : Fin 3 → ℝ) 0 + p.1 = (y : Fin 3 → ℝ) 0 + q.1 :=
      congrArg (fun z : LocalModel.edge.carrier => (z : Fin 3 → ℝ) 0) h
    have h1 := congrArg (fun z : LocalModel.edge.carrier => edgeCoord z 0 - edgeCoord z 1) h
    simp only [hjc, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : ∀ s : ℝ, max s 0 - max (-s) 0 = s := fun s => by
      rcases le_total 0 s with h | h <;> simp [h]
    rw [h2, h2] at h1
    exact Prod.ext (by linarith) h1
  have h0 : j 0 = y := by
    refine Subtype.ext ?_
    conv_rhs => rw [← edgePoint_edgeCoord y, hy]
    show edgePoint _ _ = _
    congr 1
    · simp
    · funext i
      fin_cases i <;> simp
  constructor
  · intro h
    have hn := image_mem_nhds_of_mem_plane isOpen_univ hj.continuousOn hi.injOn (mem_univ 0)
      (h0.symm ▸ h)
    let u : ℝ → LocalModel.edge.carrier := fun s =>
      ⟨edgePoint ((y : Fin 3 → ℝ) 0) (Pi.single 2 (max s 0)),
        edgePoint_mem (isWingVector_single 2 (le_max_right _ _)) _⟩
    have hu : Tendsto u (𝓝[>] 0) (𝓝 (j 0)) := by
      have hc : Continuous u := (continuous_edgePoint.comp (continuous_const.prodMk
        ((continuous_single (A := fun _ : Fin 3 => ℝ) 2).comp
          (continuous_id.max continuous_const)))).subtype_mk _
      refine (hc.tendsto' 0 _ ?_).mono_left inf_le_left
      rw [h0]
      refine Subtype.ext ?_
      conv_rhs => rw [← edgePoint_edgeCoord y, hy]
      show edgePoint _ _ = _
      simp
    obtain ⟨s, ⟨p, -, hp⟩, hs⟩ := ((hu.eventually hn).and self_mem_nhdsWithin).exists
    have hs' : (0 : ℝ) < s := hs
    have h2 := congrArg (fun z : LocalModel.edge.carrier => edgeCoord z 2) hp
    simp only [hjc] at h2
    have h3 : edgeCoord (u s) = Pi.single 2 (max s 0) :=
      edgeCoord_edgePoint (isWingVector_single 2 (le_max_right _ _)) _
    rw [h3] at h2
    simp [hs'.le, hs'.ne] at h2
  · intro h
    exact notMem_boundaryPlane isOpen_univ hj.continuousOn hi.injOn (mem_univ 0) (h0.symm ▸ h)

/-- Near a surface point there are only surface points. -/
theorem eventually_mem_plane (hx : x ∈ pointsOf X .plane) :
    ∀ᶠ y in 𝓝 x, y ∈ pointsOf X .plane := by
  obtain ⟨e, he, -⟩ := hx
  filter_upwards [e.open_source.mem_nhds he] with y hy
    using mem_pointsOf_of_mem_source e hy (mem_plane_of_plane _)

/-- Near a boundary point of a surface there are only surface points and boundary points. -/
theorem eventually_mem_or_mem (hx : x ∈ pointsOf X .boundaryPlane) :
    ∀ᶠ y in 𝓝 x, y ∈ pointsOf X .plane ∨ y ∈ pointsOf X .boundaryPlane := by
  obtain ⟨e, he, -⟩ := hx
  filter_upwards [e.open_source.mem_nhds he] with y hy
    using (mem_or_mem_of_boundaryPlane (e y)).imp (mem_pointsOf_of_mem_source e hy)
      (mem_pointsOf_of_mem_source e hy)

/-- **A point of a triple line is no surface point and no boundary point of a surface.** -/
theorem notMem_of_mem_edge (hx : x ∈ pointsOf X .edge) :
    x ∉ pointsOf X .plane ∧ x ∉ pointsOf X .boundaryPlane := by
  obtain ⟨e, he, h0⟩ := hx
  have h : edgeCoord (e x) = 0 := by
    rw [h0]
    funext k
    fin_cases k <;> simp [edgeCoord]
  exact ⟨fun h' => (notMem_of_edgeCoord_eq_zero h).1 ((mem_pointsOf_iff_of_mem_source e he).2 h'),
    fun h' => (notMem_of_edgeCoord_eq_zero h).2 ((mem_pointsOf_iff_of_mem_source e he).2 h')⟩

/-- **A surface point is no boundary point.** -/
theorem notMem_of_mem_plane (hx : x ∈ pointsOf X .plane) : x ∉ pointsOf X .boundaryPlane := by
  obtain ⟨e, he, h0⟩ := hx
  let i : ℝ × ℝ → LocalModel.plane.carrier := fun p => ⟨![p.1, p.2, 0], mem_plane_carrier_iff.2 rfl⟩
  have hi : Continuous i := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    fin_cases k
    exacts [continuous_fst, continuous_snd, continuous_const]
  have hi0 : i 0 = e x := Subtype.ext (by
    rw [h0]
    funext k
    fin_cases k <;> simp [i])
  have hx : e.symm (i 0) = x := by rw [hi0, e.left_inv he]
  rw [← hx]
  refine notMem_boundaryPlane (j := fun p => e.symm (i p)) (e.open_target.preimage hi)
    (e.continuousOn_symm.comp hi.continuousOn fun p hp => hp) (fun p hp q hq h => ?_) ?_
  · have h1 := congrArg Subtype.val (e.symm.injOn hp hq h)
    exact Prod.ext (congrFun h1 0) (congrFun h1 1)
  · rw [mem_preimage, hi0]
    exact e.map_source he

/-- Near a vertex there are points of triple lines. -/
theorem frequently_of_mem_vertex (hx : x ∈ pointsOf X .vertex) :
    ∃ᶠ y in 𝓝 x, y ∈ pointsOf X .edge := by
  obtain ⟨e, he, h0⟩ := hx
  have h0' : e x = vertexZero := Subtype.ext h0
  have h1 : ∃ᶠ z in 𝓝 (e x), z ∈ vertexSheet {0} :=
    h0' ▸ mem_closure_iff_frequently.1 (vertexZero_mem_closure (by simp))
  have h2 : ∃ᶠ z in 𝓝 (e x), e.symm z ∈ pointsOf X .edge :=
    (h1.and_eventually (e.open_target.mem_nhds (e.map_source he))).mono fun z hz =>
      mem_pointsOf_of_mem_source e (e.map_target hz.2) (by
        rw [e.right_inv hz.2]
        exact mem_edge_of_mem_vertexSheet hz.1)
  exact (e.tendsto_symm he).frequently h2

/-- The surface points of the triple line model are those of the wings. -/
theorem mem_plane_iff_edge (y : LocalModel.edge.carrier) :
    y ∈ pointsOf LocalModel.edge.carrier .plane ↔ ∃ k, y ∈ edgeSheet k := by
  refine ⟨fun h => by_contra fun hn => ?_, fun ⟨k, hk⟩ => mem_plane_of_mem_edgeSheet hk⟩
  push Not at hn
  exact (notMem_of_edgeCoord_eq_zero (funext fun k =>
    le_antisymm (not_lt.1 (hn k)) (edgeCoord_nonneg _ _))).1 h

/-- The surface points of the vertex model are those of the sectors. -/
theorem mem_plane_iff_vertex (y : LocalModel.vertex.carrier) :
    y ∈ pointsOf LocalModel.vertex.carrier .plane ↔
      ∃ s : {s : Finset (Fin 4) // s.card = 2}, y ∈ vertexSheet s.1 := by
  constructor
  · intro h
    obtain ⟨s, hs, hy⟩ := exists_mem_vertexSheet y
    interval_cases hc : s.card
    · rw [Finset.card_eq_zero] at hc
      subst hc
      have h0 : vertexCoord y = 0 := funext fun i =>
        le_antisymm (not_lt.1 fun h => by simpa using (hy i).1 h) (vertexCoord_nonneg _ _)
      have hv : y ∈ pointsOf LocalModel.vertex.carrier .vertex := by
        refine ⟨OpenPartialHomeomorph.refl _, mem_univ _, ?_⟩
        show (y : Fin 3 → ℝ) = 0
        rw [← vertexPoint_vertexCoord y, h0, vertexPoint_zero]
      obtain ⟨z, hz, hz'⟩ :=
        ((frequently_of_mem_vertex hv).and_eventually (eventually_mem_plane h)).exists
      exact absurd hz' (notMem_of_mem_edge hz).1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      exact absurd h (notMem_of_mem_edge (mem_edge_of_mem_vertexSheet hy)).1
    · exact ⟨⟨s, hc⟩, hy⟩
  · rintro ⟨⟨s, hs⟩, hy⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
    exact mem_plane_of_mem_vertexSheet hij hy

/-- **A vertex is no point of another kind.** -/
theorem notMem_of_mem_vertex (hx : x ∈ pointsOf X .vertex) :
    x ∉ pointsOf X .plane ∧ x ∉ pointsOf X .boundaryPlane ∧ x ∉ pointsOf X .edge := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hz'⟩ :=
      ((frequently_of_mem_vertex hx).and_eventually (eventually_mem_plane h)).exists
    exact (notMem_of_mem_edge hz).1 hz'
  · obtain ⟨z, hz, hz'⟩ :=
      ((frequently_of_mem_vertex hx).and_eventually (eventually_mem_or_mem h)).exists
    exact hz'.elim (notMem_of_mem_edge hz).1 (notMem_of_mem_edge hz).2
  · obtain ⟨e, he, h0⟩ := hx
    obtain ⟨e', he', h0'⟩ := h
    have h1 : e x = vertexZero := Subtype.ext h0
    have h2 : vertexZero ∈ (e.symm.trans e').source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨h1 ▸ e.map_source he, ?_⟩
      rw [mem_preimage, ← h1, e.left_inv he]
      exact he'
    have h3 : (e.symm.trans e') vertexZero = edgeZero := Subtype.ext (by
      show (e' (e.symm vertexZero) : Fin 3 → ℝ) = 0
      rw [← h1, e.left_inv he, h0'])
    obtain ⟨σ, -⟩ := (isFan_vertex le_rfl).exists_equiv isFan_edge _ h2 h3 <| by
      filter_upwards [(e.symm.trans e').open_source.mem_nhds h2] with y hy
      rw [← mem_plane_iff_vertex, ← mem_plane_iff_edge, mem_pointsOf_iff_of_mem_source _ hy]
    have := Fintype.card_congr σ
    revert this
    decide

end SimplePolyhedron
