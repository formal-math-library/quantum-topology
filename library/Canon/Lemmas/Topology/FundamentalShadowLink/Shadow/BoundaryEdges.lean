/-
The ends of triple lines are points of no other kind.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Exclusion

/-!
# Ends of triple lines

Near the end of a triple line there are points of the line and boundary points of the three wings.
No point of another kind has both in every neighbourhood.

## Main results

* `SimplePolyhedron.frequently_of_mem_boundaryEdge`: the points near an end of a triple line.
* `SimplePolyhedron.notMem_of_mem_boundaryEdge`: exclusion.
-/

noncomputable section

open Set Topology Filter

namespace SimplePolyhedron

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The line in the model of its end consists of points of a triple line. -/
theorem mem_edge_of_boundaryEdge {y : LocalModel.boundaryEdge.carrier} (hy : edgeCoord y = 0)
    (h0 : 0 < (y : Fin 3 → ℝ) 0) : y ∈ pointsOf LocalModel.boundaryEdge.carrier .edge := by
  have hw : ∀ z : LocalModel.boundaryEdge.carrier, IsWingVector (edgeCoord z) := fun z =>
    mem_edge_iff.1 (mem_boundaryEdge_carrier_iff.1 z.2).1
  let f : LocalModel.edge.carrier → LocalModel.boundaryEdge.carrier := fun z =>
    ⟨edgePoint (max ((y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0) 0) (edgeCoord z),
      mem_boundaryEdge_carrier_iff.2 ⟨edgePoint_mem (mem_edge_iff.1 z.2) _, le_max_right _ _⟩⟩
  let g : LocalModel.boundaryEdge.carrier → Fin 3 → ℝ := fun z =>
    edgePoint ((z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0) (edgeCoord z)
  refine mem_pointsOf_of_inverse (f := f) (g := g) h0
    ((continuous_edgePoint.comp (((continuous_const.add (continuous_coord_carrier _ 0)).max
      continuous_const).prodMk (continuous_edgeCoord_carrier _))).subtype_mk _)
    (continuous_edgePoint.comp (((continuous_coord_carrier _ 0).sub continuous_const).prodMk
      (continuous_edgeCoord_carrier _))) ?_ (fun z hz => ?_) (Eventually.of_forall fun z =>
        ⟨edgePoint_mem (hw z) _, Subtype.ext ?_⟩)
  · simp only [g, sub_self, hy, edgePoint_zero]
  · have h : (f z : Fin 3 → ℝ) 0 = (y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0 :=
      max_eq_left (by linarith [(abs_le.1 (abs_coord_le hz 0)).1])
    have h' : edgeCoord (f z) = edgeCoord z := edgeCoord_edgePoint (mem_edge_iff.1 z.2) _
    simp only [g, h, h', add_sub_cancel_left, edgePoint_edgeCoord]
  · have h : (g z) 0 = (z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0 := rfl
    have h' : edgeCoord (g z) = edgeCoord z := edgeCoord_edgePoint (hw z) _
    simp only [f, h, h', add_sub_cancel, max_eq_left (mem_boundaryEdge_carrier_iff.1 z.2).2,
      edgePoint_edgeCoord]

/-- The other points over the end of the line in its model are boundary points of a surface. -/
theorem mem_boundaryPlane_of_boundaryEdge {y : LocalModel.boundaryEdge.carrier} {k : Fin 3}
    (hk : 0 < edgeCoord y k) (h0 : (y : Fin 3 → ℝ) 0 = 0) :
    y ∈ pointsOf LocalModel.boundaryEdge.carrier .boundaryPlane := by
  let f : LocalModel.boundaryPlane.carrier → LocalModel.boundaryEdge.carrier := fun z =>
    ⟨edgePoint ((z : Fin 3 → ℝ) 1) (Pi.single k (max (edgeCoord y k + (z : Fin 3 → ℝ) 0) 0)),
      mem_boundaryEdge_carrier_iff.2 ⟨edgePoint_mem (isWingVector_single k (le_max_right _ _)) _,
        (mem_boundaryPlane_carrier_iff.1 z.2).2⟩⟩
  let g : LocalModel.boundaryEdge.carrier → Fin 3 → ℝ := fun z =>
    ![edgeCoord z k - edgeCoord y k, (z : Fin 3 → ℝ) 0, 0]
  have hcf : Continuous f := (continuous_edgePoint.comp ((continuous_coord_carrier _ 1).prodMk
    ((continuous_single (A := fun _ : Fin 3 => ℝ) k).comp
      ((continuous_const.add (continuous_coord_carrier _ 0)).max continuous_const)))).subtype_mk _
  have hck : Continuous fun z : LocalModel.boundaryEdge.carrier => edgeCoord z k :=
    (continuous_edgeCoord k).comp continuous_subtype_val
  have hcg : Continuous g := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [hck.sub continuous_const, continuous_coord_carrier _ 0, continuous_const]
  refine mem_pointsOf_of_inverse hk hcf hcg ?_ (fun z hz => ?_) ?_
  · funext i
    fin_cases i <;> simp [g, h0]
  · have h3 : edgeCoord (f z) = Pi.single k (max (edgeCoord y k + (z : Fin 3 → ℝ) 0) 0) :=
      edgeCoord_edgePoint (isWingVector_single k (le_max_right _ _)) _
    have h4 : (f z : Fin 3 → ℝ) 0 = (z : Fin 3 → ℝ) 1 := rfl
    have h5 : max (edgeCoord y k + (z : Fin 3 → ℝ) 0) 0 = edgeCoord y k + (z : Fin 3 → ℝ) 0 :=
      max_eq_left (by linarith [(abs_le.1 (abs_coord_le hz 0)).1])
    have h2 := (mem_boundaryPlane_carrier_iff.1 z.2).1
    funext i
    fin_cases i
    · simp [g, h3, h5]
    · simp [g, h4]
    · simp [g, h2]
  · filter_upwards [(isOpen_lt continuous_const hck).mem_nhds hk] with z hz
    obtain ⟨h1, h2⟩ := mem_boundaryEdge_carrier_iff.1 z.2
    refine ⟨mem_boundaryPlane_carrier_iff.2 ⟨rfl, h2⟩, Subtype.ext ?_⟩
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel,
      max_eq_left (le_of_lt hz)]
    rw [← edgeCoord_eq_single h1 hz, edgePoint_edgeCoord]

/-- **Near the end of a triple line** there are points of the line and boundary points. -/
theorem frequently_of_mem_boundaryEdge (hx : x ∈ pointsOf X .boundaryEdge) :
    (∃ᶠ y in 𝓝 x, y ∈ pointsOf X .edge) ∧ ∃ᶠ y in 𝓝 x, y ∈ pointsOf X .boundaryPlane := by
  obtain ⟨e, he, h0⟩ := hx
  have key : ∀ {m : LocalModel} (c : ℝ → LocalModel.boundaryEdge.carrier), Continuous c →
      (c 0 : Fin 3 → ℝ) = 0 → (∀ s, 0 < s → c s ∈ pointsOf LocalModel.boundaryEdge.carrier m) →
        ∃ᶠ y in 𝓝 x, y ∈ pointsOf X m := by
    intro m c hc hc0 h
    have h1 : Tendsto c (𝓝[>] 0) (𝓝 (e x)) :=
      (hc.tendsto' 0 _ (Subtype.ext (hc0.trans h0.symm))).mono_left inf_le_left
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ pointsOf LocalModel.boundaryEdge.carrier m :=
      eventually_mem_nhdsWithin.mono h
    have h3 : ∃ᶠ z in 𝓝 (e x), e.symm z ∈ pointsOf X m := by
      refine ((h1.frequently h2.frequently).and_eventually
        (e.open_target.mem_nhds (e.map_source he))).mono fun z hz =>
          mem_pointsOf_of_mem_source e (e.map_target hz.2) ?_
      rw [e.right_inv hz.2]
      exact hz.1
    exact (e.tendsto_symm he).frequently h3
  have hw : IsWingVector 0 := ⟨fun _ => le_rfl, fun _ _ _ => .inl rfl⟩
  constructor
  · refine key (fun s => ⟨edgePoint (max s 0) 0, mem_boundaryEdge_carrier_iff.2
      ⟨edgePoint_mem hw _, le_max_right _ _⟩⟩) ((continuous_edgePoint.comp
        ((continuous_id.max continuous_const).prodMk continuous_const)).subtype_mk _) ?_
      fun s hs => mem_edge_of_boundaryEdge (edgeCoord_edgePoint hw _)
        (hs.trans_le (le_max_left _ _))
    simp [edgePoint_zero]
  · refine key (fun s => ⟨edgePoint 0 (Pi.single 0 (max s 0)), mem_boundaryEdge_carrier_iff.2
      ⟨edgePoint_mem (isWingVector_single 0 (le_max_right _ _)) _, le_rfl⟩⟩)
        ((continuous_edgePoint.comp (continuous_const.prodMk ((continuous_single
          (A := fun _ : Fin 3 => ℝ) 0).comp (continuous_id.max continuous_const)))).subtype_mk _) ?_
      fun s hs => mem_boundaryPlane_of_boundaryEdge (k := 0) ?_ rfl
    · simp [edgePoint_zero]
    · have h : edgeCoord (edgePoint 0 (Pi.single 0 (max s 0))) = Pi.single 0 (max s 0) :=
        edgeCoord_edgePoint (isWingVector_single 0 (le_max_right _ _)) _
      simp only [h, Pi.single_eq_same]
      exact hs.trans_le (le_max_left _ _)

/-- Near a point of a triple line there are no boundary points. -/
theorem eventually_notMem_of_mem_edge (hx : x ∈ pointsOf X .edge) :
    ∀ᶠ y in 𝓝 x, y ∉ pointsOf X .boundaryPlane := by
  obtain ⟨e, he, -⟩ := hx
  filter_upwards [e.open_source.mem_nhds he] with y hy
  rw [← mem_pointsOf_iff_of_mem_source e hy]
  by_cases h : edgeCoord (e y) = 0
  · exact (notMem_of_edgeCoord_eq_zero h).2
  · refine notMem_of_mem_plane ((mem_plane_iff_edge _).2 ?_)
    by_contra hn
    push Not at hn
    exact h (funext fun k => le_antisymm (not_lt.1 (hn k)) (edgeCoord_nonneg _ _))

/-- Near a vertex there are no boundary points. -/
theorem eventually_notMem_of_mem_vertex (hx : x ∈ pointsOf X .vertex) :
    ∀ᶠ y in 𝓝 x, y ∉ pointsOf X .boundaryPlane := by
  obtain ⟨e, he, -⟩ := hx
  filter_upwards [e.open_source.mem_nhds he] with y hy
  rw [← mem_pointsOf_iff_of_mem_source e hy]
  obtain ⟨s, hs, hy⟩ := exists_mem_vertexSheet (e y)
  interval_cases hc : s.card
  · obtain rfl := Finset.card_eq_zero.1 hc
    have h0 : vertexCoord (e y) = 0 := funext fun i =>
      le_antisymm (not_lt.1 fun h => by simpa using (hy i).1 h) (vertexCoord_nonneg _ _)
    refine (notMem_of_mem_vertex ⟨.refl _, mem_univ _, ?_⟩).2.1
    show (e y : Fin 3 → ℝ) = 0
    rw [← vertexPoint_vertexCoord (e y), h0, vertexPoint_zero]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
    exact (notMem_of_mem_edge (mem_edge_of_mem_vertexSheet hy)).2
  · exact notMem_of_mem_plane ((mem_plane_iff_vertex _).2 ⟨⟨s, hc⟩, hy⟩)

/-- **The end of a triple line is a point of no other kind.** -/
theorem notMem_of_mem_boundaryEdge (hx : x ∈ pointsOf X .boundaryEdge) :
    x ∉ pointsOf X .plane ∧ x ∉ pointsOf X .boundaryPlane ∧ x ∉ pointsOf X .edge ∧
      x ∉ pointsOf X .vertex := by
  obtain ⟨h₁, h₂⟩ := frequently_of_mem_boundaryEdge hx
  refine ⟨fun h => ?_, fun h => ?_, fun h => h₂ (eventually_notMem_of_mem_edge h),
    fun h => h₂ (eventually_notMem_of_mem_vertex h)⟩
  · obtain ⟨y, hy, hy'⟩ := (h₁.and_eventually (eventually_mem_plane h)).exists
    exact (notMem_of_mem_edge hy).1 hy'
  · obtain ⟨y, hy, hy'⟩ := (h₁.and_eventually (eventually_mem_or_mem h)).exists
    exact hy'.elim (notMem_of_mem_edge hy).1 (notMem_of_mem_edge hy).2

end SimplePolyhedron
