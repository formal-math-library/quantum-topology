/-
The kinds of points near the points of the models of simple polyhedra.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.CompactChart
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.EdgeModel
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Planes
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.VertexModel

/-!
# Kinds of points

The wings of the triple line and the sectors of the vertex consist of surface points, the rays of
the vertex of points of triple lines.

## Main results

* `SimplePolyhedron.exists_chart`: charts from injective maps of the models.
* `SimplePolyhedron.mem_plane_of_mem_edgeSheet`, `mem_plane_of_mem_vertexSheet`,
  `mem_edge_of_mem_vertexSheet`: the wings, the sectors and the rays.
-/

noncomputable section

open Set Topology Filter

namespace SimplePolyhedron

variable {X : Type} [TopologicalSpace X]

theorem mem_plane_carrier_iff {y : Fin 3 → ℝ} : y ∈ LocalModel.plane.carrier ↔ y 2 = 0 := by
  constructor
  · rintro (⟨t, -, s, -, rfl⟩ | ⟨t, -, s, -, rfl⟩) <;> simp [wing]
  · intro h
    rcases le_total 0 (y 1) with h1 | h1
    · refine Or.inl ⟨y 0, mem_univ _, y 1, h1, ?_⟩
      funext i
      fin_cases i <;> simp [wing, h]
    · refine Or.inr ⟨y 0, mem_univ _, -y 1, by linarith, ?_⟩
      funext i
      fin_cases i <;> simp [wing, h]

theorem mem_boundaryPlane_carrier_iff {y : Fin 3 → ℝ} :
    y ∈ LocalModel.boundaryPlane.carrier ↔ y 2 = 0 ∧ 0 ≤ y 1 := by
  constructor
  · rintro ⟨t, -, s, hs, rfl⟩
    simp [wing, hs]
  · rintro ⟨h, h1⟩
    refine ⟨y 0, mem_univ _, y 1, h1, ?_⟩
    funext i
    fin_cases i <;> simp [wing, h]

theorem mem_boundaryEdge_carrier_iff {y : Fin 3 → ℝ} :
    y ∈ LocalModel.boundaryEdge.carrier ↔ y ∈ LocalModel.edge.carrier ∧ 0 ≤ y 0 := by
  constructor
  · intro h
    obtain ⟨k, t, ht, s, hs, rfl⟩ := mem_iUnion.1 h
    refine ⟨mem_iUnion.2 ⟨k, t, mem_univ _, s, hs, rfl⟩, ?_⟩
    have : (0 : ℝ) ≤ t := ht
    fin_cases k <;> simpa [wing]
  · rintro ⟨h, h0⟩
    obtain ⟨k, t, -, s, hs, rfl⟩ := mem_iUnion.1 h
    refine mem_iUnion.2 ⟨k, t, ?_, s, hs, rfl⟩
    show (0 : ℝ) ≤ t
    fin_cases k <;> simpa [wing] using h0

/-- The models are closed. -/
theorem isClosed_carrier (m : LocalModel) : IsClosed m.carrier := by
  have hedge : IsClosed LocalModel.edge.carrier := by
    have : LocalModel.edge.carrier =
        ⋂ (k : Fin 3) (l : Fin 3) (_ : k ≠ l),
          {y | edgeCoord y k = 0} ∪ {y | edgeCoord y l = 0} := by
      ext y
      simp only [mem_edge_iff, IsWingVector, edgeCoord_nonneg, implies_true, true_and, mem_iInter,
        mem_union, mem_ofPred_eq]
    rw [this]
    exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun _ =>
      (isClosed_eq (continuous_edgeCoord k) continuous_const).union
        (isClosed_eq (continuous_edgeCoord l) continuous_const)
  cases m with
  | plane =>
    have : LocalModel.plane.carrier = {y | y 2 = 0} := ext fun y => mem_plane_carrier_iff
    exact this ▸ isClosed_eq (continuous_apply 2) continuous_const
  | boundaryPlane =>
    have : LocalModel.boundaryPlane.carrier = {y | y 2 = 0} ∩ {y | 0 ≤ y 1} :=
      ext fun y => mem_boundaryPlane_carrier_iff
    exact this ▸ (isClosed_eq (continuous_apply 2) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 1))
  | edge => exact hedge
  | boundaryEdge =>
    have : LocalModel.boundaryEdge.carrier = LocalModel.edge.carrier ∩ {y | 0 ≤ y 0} :=
      ext fun y => mem_boundaryEdge_carrier_iff
    exact this ▸ hedge.inter (isClosed_le continuous_const (continuous_apply 0))
  | vertex =>
    have : LocalModel.vertex.carrier = ⋃ (k : Fin 4) (l : Fin 4) (_ : k ≠ l),
        {y | vertexCoord y k = 0} ∩ {y | vertexCoord y l = 0} := by
      ext y
      simp only [mem_vertex_iff, IsSectorVector, vertexCoord_nonneg, implies_true, true_and,
        mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    rw [this]
    exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun l =>
      isClosed_iUnion_of_finite fun _ =>
        (isClosed_eq (continuous_vertexCoord k) continuous_const).inter
          (isClosed_eq (continuous_vertexCoord l) continuous_const)

/-- The centre of a model. -/
theorem zero_mem_carrier (m : LocalModel) : (0 : Fin 3 → ℝ) ∈ m.carrier := by
  cases m with
  | plane => exact mem_plane_carrier_iff.2 rfl
  | boundaryPlane => exact mem_boundaryPlane_carrier_iff.2 ⟨rfl, le_rfl⟩
  | edge => exact edgeZero.2
  | boundaryEdge => exact mem_boundaryEdge_carrier_iff.2 ⟨edgeZero.2, le_rfl⟩
  | vertex => exact vertexZero.2

/-- **Charts from injective maps of the models.** -/
theorem exists_chart [T2Space X] {m : LocalModel} {f : m.carrier → X} {ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f {y | ‖(y : Fin 3 → ℝ)‖ ≤ ε}) (hi : InjOn f {y | ‖(y : Fin 3 → ℝ)‖ ≤ ε})
    (hn : f '' {y | ‖(y : Fin 3 → ℝ)‖ ≤ ε} ∈ 𝓝 (f ⟨0, zero_mem_carrier m⟩)) :
    ∃ e : OpenPartialHomeomorph X m.carrier, IsChartAt e (f ⟨0, zero_mem_carrier m⟩) ∧
      ∀ y, e.symm y = f y := by
  have hK : IsCompact {y : m.carrier | ‖(y : Fin 3 → ℝ)‖ ≤ ε} := by
    have h : {y : m.carrier | ‖(y : Fin 3 → ℝ)‖ ≤ ε} =
        Subtype.val ⁻¹' Metric.closedBall (0 : Fin 3 → ℝ) ε := by
      ext y
      simp
    exact h ▸ (isClosed_carrier m).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall _ _)
  have hc : {y : m.carrier | ‖(y : Fin 3 → ℝ)‖ ≤ ε} ∈ 𝓝 (⟨0, zero_mem_carrier m⟩ : m.carrier) := by
    have h : Continuous fun y : m.carrier => ‖(y : Fin 3 → ℝ)‖ := continuous_subtype_val.norm
    exact h.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simpa using hε))
  obtain ⟨φ, h0, -, hφ⟩ := exists_openPartialHomeomorph hK hf hi hc hn
  refine ⟨φ.symm, ⟨?_, ?_⟩, fun y => hφ y⟩
  · rw [← hφ]
    exact φ.map_source h0
  · rw [← hφ, φ.left_inv h0]

/-- **Charts from maps of the models with a left inverse.** -/
theorem exists_chart_of_inverse [T2Space X] {m : LocalModel} {f : m.carrier → X}
    {g : X → Fin 3 → ℝ} {x : X} {ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f {y | ‖(y : Fin 3 → ℝ)‖ ≤ ε})
    (hgf : ∀ y : m.carrier, ‖(y : Fin 3 → ℝ)‖ ≤ ε → g (f y) = y) (hg : ContinuousAt g x)
    (h0 : g x = 0) (hfg : ∀ᶠ x' in 𝓝 x, ∃ h : g x' ∈ m.carrier, f ⟨g x', h⟩ = x') :
    ∃ e : OpenPartialHomeomorph X m.carrier, IsChartAt e x ∧ ∀ y, e.symm y = f y := by
  have hx : f ⟨0, zero_mem_carrier m⟩ = x := by
    obtain ⟨h, hx⟩ := hfg.self_of_nhds
    conv_rhs => rw [← hx]
    congr 1
    exact Subtype.ext h0.symm
  have := exists_chart (f := f) hε hf (fun y hy z hz h => Subtype.ext <| by
    rw [← hgf y hy, ← hgf z hz, h]) ?_
  · rwa [hx] at this
  · rw [hx]
    have hn : ∀ᶠ x' in 𝓝 x, ‖g x'‖ < ε :=
      hg.norm.eventually_lt continuousAt_const (by simpa [h0] using hε)
    filter_upwards [hfg, hn] with x' ⟨h, h'⟩ hx'
    exact ⟨_, hx'.le, h'⟩

/-- A map of a model with a left inverse tells the kind of a point. -/
theorem mem_pointsOf_of_inverse [T2Space X] {m : LocalModel} {f : m.carrier → X}
    {g : X → Fin 3 → ℝ} {x : X} {ε : ℝ} (hε : 0 < ε) (hf : Continuous f)
    (hg : Continuous g) (h0 : g x = 0)
    (hgf : ∀ y : m.carrier, ‖(y : Fin 3 → ℝ)‖ ≤ ε → g (f y) = y)
    (hfg : ∀ᶠ x' in 𝓝 x, ∃ h : g x' ∈ m.carrier, f ⟨g x', h⟩ = x') : x ∈ pointsOf X m :=
  (exists_chart_of_inverse hε hf.continuousOn hgf hg.continuousAt h0 hfg).imp fun _ h => h.1

theorem abs_coord_le {y : Fin 3 → ℝ} {ε : ℝ} (h : ‖y‖ ≤ ε) (i : Fin 3) : |y i| ≤ ε :=
  (norm_le_pi_norm y i).trans h

theorem edgeCoord_eq_single {k : Fin 3} {y : Fin 3 → ℝ} (hy : y ∈ LocalModel.edge.carrier)
    (hk : 0 < edgeCoord y k) : edgeCoord y = Pi.single k (edgeCoord y k) := by
  funext l
  rcases eq_or_ne l k with rfl | hl
  · simp
  · rw [Pi.single_eq_of_ne hl]
    exact ((mem_edge_iff.1 hy).2 l k hl).resolve_right hk.ne'

/-- The wings of the triple line consist of surface points. -/
theorem mem_plane_of_mem_edgeSheet {k : Fin 3} {y : LocalModel.edge.carrier}
    (hy : y ∈ edgeSheet k) : y ∈ pointsOf LocalModel.edge.carrier .plane := by
  have hy' : 0 < edgeCoord y k := hy
  let f : LocalModel.plane.carrier → LocalModel.edge.carrier := fun z =>
    ⟨edgePoint ((y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0)
      (Pi.single k (max (edgeCoord y k + (z : Fin 3 → ℝ) 1) 0)),
      edgePoint_mem (isWingVector_single k (le_max_right _ _)) _⟩
  let g : LocalModel.edge.carrier → Fin 3 → ℝ := fun z =>
    ![(z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0, edgeCoord z k - edgeCoord y k, 0]
  have h0 : ∀ i, Continuous fun z : LocalModel.plane.carrier => (z : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hcf : Continuous f := (continuous_edgePoint.comp ((continuous_const.add (h0 0)).prodMk
    ((continuous_single (A := fun _ : Fin 3 => ℝ) k).comp
      ((continuous_const.add (h0 1)).max continuous_const)))).subtype_mk _
  have hcg : Continuous g := by
    refine continuous_pi fun i => ?_
    have h0 : Continuous fun z : LocalModel.edge.carrier => (z : Fin 3 → ℝ) 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    have h1 : Continuous fun z : LocalModel.edge.carrier => edgeCoord z k :=
      (continuous_edgeCoord k).comp continuous_subtype_val
    fin_cases i
    exacts [h0.sub continuous_const, h1.sub continuous_const, continuous_const]
  refine mem_pointsOf_of_inverse (half_pos hy') hcf hcg ?_ (fun z hz => ?_) ?_
  · funext i
    fin_cases i <;> simp [g]
  · have h1 := abs_le.1 (abs_coord_le hz 1)
    have h2 := mem_plane_carrier_iff.1 z.2
    have h3 : edgeCoord (f z) = Pi.single k (max (edgeCoord y k + (z : Fin 3 → ℝ) 1) 0) :=
      edgeCoord_edgePoint (isWingVector_single k (le_max_right _ _)) _
    have h4 : (f z : Fin 3 → ℝ) 0 = (y : Fin 3 → ℝ) 0 + (z : Fin 3 → ℝ) 0 := rfl
    have h5 : max (edgeCoord y k + (z : Fin 3 → ℝ) 1) 0 = edgeCoord y k + (z : Fin 3 → ℝ) 1 :=
      max_eq_left (by linarith)
    funext i
    fin_cases i
    · simp [g, h4]
    · simp [g, h3, h5]
    · simp [g, h2]
  · filter_upwards [(isOpen_edgeSheet k).mem_nhds hy] with z hz
    refine ⟨mem_plane_carrier_iff.2 rfl, Subtype.ext ?_⟩
    have hz' : 0 < edgeCoord z k := hz
    have h6 : edgeCoord y k + (edgeCoord z k - edgeCoord y k) = edgeCoord z k := by ring
    have h7 : (y : Fin 3 → ℝ) 0 + ((z : Fin 3 → ℝ) 0 - (y : Fin 3 → ℝ) 0) = (z : Fin 3 → ℝ) 0 := by
      ring
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, h6, h7, max_eq_left hz'.le]
    rw [← edgeCoord_eq_single z.2 hz', edgePoint_edgeCoord]

theorem continuous_coord_carrier (m : LocalModel) (i : Fin 3) :
    Continuous fun z : m.carrier => (z : Fin 3 → ℝ) i :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_vertexCoord_carrier (i : Fin 4) :
    Continuous fun z : LocalModel.vertex.carrier => vertexCoord z i :=
  (continuous_vertexCoord i).comp continuous_subtype_val

theorem continuous_edgeCoord_carrier (m : LocalModel) :
    Continuous fun z : m.carrier => edgeCoord z :=
  continuous_pi fun k => (continuous_edgeCoord k).comp continuous_subtype_val

theorem eq_or_eq_of_four : ∀ i j k m l : Fin 4, i ≠ j → k ≠ m → k ≠ i → k ≠ j → m ≠ i → m ≠ j →
    l ≠ i → l ≠ j → l = k ∨ l = m := by
  decide

/-- The sectors of the vertex consist of surface points. -/
theorem mem_plane_of_mem_vertexSheet {i j : Fin 4} (hij : i ≠ j) {y : LocalModel.vertex.carrier}
    (hy : y ∈ vertexSheet {i, j}) : y ∈ pointsOf LocalModel.vertex.carrier .plane := by
  have hi : 0 < vertexCoord y i := (hy i).2 (by simp)
  have hj : 0 < vertexCoord y j := (hy j).2 (by simp)
  let a : (Fin 3 → ℝ) → Fin 4 → ℝ := fun z l => if l = i then max (vertexCoord y i + z 0) 0 else
    if l = j then max (vertexCoord y j + z 1) 0 else 0
  have ha : ∀ z, IsSectorVector (a z) := fun z => by
    refine isSectorVector_of_card (s := {i, j}) (Finset.card_pair hij).le (fun l => ?_)
      fun l hl => ?_
    · simp only [a]
      split_ifs
      exacts [le_max_right _ _, le_max_right _ _, le_rfl]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp only [a, if_neg hl.1, if_neg hl.2]
  let f : LocalModel.plane.carrier → LocalModel.vertex.carrier := fun z =>
    ⟨vertexPoint (a z), vertexPoint_mem (ha z)⟩
  have hf : ∀ z, vertexCoord (f z) = a z := fun z => by
    obtain ⟨k, l, -, hk, -⟩ := (ha z).2
    exact vertexCoord_vertexPoint (ha z).1 hk
  let g : LocalModel.vertex.carrier → Fin 3 → ℝ := fun z =>
    ![vertexCoord z i - vertexCoord y i, vertexCoord z j - vertexCoord y j, 0]
  have hcf : Continuous f := by
    refine Continuous.subtype_mk (continuous_vertexPoint.comp (continuous_pi fun l => ?_)) _
    simp only [a]
    split_ifs
    exacts [(continuous_const.add (continuous_coord_carrier _ 0)).max continuous_const,
      (continuous_const.add (continuous_coord_carrier _ 1)).max continuous_const, continuous_const]
  have hcg : Continuous g := by
    refine continuous_pi fun l => ?_
    fin_cases l
    exacts [(continuous_vertexCoord_carrier i).sub continuous_const,
      (continuous_vertexCoord_carrier j).sub continuous_const, continuous_const]
  refine mem_pointsOf_of_inverse (half_pos (lt_min hi hj)) hcf hcg ?_ (fun z hz => ?_) ?_
  · funext l
    fin_cases l <;> simp [g]
  · have h0 := abs_le.1 (abs_coord_le hz 0)
    have h1 := abs_le.1 (abs_coord_le hz 1)
    have h2 := mem_plane_carrier_iff.1 z.2
    have h3 := min_le_left (vertexCoord y i) (vertexCoord y j)
    have h4 := min_le_right (vertexCoord y i) (vertexCoord y j)
    have h5 : a z i = vertexCoord y i + (z : Fin 3 → ℝ) 0 := by
      simp only [a, if_true]
      exact max_eq_left (by linarith)
    have h6 : a z j = vertexCoord y j + (z : Fin 3 → ℝ) 1 := by
      simp only [a, if_neg hij.symm, if_true]
      exact max_eq_left (by linarith)
    funext l
    fin_cases l
    · simp [g, hf, h5]
    · simp [g, hf, h6]
    · simp [g, h2]
  · filter_upwards [(isOpen_vertexCoord_pos {i, j}).mem_nhds fun l hl => (hy l).2 hl] with z hz
    refine ⟨mem_plane_carrier_iff.2 rfl, Subtype.ext ?_⟩
    have hzi : 0 < vertexCoord z i := hz i (by simp)
    have hzj : 0 < vertexCoord z j := hz j (by simp)
    conv_rhs => rw [← vertexPoint_vertexCoord z]
    show vertexPoint _ = _
    congr 1
    funext l
    obtain ⟨-, k, m, hkm, hk, hm⟩ := mem_vertex_iff.1 z.2
    simp only [a, g, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel]
    split_ifs with h1 h2
    · rw [h1, max_eq_left hzi.le]
    · rw [h2, max_eq_left hzj.le]
    · have hne : ∀ {n}, vertexCoord z n = 0 → n ≠ i ∧ n ≠ j := fun h =>
        ⟨fun h' => hzi.ne' (h' ▸ h), fun h' => hzj.ne' (h' ▸ h)⟩
      obtain ⟨k1, k2⟩ := hne hk
      obtain ⟨m1, m2⟩ := hne hm
      rcases eq_or_eq_of_four i j k m l hij hkm k1 k2 m1 m2 h1 h2 with rfl | rfl
      exacts [hk.symm, hm.symm]

theorem IsWingVector.exists_zeros {c : Fin 3 → ℝ} (h : IsWingVector c) :
    ∃ k l, k ≠ l ∧ c k = 0 ∧ c l = 0 := by
  rcases h.2 0 1 (by decide) with h0 | h0
  · rcases h.2 1 2 (by decide) with h1 | h1
    exacts [⟨0, 1, by decide, h0, h1⟩, ⟨0, 2, by decide, h0, h1⟩]
  · rcases h.2 0 2 (by decide) with h1 | h1
    exacts [⟨0, 1, by decide, h1, h0⟩, ⟨1, 2, by decide, h0, h1⟩]

/-- At the points of the rays of the vertex there are charts to the model of a triple line. -/
theorem exists_edgeChart_of_mem_vertexSheet {i : Fin 4} {y : LocalModel.vertex.carrier}
    (hy : y ∈ vertexSheet {i}) :
    ∃ e : OpenPartialHomeomorph LocalModel.vertex.carrier LocalModel.edge.carrier, IsChartAt e y ∧
      ∀ z, vertexCoord (e.symm z) =
        i.insertNth (max (vertexCoord y i + (z : Fin 3 → ℝ) 0) 0) (edgeCoord z) := by
  have hi : 0 < vertexCoord y i := (hy i).2 (by simp)
  let a : (Fin 3 → ℝ) → Fin 4 → ℝ := fun z =>
    i.insertNth (max (vertexCoord y i + z 0) 0) (edgeCoord z)
  have hai : ∀ z, a z i = max (vertexCoord y i + z 0) 0 := fun z => Fin.insertNth_apply_same _ _ _
  have has : ∀ z l, a z (i.succAbove l) = edgeCoord z l := fun z l =>
    Fin.insertNth_apply_succAbove _ _ _ _
  have ha : ∀ z : LocalModel.edge.carrier, IsSectorVector (a z) := fun z => by
    obtain ⟨k, l, hkl, hk, hl⟩ := (mem_edge_iff.1 z.2).exists_zeros
    refine ⟨i.forall_iff_succAbove.2 ⟨?_, fun m => ?_⟩, i.succAbove k, i.succAbove l,
      Fin.succAbove_right_injective.ne hkl, (has _ _).trans hk, (has _ _).trans hl⟩
    · rw [hai]
      exact le_max_right _ _
    · rw [has]
      exact edgeCoord_nonneg _ _
  let f : LocalModel.edge.carrier → LocalModel.vertex.carrier := fun z =>
    ⟨vertexPoint (a z), vertexPoint_mem (ha z)⟩
  have hf : ∀ z, vertexCoord (f z) = a z := fun z => by
    obtain ⟨k, l, -, hk, -⟩ := (ha z).2
    exact vertexCoord_vertexPoint (ha z).1 hk
  let g : LocalModel.vertex.carrier → Fin 3 → ℝ := fun z =>
    edgePoint (vertexCoord z i - vertexCoord y i) fun l => vertexCoord z (i.succAbove l)
  have hcf : Continuous f := by
    refine Continuous.subtype_mk (continuous_vertexPoint.comp (continuous_pi ?_)) _
    refine i.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩
    · simp only [hai]
      exact (continuous_const.add (continuous_coord_carrier _ 0)).max continuous_const
    · simp only [has]
      exact (continuous_edgeCoord l).comp continuous_subtype_val
  have hcg : Continuous g := continuous_edgePoint.comp
    (((continuous_vertexCoord_carrier i).sub continuous_const).prodMk
      (continuous_pi fun l => continuous_vertexCoord_carrier _))
  have key := exists_chart_of_inverse (x := y) (half_pos hi) hcf.continuousOn ?_ hcg.continuousAt
    ?_ ?_
  · obtain ⟨e, he, hef⟩ := key
    exact ⟨e, he, fun z => by rw [hef, hf]⟩
  · intro z hz
    have h0 := abs_le.1 (abs_coord_le hz 0)
    have h1 : (fun l => vertexCoord (f z) (i.succAbove l)) = edgeCoord z := funext fun l => by
      rw [hf, has]
    have h2 : vertexCoord (f z) i - vertexCoord y i = (z : Fin 3 → ℝ) 0 := by
      rw [hf, hai, max_eq_left (by linarith)]
      ring
    simp only [g, h1, h2, edgePoint_edgeCoord]
  · have : (fun l => vertexCoord y (i.succAbove l)) = 0 := funext fun l =>
      le_antisymm (not_lt.1 fun h => i.succAbove_ne l (by simpa using (hy _).1 h))
        (vertexCoord_nonneg _ _)
    simp only [g, sub_self, this, edgePoint_zero]
  · filter_upwards [(isOpen_vertexCoord_pos {i}).mem_nhds fun l hl => (hy l).2 hl] with z hz
    have hzi : 0 < vertexCoord z i := hz i (by simp)
    have hw : IsWingVector fun l => vertexCoord z (i.succAbove l) := by
      refine ⟨fun l => vertexCoord_nonneg _ _, fun m n hmn => ?_⟩
      obtain ⟨-, k, l, hkl, hk, hl⟩ := mem_vertex_iff.1 z.2
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := k) (y := i) fun h => hzi.ne' (h ▸ hk)
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := i) fun h => hzi.ne' (h ▸ hl)
      have hkl' : k ≠ l := fun h => hkl (h ▸ rfl)
      have : m = k ∨ m = l ∨ n = k ∨ n = l := by
        clear hk hl hkl
        revert k l m n
        decide
      rcases this with rfl | rfl | rfl | rfl
      exacts [.inl hk, .inl hl, .inr hk, .inr hl]
    refine ⟨edgePoint_mem hw _, Subtype.ext ?_⟩
    conv_rhs => rw [← vertexPoint_vertexCoord z]
    show vertexPoint _ = _
    congr 1
    refine funext (i.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩)
    · rw [hai]
      show max (vertexCoord y i + (vertexCoord z i - vertexCoord y i)) 0 = _
      rw [add_sub_cancel, max_eq_left hzi.le]
    · rw [has, edgeCoord_edgePoint hw]

/-- The rays of the vertex consist of points of triple lines. -/
theorem mem_edge_of_mem_vertexSheet {i : Fin 4} {y : LocalModel.vertex.carrier}
    (hy : y ∈ vertexSheet {i}) : y ∈ pointsOf LocalModel.vertex.carrier .edge :=
  (exists_edgeChart_of_mem_vertexSheet hy).imp fun _ h => h.1

end SimplePolyhedron
