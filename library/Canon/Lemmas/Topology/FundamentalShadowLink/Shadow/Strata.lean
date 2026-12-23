/-
The kinds of points of the polyhedron of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.BoundaryEdges
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.EulerNumbers
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LocalRegions
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.ProductComponents
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Seams
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Surface
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.TripleLines

/-!
# The strata of the polyhedron

The polyhedron of a fundamental shadow link is simple.  Its vertices are the centres of the
tetrahedra, one for each vertex of the graph; its triple lines run along the edges of the graph; its
regions are annuli, one along each component of the link; and the link is its boundary.

## Main results

* `FundamentalShadowLink.isSimplePolyhedron_polyhedron`: every point has a chart.
* `FundamentalShadowLink.pointsOf_vertex`, `pointsOf_edge`, `pointsOf_plane`,
  `pointsOf_boundaryPlane`, `pointsOf_boundaryEdge`: the strata.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {v : Fin g} {p : Fin 4 → ℝ} {i j : Fin 4}

/-- **Three cases**: the least coordinate is attained four times, three times or twice. -/
theorem spread_cases (hp : p ∈ spread) : (p = fun _ => 1 / 4) ∨
    (∃ i T, 1 / 4 < T ∧ T ≤ 2 / 3 ∧ p = axisPoint i T) ∨
      ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → p k < p i ∧ p k < p j := by
  obtain ⟨⟨h0, hsum⟩, a, c, hac, hpac, hmin⟩ := hp
  obtain ⟨i, j, hij, ⟨hia, hic⟩, ⟨hja, hjc⟩, hall⟩ := exists_other_corners hac
  have huniv : (Finset.univ : Finset (Fin 4)) = {a, c, i, j} := by
    ext m
    simpa using hall m
  rw [huniv, Finset.sum_insert (by simp [hac, hia.symm, hja.symm]),
    Finset.sum_insert (by simp [hic.symm, hjc.symm]), Finset.sum_pair hij, ← hpac] at hsum
  have axis : ∀ i j, (∀ m, m = a ∨ m = c ∨ m = i ∨ m = j) → j ≠ i → a ≠ i → c ≠ i → p a < p i →
      p j = p a → p a + (p a + (p i + p j)) = 1 →
        ∃ i T, 1 / 4 < T ∧ T ≤ 2 / 3 ∧ p = axisPoint i T := by
    intro i j hall hji hai hci hi hj hsum
    refine ⟨i, p i, by linarith, (h0 i).2, funext fun m => ?_⟩
    rcases hall m with rfl | rfl | rfl | rfl
    · rw [axisPoint_of_ne hai]
      linarith
    · rw [axisPoint_of_ne hci]
      linarith
    · rw [axisPoint_same]
    · rw [axisPoint_of_ne hji]
      linarith
  rcases (hmin i).eq_or_lt with hi | hi <;> rcases (hmin j).eq_or_lt with hj | hj
  · left
    funext m
    rcases hall m with rfl | rfl | rfl | rfl <;> linarith
  · refine Or.inr (Or.inl (axis j i (fun m => ?_) hij hja.symm hjc.symm hj hi.symm (by linarith)))
    rcases hall m with h | h | h | h <;> tauto
  · exact Or.inr (Or.inl (axis i j hall hij.symm hia.symm hic.symm hi hj.symm hsum))
  · refine Or.inr (Or.inr ⟨i, j, hij, fun k hki hkj => ?_⟩)
    rcases hall k with rfl | rfl | rfl | rfl
    exacts [⟨hi, hj⟩, ⟨hpac ▸ hi, hpac ▸ hj⟩, absurd rfl hki, absurd rfl hkj]

/-- The point lies between the corners `i` and `j`: their coordinates exceed the other two. -/
def IsBetween (D : FundamentalShadowLink g) (v : Fin g) (i j : Fin 4) (x : D.polyhedron) : Prop :=
  i ≠ j ∧ ∃ p ∈ spread, D.cell v p = x ∧ ∀ k, k ≠ i → k ≠ j → p k < p i ∧ p k < p j

/-- Points between two corners lie on the rays. -/
theorem IsBetween.exists_ray {x : D.polyhedron} (h : D.IsBetween v i j x) :
    ∃ b, IsOnStrand i j b ∧ ∃ u ∈ Ico (0 : ℝ) 1, D.cell v (ray b u) = x := by
  obtain ⟨hij, p, hp, rfl, hlt⟩ := h
  obtain ⟨b, hb, u, hu, rfl⟩ := FundamentalShadowLink.exists_ray hp hij hlt
  exact ⟨b, hb, u, hu, rfl⟩

/-- The chart at the centre of a tetrahedron. -/
theorem exists_centreChart (v : Fin g) :
    ∃ e : OpenPartialHomeomorph D.polyhedron LocalModel.vertex.carrier,
      IsChartAt e (D.cell v fun _ => 1 / 4) ∧ ∀ y, e.symm y = D.cell v (blockCoord y) := by
  obtain ⟨φ, hφs, hφ⟩ := exists_vertexChart (D := D) v
  have h0 : blockCoord (vertexZero : Fin 3 → ℝ) = fun _ => 1 / 4 := funext fun i => by
    fin_cases i <;> simp [blockCoord, vertexForm, vertexZero]
  have hs : vertexZero ∈ φ.source := by
    rw [hφs]
    intro i
    rw [h0]
    norm_num
  refine ⟨φ.symm, ?_, fun y => hφ y⟩
  rw [← h0, ← hφ]
  refine ⟨φ.map_source hs, ?_⟩
  rw [φ.left_inv hs]
  rfl

/-- The corner that the gluing makes of `i` and the one that it makes of `j`. -/
theorem IsBetween.across {x : D.polyhedron} {p : Fin 4 → ℝ} (hij : i ≠ j) (hp : p ∈ spread)
    (hlt : ∀ k, k ≠ i → k ≠ j → p k < p i ∧ p k < p j) (σ : Equiv.Perm (Fin 4))
    (hx : D.cell v (p ∘ σ.symm) = x) : D.IsBetween v (σ i) (σ j) x := by
  refine ⟨σ.injective.ne hij, _, comp_symm_mem hp σ, hx, fun k hki hkj => ?_⟩
  have := hlt (σ.symm k) (fun h => hki (by rw [← h, Equiv.apply_symm_apply]))
    fun h => hkj (by rw [← h, Equiv.apply_symm_apply])
  simpa using this

/-- **Charts at the points of the triple lines**: the wings lie between the corner of the line and
the other corners. -/
theorem exists_axisChart (v : Fin g) (i : Fin 4) {T : ℝ} (hT : 1 / 4 < T) (hT' : T ≤ 2 / 3) :
    ∃ e : OpenPartialHomeomorph D.polyhedron LocalModel.edge.carrier,
      IsChartAt e (D.cell v (axisPoint i T)) ∧
        ∀ k, ∀ᶠ y in 𝓝 (centre .edge), y ∈ edgeSheet k →
          D.IsBetween v i (i.succAbove k) (e.symm y) ∨
            D.IsBetween (D.partner (v, i)).1 (D.gluing (v, i) i)
              (D.gluing (v, i) (i.succAbove k)) (e.symm y) := by
  rcases hT'.eq_or_lt with rfl | hT'
  · obtain ⟨e, he, hes⟩ := exists_seamChart (D := D) (v, i)
    have h0 : D.seam (v, i) 0 = D.cell v (axisPoint i (2 / 3)) := by
      have h1 : edgeCoord 0 = 0 := funext fun k => by fin_cases k <;> simp [edgeCoord]
      refine (if_pos le_rfl).trans (congrArg (D.cell v) (funext (i.forall_iff_succAbove.2 ?_)))
      refine ⟨by simp [sidePoint_same, axisPoint_same], fun l => ?_⟩
      rw [sidePoint_succAbove, axisPoint_of_ne (i.succAbove_ne l), h1]
      simp
      norm_num
    refine ⟨e, h0 ▸ he, fun k => ?_⟩
    have hn : ∀ᶠ y : LocalModel.edge.carrier in 𝓝 (centre .edge), ‖(y : Fin 3 → ℝ)‖ < 1 / 18 :=
      continuous_subtype_val.norm.continuousAt.eventually_lt continuousAt_const
        (by simp [centre])
    filter_upwards [hn] with y hy hyk
    have hyk' : 0 < edgeCoord y k := hyk
    obtain ⟨hmem, h1, h2⟩ := sidePoint_mem (i := i) (mem_edge_iff.1 y.2) (abs_nonneg _)
      (abs_coord_le hy.le 0) fun k => (edgeCoord_le hy.le k).trans_eq (by norm_num)
    have hlt : ∀ m, m ≠ i → m ≠ i.succAbove k →
        sidePoint i |(y : Fin 3 → ℝ) 0| (edgeCoord y) m <
          sidePoint i |(y : Fin 3 → ℝ) 0| (edgeCoord y) i ∧
        sidePoint i |(y : Fin 3 → ℝ) 0| (edgeCoord y) m <
          sidePoint i |(y : Fin 3 → ℝ) 0| (edgeCoord y) (i.succAbove k) := fun m hmi hmk => by
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmi
      refine ⟨(h2 l).trans h1, ?_⟩
      have hl : edgeCoord y l = 0 :=
        ((mem_edge_iff.1 y.2).2 l k fun h => hmk (h ▸ rfl)).resolve_right hyk'.ne'
      rw [sidePoint_succAbove, sidePoint_succAbove, hl]
      linarith
    rw [hes]
    by_cases hy0 : (y : Fin 3 → ℝ) 0 ≤ 0
    · exact Or.inl ⟨(i.succAbove_ne k).symm, _, hmem, (if_pos hy0).symm, hlt⟩
    · exact Or.inr (.across (i.succAbove_ne k).symm hmem hlt _ (if_neg hy0).symm)
  · obtain ⟨φ, hφs, hφ⟩ := exists_vertexChart (D := D) v
    have hp := axisPoint_mem (i := i) hT.le hT'.le
    set y₀ : LocalModel.vertex.carrier := ⟨vertexPoint (axisPoint i T), vertexPoint_mem_carrier hp⟩
    have hc : vertexCoord y₀ = fun k => axisPoint i T k - (1 - T) / 3 := by
      have h1 : (y₀ : Fin 3 → ℝ) = vertexPoint fun k => axisPoint i T k - (1 - T) / 3 := by
        funext k
        show vertexPoint _ k = _
        fin_cases k <;> simp [vertexPoint] <;> ring
      rw [h1]
      refine vertexCoord_vertexPoint (k := i.succAbove 0) (fun k => ?_) ?_
      · rcases eq_or_ne k i with rfl | hk
        · rw [axisPoint_same]
          linarith
        · rw [axisPoint_of_ne hk, sub_self]
      · rw [axisPoint_of_ne (i.succAbove_ne 0), sub_self]
    have hy₀ : y₀ ∈ vertexSheet {i} := fun k => by
      rw [hc, Finset.mem_singleton]
      rcases eq_or_ne k i with rfl | hk
      · simp only [axisPoint_same, iff_true]
        linarith
      · simp [axisPoint_of_ne hk, hk]
    obtain ⟨e, he, hes⟩ := exists_edgeChart_of_mem_vertexSheet hy₀
    have hb : blockCoord y₀ = axisPoint i T := blockCoord_vertexPoint hp.1.2
    have hs : y₀ ∈ φ.source := by
      rw [hφs]
      intro k
      rw [hb]
      rcases eq_or_ne k i with rfl | hk
      · rw [axisPoint_same]
        constructor <;> linarith
      · rw [axisPoint_of_ne hk]
        constructor <;> linarith
    refine ⟨φ.symm.trans e, ?_, fun k => ?_⟩
    · rw [← hb, ← hφ]
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        refine ⟨φ.map_source hs, ?_⟩
        rw [mem_preimage, φ.left_inv hs]
        exact he.1
      · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hs]
        exact he.2
    · have he0 : e y₀ = centre .edge := Subtype.ext he.2
      have ht : Tendsto e.symm (𝓝 (centre .edge)) (𝓝 y₀) := he0 ▸ e.tendsto_symm he.1
      have h0 : ∀ᶠ y : LocalModel.edge.carrier in 𝓝 (centre .edge),
          0 < vertexCoord y₀ i + (y : Fin 3 → ℝ) 0 := by
        refine continuousAt_const.eventually_lt
          (continuous_const.add (continuous_coord_carrier _ 0)).continuousAt ?_
        have : (centre .edge : Fin 3 → ℝ) 0 = 0 := rfl
        rw [this, add_zero]
        exact (hy₀ i).2 (Finset.mem_singleton_self i)
      filter_upwards [h0, ht.eventually (φ.open_source.mem_nhds hs)] with y hy hyφ hyk
      have hyk' : 0 < edgeCoord y k := hyk
      rw [hφs] at hyφ
      refine Or.inl ⟨(i.succAbove_ne k).symm, _, blockCoord_mem_spread (e.symm y).2 fun m =>
        ⟨(hyφ m).1.le, (hyφ m).2.le⟩, (hφ _).symm, fun m hmi hmk => ?_⟩
      have hlt : ∀ m n, vertexCoord (e.symm y) m < vertexCoord (e.symm y) n →
          blockCoord (e.symm y) m < blockCoord (e.symm y) n := fun m n h => by
        simp only [vertexCoord] at h
        simp only [blockCoord]
        linarith
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmi
      have hl : edgeCoord y l = 0 :=
        ((mem_edge_iff.1 y.2).2 l k fun h => hmk (h ▸ rfl)).resolve_right hyk'.ne'
      refine ⟨hlt _ _ ?_, hlt _ _ ?_⟩ <;> rw [hes, Fin.insertNth_apply_succAbove, hl]
      · rw [Fin.insertNth_apply_same]
        exact lt_max_of_lt_left hy
      · rwa [Fin.insertNth_apply_succAbove]

/-- The centres of the tetrahedra. -/
def centres (D : FundamentalShadowLink g) : Set D.polyhedron :=
  range fun v => D.cell v fun _ => 1 / 4

/-- Every point is a centre, lies on a triple line, on a ray or on the link. -/
theorem mem_strata (x : D.polyhedron) :
    x ∈ D.centres ∨ x ∈ D.triple ∨ x ∈ D.rays (Ioo 0 1) ∨ x ∈ D.rays {0} := by
  obtain ⟨v, p, hp, rfl⟩ := exists_cell x
  rcases spread_cases hp with rfl | ⟨i, T, hT, hT', rfl⟩ | ⟨i, j, hij, hlt⟩
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨v, i, T, hT, hT', rfl⟩)
  · obtain ⟨b, hb, u, hu, h⟩ := IsBetween.exists_ray (D := D) (v := v) ⟨hij, p, hp, rfl, hlt⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact Or.inr (Or.inr (Or.inr ⟨v, b, ⟨i, j, hb⟩, 0, rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨v, b, ⟨i, j, hb⟩, u, ⟨hu0, hu.2⟩, h⟩))

theorem mem_vertex_of_centres {x : D.polyhedron} (hx : x ∈ D.centres) :
    x ∈ pointsOf D.polyhedron .vertex := by
  obtain ⟨v, rfl⟩ := hx
  exact (exists_centreChart v).imp fun _ h => h.1

theorem mem_edge_of_triple {x : D.polyhedron} (hx : x ∈ D.triple) :
    x ∈ pointsOf D.polyhedron .edge := by
  obtain ⟨v, i, T, hT, hT', rfl⟩ := hx
  exact (exists_axisChart v i hT hT').imp fun _ h => h.1

variable (D)

/-- **The vertices** are the centres of the tetrahedra. -/
theorem pointsOf_vertex : pointsOf D.polyhedron .vertex = D.centres := by
  refine Subset.antisymm (fun x hx => ?_) fun x => mem_vertex_of_centres
  obtain ⟨h1, h2, h3⟩ := notMem_of_mem_vertex hx
  rcases mem_strata x with h | h | h | h
  exacts [h, absurd (mem_edge_of_triple h) h3, absurd (mem_plane_of_rays h) h1,
    absurd (mem_boundaryPlane_of_rays h) h2]

/-- **The triple lines** run along the edges of the graph. -/
theorem pointsOf_edge : pointsOf D.polyhedron .edge = D.triple := by
  refine Subset.antisymm (fun x hx => ?_) fun x => mem_edge_of_triple
  obtain ⟨h1, h2⟩ := notMem_of_mem_edge hx
  rcases mem_strata x with h | h | h | h
  exacts [absurd hx (notMem_of_mem_vertex (mem_vertex_of_centres h)).2.2, h,
    absurd (mem_plane_of_rays h) h1, absurd (mem_boundaryPlane_of_rays h) h2]

/-- **The surface points** lie on the rays. -/
theorem pointsOf_plane : pointsOf D.polyhedron .plane = D.rays (Ioo 0 1) := by
  refine Subset.antisymm (fun x hx => ?_) fun x => mem_plane_of_rays
  rcases mem_strata x with h | h | h | h
  exacts [absurd hx (notMem_of_mem_vertex (mem_vertex_of_centres h)).1,
    absurd hx (notMem_of_mem_edge (mem_edge_of_triple h)).1, h,
    absurd (mem_boundaryPlane_of_rays h) (notMem_of_mem_plane hx)]

/-- **The boundary points** are those of the link. -/
theorem pointsOf_boundaryPlane : pointsOf D.polyhedron .boundaryPlane = D.rays {0} := by
  refine Subset.antisymm (fun x hx => ?_) fun x => mem_boundaryPlane_of_rays
  rcases mem_strata x with h | h | h | h
  exacts [absurd hx (notMem_of_mem_vertex (mem_vertex_of_centres h)).2.1,
    absurd hx (notMem_of_mem_edge (mem_edge_of_triple h)).2,
    absurd hx (notMem_of_mem_plane (mem_plane_of_rays h)), h]

/-- No triple line ends at the boundary. -/
theorem pointsOf_boundaryEdge : pointsOf D.polyhedron .boundaryEdge = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := notMem_of_mem_boundaryEdge hx
  rcases mem_strata x with h | h | h | h
  exacts [h4 (mem_vertex_of_centres h), h3 (mem_edge_of_triple h), h1 (mem_plane_of_rays h),
    h2 (mem_boundaryPlane_of_rays h)]

/-- **The polyhedron is simple.** -/
theorem isSimplePolyhedron_polyhedron : IsSimplePolyhedron D.polyhedron := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases mem_strata x with h | h | h | h
  exacts [⟨_, mem_vertex_of_centres h⟩, ⟨_, mem_edge_of_triple h⟩, ⟨_, mem_plane_of_rays h⟩,
    ⟨_, mem_boundaryPlane_of_rays h⟩]

end FundamentalShadowLink
