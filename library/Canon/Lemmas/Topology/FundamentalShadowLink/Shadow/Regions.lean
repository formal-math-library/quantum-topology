/-
The regions of the polyhedron of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Strata

/-!
# The regions of the polyhedron

The regions of the polyhedron of a fundamental shadow link are annuli, one along each component of
the link.  Between the corners `i` and `j` of a tetrahedron lies the region along the strand of the
link between these corners.  So the charts show at each vertex and at each triple line the regions
that belong to the strands.

## Main results

* `FundamentalShadowLink.shadowRegionEquiv`, `eulerChar_region`: the regions.
* `FundamentalShadowLink.edgeEquiv`, `eulerChar_edge`, `exists_edgeChart`: the triple lines.
* `FundamentalShadowLink.exists_centreChart_region`: the regions at a vertex.
* `FundamentalShadowLink.isRegionNear_boundary_iff`: the region at the boundary.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The regions are annuli, one along each component of the link. -/
theorem exists_regionEquiv :
    ∃ F : ConnectedComponents D.link ≃ SimplePolyhedron.Region D.polyhedron,
      (∀ v (b : strands) (u : Ioo (0 : ℝ) 1),
        D.cell v (ray b u) ∈ regionSet (F (ConnectedComponents.mk (D.linkPoint v b)))) ∧
      ∀ l, eulerChar (ConnectedComponents.mk ⁻¹' {F l} : Set (pointsOf D.polyhedron .plane)) =
        0 := by
  obtain ⟨h, hh⟩ := D.exists_rays (J := Ioo 0 1) fun u hu => ⟨hu.1.le, hu.2⟩
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo one_pos)
  obtain ⟨F, hF, hχ⟩ := exists_componentsEquiv (h.trans (Homeomorph.setCongr D.pointsOf_plane.symm))
  refine ⟨F, fun v b u => ?_, fun l => ?_⟩
  · rw [← hF _ u, ← hh]
    exact ⟨_, rfl⟩
  · obtain ⟨e⟩ := hχ l
    rw [← eulerChar_congr e.toHomotopyEquiv, D.eulerChar_component_prod]

/-- The region along a component of the link. -/
def regionEquiv : ConnectedComponents D.link ≃ SimplePolyhedron.Region D.polyhedron :=
  D.exists_regionEquiv.choose

/-- The regions have the Euler characteristic `0`. -/
theorem eulerChar_region (l : ConnectedComponents D.link) : eulerChar
    (ConnectedComponents.mk ⁻¹' {D.regionEquiv l} : Set (pointsOf D.polyhedron .plane)) = 0 :=
  D.exists_regionEquiv.choose_spec.2 l

variable {D} {v : Fin g} {i j : Fin 4} {x : D.polyhedron}

/-- **Between two corners** lies the region along their strand. -/
theorem IsBetween.mem_regionSet (h : D.IsBetween v i j x) (hx : x ∈ pointsOf D.polyhedron .plane) :
    x ∈ regionSet (D.regionEquiv (D.strand v (strandBetween i j))) := by
  obtain ⟨b, hb, u, hu, rfl⟩ := h.exists_ray
  rcases hu.1.eq_or_lt with rfl | hu0
  · exact absurd (D.pointsOf_boundaryPlane.symm.subset ⟨v, b, ⟨i, j, hb⟩, 0, rfl, rfl⟩)
      (notMem_of_mem_plane hx)
  · have := D.exists_regionEquiv.choose_spec.1 v ⟨b, i, j, hb⟩ ⟨u, hu0, hu.2⟩
    rwa [show ConnectedComponents.mk (D.linkPoint v ⟨b, i, j, hb⟩) = _ from
      D.component_of_eq_zero v _ false hb.ne hb.eq_zero _] at this

/-- **The regions at a triple line**: in a chart they are those of the three strands at the
corner. -/
theorem exists_axisChart_region (v : Fin g) (i : Fin 4) {T : ℝ} (hT : 1 / 4 < T) (hT' : T ≤ 2 / 3) :
    ∃ e : OpenPartialHomeomorph D.polyhedron LocalModel.edge.carrier,
      IsChartAt e (D.cell v (axisPoint i T)) ∧ ∀ k, IsRegionNear e (wing k)
        (D.regionEquiv (D.strand v (strandBetween i (i.succAbove k)))) := by
  obtain ⟨e, he, h⟩ := exists_axisChart (D := D) v i hT hT'
  have he0 : e (D.cell v (axisPoint i T)) = centre .edge := Subtype.ext he.2
  refine ⟨e, he, fun k => (isRegionNear_iff isSheets_edge he k _).2 ?_⟩
  filter_upwards [h k, he0 ▸ e.open_target.mem_nhds (e.map_source he.1)] with y hy hyt hyk
  have hp : e.symm y ∈ pointsOf D.polyhedron .plane :=
    mem_pointsOf_of_mem_source e (e.map_target hyt) (by
      rw [e.right_inv hyt]
      exact mem_plane_of_mem_edgeSheet hyk)
  rcases hy hyk with h' | h'
  · exact h'.mem_regionSet hp
  · have h2 := h'.mem_regionSet hp
    rwa [D.gluing_apply (v, i),
      D.strand_strandBetween_gluing (v, i) (i.succAbove_ne k).symm] at h2

/-- **The regions at a vertex**: in a chart they are those of the six strands. -/
theorem exists_centreChart_region (v : Fin g) :
    ∃ e : OpenPartialHomeomorph D.polyhedron LocalModel.vertex.carrier,
      IsChartAt e (D.cell v fun _ => 1 / 4) ∧ ∀ i j, i ≠ j →
        IsRegionNear e (tetVertex i + tetVertex j)
          (D.regionEquiv (D.strand v (strandBetween i j))) := by
  obtain ⟨e, he, hes⟩ := exists_centreChart (D := D) v
  have he0 : e (D.cell v fun _ => 1 / 4) = centre .vertex := Subtype.ext he.2
  refine ⟨e, he, fun i j hij => ?_⟩
  rw [← Finset.sum_pair hij]
  refine (isRegionNear_iff isSheets_vertex he ⟨{i, j}, Finset.card_pair hij⟩ _).2 ?_
  have hb : ∀ᶠ y : LocalModel.vertex.carrier in 𝓝 (centre .vertex),
      ∀ k, 0 < blockCoord y k ∧ blockCoord y k < 2 / 3 := by
    have hc : ∀ k, Continuous fun y : LocalModel.vertex.carrier => blockCoord y k := fun k =>
      (continuous_apply k).comp (continuous_blockCoord.comp continuous_subtype_val)
    have h0 : ∀ k, blockCoord (centre .vertex : Fin 3 → ℝ) k = 1 / 4 := fun k => by
      fin_cases k <;> simp [blockCoord, vertexForm, centre]
    refine eventually_all.2 fun k => (continuousAt_const.eventually_lt (hc k).continuousAt ?_).and
      ((hc k).continuousAt.eventually_lt continuousAt_const ?_) <;> rw [h0] <;> norm_num
  filter_upwards [hb, he0 ▸ e.open_target.mem_nhds (e.map_source he.1)] with y hy hyt hys
  refine IsBetween.mem_regionSet ⟨hij, _, blockCoord_mem_spread y.2 fun k =>
    ⟨(hy k).1.le, (hy k).2.le⟩, (hes y).symm, fun k hki hkj => ?_⟩ ?_
  · have hlt : ∀ m, m ∈ ({i, j} : Finset (Fin 4)) → blockCoord y k < blockCoord y m := by
      intro m hm
      have h1 := (hys m).2 hm
      have h2 := not_lt.1 fun h => (by simpa [hki, hkj] using (hys k).1 h : False)
      simp only [vertexCoord] at h1 h2
      simp only [blockCoord]
      linarith
    exact ⟨hlt i (by simp), hlt j (by simp)⟩
  · refine mem_pointsOf_of_mem_source e (e.map_target hyt) ?_
    rw [e.right_inv hyt]
    exact mem_plane_of_mem_vertexSheet hij hys

/-- Near a point of the link there is only the region along its component. -/
theorem eventually_mem_regionSet (v : Fin g) (b : strands) :
    ∀ᶠ x in 𝓝 (D.cell v b), x ∈ pointsOf D.polyhedron .plane →
      x ∈ regionSet (D.regionEquiv (ConnectedComponents.mk (D.linkPoint v b))) := by
  obtain ⟨h, hh⟩ := D.exists_rays (J := Ico 0 1) subset_rfl
  obtain ⟨b, i, j, hb⟩ := b
  set n := D.linkPoint v ⟨b, i, j, hb⟩
  have hx : (h (n, ⟨0, le_rfl, one_pos⟩) : D.polyhedron) = D.cell v b :=
    (hh v ⟨b, i, j, hb⟩ ⟨0, le_rfl, one_pos⟩).trans (congrArg (D.cell v) hb.ray_zero)
  have hn : ∀ᶠ m in 𝓝 n, ConnectedComponents.mk m = ConnectedComponents.mk n := by
    obtain ⟨G, hG, hmem⟩ := D.exists_isOpenEmbedding_link n
    filter_upwards [hG.isOpen_range.mem_nhds hmem] with m hm
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range hG.continuous).subset_connectedComponent hmem hm)
  have ht : Tendsto (fun y => (h.symm y).1) (𝓝 (h (n, ⟨0, le_rfl, one_pos⟩))) (𝓝 n) := by
    have hc : Continuous fun y => (h.symm y).1 := continuous_fst.comp h.symm.continuous
    exact hc.tendsto' _ _ (by rw [h.symm_apply_apply])
  have h1 := ht.eventually hn
  rw [nhds_subtype_eq_comap, eventually_comap, hx] at h1
  filter_upwards [h1] with x hx hxp
  rw [D.pointsOf_plane] at hxp
  obtain ⟨w, b', hb', u, hu, rfl⟩ := hxp
  have h2 : (h (D.linkPoint w ⟨b', hb'⟩, ⟨u, hu.1.le, hu.2⟩) : D.polyhedron) =
      D.cell w (ray b' u) := hh w ⟨b', hb'⟩ ⟨u, hu.1.le, hu.2⟩
  have h3 := hx _ h2
  rw [h.symm_apply_apply] at h3
  rw [← h3]
  exact D.exists_regionEquiv.choose_spec.1 w ⟨b', hb'⟩ ⟨u, hu⟩

/-- **The region at the boundary** is the one along the component of the link. -/
theorem isRegionNear_boundary_iff {v : Fin g} {b : strands}
    {e : OpenPartialHomeomorph D.polyhedron LocalModel.boundaryPlane.carrier}
    (he : IsChartAt e (D.cell v b)) (Y : SimplePolyhedron.Region D.polyhedron) :
    IsRegionNear e (wing 0) Y ↔
      Y = D.regionEquiv (ConnectedComponents.mk (D.linkPoint v b)) := by
  have he0 : e (D.cell v b) = centre .boundaryPlane := Subtype.ext he.2
  have ht : Tendsto e.symm (𝓝 (centre .boundaryPlane)) (𝓝 (D.cell v b)) :=
    he0 ▸ e.tendsto_symm he.1
  have key : IsRegionNear e (wing 0)
      (D.regionEquiv (ConnectedComponents.mk (D.linkPoint v b))) := by
    refine (isRegionNear_iff isSheets_boundaryPlane he () _).2 ?_
    filter_upwards [ht.eventually (eventually_mem_regionSet v b),
      he0 ▸ e.open_target.mem_nhds (e.map_source he.1)] with y hy hyt hys
    refine hy (mem_pointsOf_of_mem_source e (e.map_target hyt) ?_)
    rw [e.right_inv hyt]
    exact mem_plane_of_boundaryPlane hys
  exact ⟨fun h => eq_of_isRegionNear h key, fun h => h ▸ key⟩

variable (D)

/-- The triple lines are open arcs, one over each edge of the graph. -/
theorem exists_edgeEquiv : ∃ F : D.ShadowEdge ≃ ConnectedComponents (pointsOf D.polyhedron .edge),
    (∀ e (x : pointsOf D.polyhedron .edge), ConnectedComponents.mk x = F e →
      ∃ t ∈ Ioo (-1 : ℝ) 1, (x : D.polyhedron) = triplePoint e t) ∧
    ∀ e, eulerChar (ConnectedComponents.mk ⁻¹' {F e} : Set (pointsOf D.polyhedron .edge)) = 1 := by
  obtain ⟨h, hh⟩ := D.exists_triple
  have : ConnectedSpace (Ioo (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo (by norm_num))
  obtain ⟨F, hF, hχ⟩ := exists_componentsEquiv (h.trans (Homeomorph.setCongr D.pointsOf_edge.symm))
  have hinj : Function.Injective fun e : D.ShadowEdge => ConnectedComponents.mk e := by
    intro e f hef
    have := ConnectedComponents.coe_eq_coe'.1 hef
    rwa [connectedComponent_eq_singleton, mem_singleton_iff] at this
  refine ⟨(Equiv.ofBijective _ ⟨hinj, ConnectedComponents.surjective_coe⟩).trans F,
    fun e x hx => ?_, fun e => ?_⟩
  · obtain ⟨⟨f, t⟩, rfl⟩ := (h.trans (Homeomorph.setCongr D.pointsOf_edge.symm)).surjective x
    rw [hF] at hx
    obtain rfl := hinj (F.injective hx)
    exact ⟨t, t.2, hh f t⟩
  · obtain ⟨k⟩ := hχ (ConnectedComponents.mk e)
    have hu : Unique (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk e} : Set D.ShadowEdge) :=
      ⟨⟨⟨e, rfl⟩⟩, fun f => Subtype.ext (hinj f.2)⟩
    have : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
      (convex_Ioo (-1) 1).contractibleSpace (nonempty_Ioo.2 (by norm_num))
    refine (eulerChar_congr k.toHomotopyEquiv).symm.trans ?_
    rw [eulerChar_congr (Homeomorph.uniqueProd _ _).toHomotopyEquiv]
    exact eulerChar_of_contractible

/-- The triple line over an edge of the graph. -/
def edgeEquiv : D.ShadowEdge ≃ ConnectedComponents (pointsOf D.polyhedron .edge) :=
  D.exists_edgeEquiv.choose

/-- The triple lines have the Euler characteristic `1`. -/
theorem eulerChar_edge (e : D.ShadowEdge) : eulerChar
    (ConnectedComponents.mk ⁻¹' {D.edgeEquiv e} : Set (pointsOf D.polyhedron .edge)) = 1 :=
  D.exists_edgeEquiv.choose_spec.2 e

/-- The regions of the polyhedron are those of the cells of the state sum. -/
def shadowRegionEquiv : D.Region ≃ SimplePolyhedron.Region D.polyhedron :=
  (Equiv.ofBijective _ D.regionComponent_bijective).trans D.regionEquiv

variable {D}

/-- The three strands at a corner. -/
theorem exists_cornerStrands (i : Fin 4) : ∃ σ : Equiv.Perm (Fin 3), ∀ k,
    strandBetween i (i.succAbove k) =
      ![(cornerStrands i).1, (cornerStrands i).2.1, (cornerStrands i).2.2] (σ k) := by
  revert i
  decide

/-- The corners at the other end of an edge in the order of this end. -/
theorem exists_succAbove_perm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ k, σ (i.succAbove (τ k)) = (σ i).succAbove k := by
  have h : ∀ k, ∃ l, σ (i.succAbove l) = (σ i).succAbove k := fun k => by
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x := σ.symm ((σ i).succAbove k)) (y := i) fun h =>
      (σ i).succAbove_ne k ((Equiv.symm_apply_eq σ).1 h)
    exact ⟨l, by rw [hl, Equiv.apply_symm_apply]⟩
  choose τ hτ using h
  have hinj : Function.Injective τ := fun k l hkl => by
    have := hτ k
    rw [hkl, hτ l] at this
    exact (Fin.succAbove_right_injective this).symm
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), hτ⟩

/-- **The regions at a triple line** are the three regions of the edge. -/
theorem exists_edgeChart {e : D.ShadowEdge} {x : pointsOf D.polyhedron .edge}
    (hx : ConnectedComponents.mk x = D.edgeEquiv e) :
    ∃ c : OpenPartialHomeomorph D.polyhedron LocalModel.edge.carrier, IsChartAt c x ∧
      ∃ σ : Equiv.Perm (Fin 3), ∀ k,
        IsRegionNear c (wing k) (D.shadowRegionEquiv (D.edgeRegions e (σ k))) := by
  obtain ⟨t, ht, hxt⟩ := D.exists_edgeEquiv.choose_spec.1 e x hx
  have h0 : ∃ σ : Equiv.Perm (Fin 3), ∀ k,
      D.strand e.1.1 (strandBetween e.1.2 (e.1.2.succAbove k)) =
        D.regionComponent (D.edgeRegions e (σ k)) := by
    obtain ⟨σ, hσ⟩ := exists_cornerStrands e.1.2
    refine ⟨σ, fun k => ?_⟩
    rw [hσ]
    generalize σ k = m
    fin_cases m <;> rfl
  obtain ⟨σ, hσ⟩ := h0
  rcases le_total t 0 with h | h
  · obtain ⟨c, hc, hcr⟩ := exists_axisChart_region (D := D) e.1.1 e.1.2 (T := 2 / 3 + 5 * t / 12)
      (by linarith [ht.1]) (by linarith)
    refine ⟨c, ?_, σ, fun k => ?_⟩
    · rwa [hxt, triplePoint, if_pos h]
    · have := hcr k
      rwa [hσ] at this
  · obtain ⟨c, hc, hcr⟩ := exists_axisChart_region (D := D) (D.partner e.1).1 (D.partner e.1).2
      (T := 2 / 3 - 5 * t / 12) (by linarith [ht.2]) (by linarith)
    obtain ⟨τ, hτ⟩ := exists_succAbove_perm (D.gluing e.1) e.1.2
    refine ⟨c, ?_, τ.trans σ, fun k => ?_⟩
    · rwa [hxt, triplePoint_of_nonneg e h]
    · have h1 := hcr k
      have h2 := D.strand_strandBetween_gluing e.1 (e.1.2.succAbove_ne (τ k)).symm
      rw [hτ, D.gluing_apply] at h2
      rwa [h2, hσ] at h1

end FundamentalShadowLink
