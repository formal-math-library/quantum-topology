/-
The polyhedron of a fundamental shadow link in barycentric coordinates.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Exclusion
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Thickening

/-!
# The cells of the polyhedron

The polyhedron of a fundamental shadow link consists of the points of the truncated tetrahedra whose
least coordinate is attained twice.  Near the centre of a tetrahedron these form the cone over the
edges of the tetrahedron, which is the model of a vertex.

## Main results

* `FundamentalShadowLink.cell`, `cell_eq_cell_iff`: the points and their coordinates.
* `FundamentalShadowLink.mem_nhds_of_cell`: neighbourhoods.
* `FundamentalShadowLink.vertexChart`: the interior of a tetrahedron.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace FundamentalShadowLink

/-- The points of the truncated tetrahedron whose least coordinate is attained twice. -/
def spread : Set (Fin 4 → ℝ) :=
  {p | ((∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1) ∧ ∃ i j, i ≠ j ∧ p i = p j ∧ ∀ k, p i ≤ p k}

/-- The centre of the tetrahedron. -/
theorem centre_mem_spread : (fun _ => 1 / 4) ∈ spread :=
  ⟨⟨fun _ => by norm_num, by norm_num⟩, 0, 1, by decide, rfl, fun _ => le_rfl⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The point of the polyhedron with the coordinates `p` in the tetrahedron over `v`. -/
def cellOf (v : Fin g) (p : spread) : D.polyhedron :=
  ⟨Quot.mk _ (v, ⟨(⟨p, p.2.1⟩, 0), fun i => (abs_zero.trans_le (p.2.1.1 i).1)⟩),
    _, ⟨rfl, p.2.2⟩, rfl⟩

open Classical in
/-- The point of the polyhedron with the coordinates `p` in the tetrahedron over `v`; the centre
unless `p` is in `spread`. -/
def cell (v : Fin g) (p : Fin 4 → ℝ) : D.polyhedron :=
  D.cellOf v (if h : p ∈ spread then ⟨p, h⟩ else ⟨_, centre_mem_spread⟩)

variable {D} {p r : Fin 4 → ℝ} {v w : Fin g}

theorem cell_of_mem (hp : p ∈ spread) : D.cell v p = D.cellOf v ⟨p, hp⟩ := by
  rw [cell, dif_pos hp]

theorem continuous_cellOf : Continuous fun x : Fin g × spread => D.cellOf x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_quot_mk.comp (continuous_fst.prodMk ?_)) _
  refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
  exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _

/-- The points depend continuously on their coordinates. -/
theorem continuousOn_cell : ContinuousOn (D.cell v) spread := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : spread.domRestrict (D.cell v) = fun p => D.cellOf v p := funext fun p => cell_of_mem p.2
  rw [this]
  exact continuous_cellOf.comp (continuous_const.prodMk continuous_id)

/-- Every point of the polyhedron has coordinates. -/
theorem exists_cell (x : D.polyhedron) : ∃ v, ∃ p ∈ spread, D.cell v p = x := by
  obtain ⟨_, ⟨v, ⟨⟨p, t⟩, h⟩⟩, ⟨ht, hp⟩, rfl⟩ := x
  obtain rfl : t = 0 := ht
  exact ⟨v, p.1, ⟨p.2, hp⟩, cell_of_mem ⟨p.2, hp⟩⟩

/-- **Equal points**: their coordinates agree, or they do so after one gluing. -/
theorem cell_eq_cell_iff (hp : p ∈ spread) (hr : r ∈ spread) : D.cell v p = D.cell w r ↔
    (v = w ∧ p = r) ∨ ∃ i, p i = 2 / 3 ∧ (D.partner (v, i)).1 = w ∧
      p ∘ (D.gluing (v, i)).symm = r := by
  rw [cell_of_mem hp, cell_of_mem hr, ← Subtype.val_inj]
  refine D.mk_thick_eq_iff.trans (or_congr ?_ (exists_congr fun i => and_congr Iff.rfl ?_))
  · constructor
    · intro h
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
      exact ⟨rfl, congrArg (fun x : ThickBlock => x.1.1.1) h'⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · constructor
    · intro h
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
      exact ⟨rfl, congrArg (fun x : ThickBlock => x.1.1.1) h'⟩
    · rintro ⟨rfl, rfl⟩
      refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
      simp [acrossFacet, flipHeight]

theorem isClosed_spread : IsClosed spread := by
  have : spread = ((⋂ i, {p | 0 ≤ p i} ∩ {p | p i ≤ 2 / 3}) ∩ {p | ∑ i, p i = 1}) ∩
      ⋃ (i) (j) (_ : i ≠ j), {p | p i = p j} ∩ ⋂ k, {p | p i ≤ p k} := by
    ext p
    simp only [spread, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [this]
  refine ((isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ =>
        (isClosed_eq (continuous_apply i) (continuous_apply j)).inter
          (isClosed_iInter fun k => isClosed_le (continuous_apply i) (continuous_apply k)))

instance : CompactSpace spread :=
  isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset isClosed_spread
      fun _ hp i _ => hp.1.1 i)

theorem surjective_cellOf : Function.Surjective fun x : Fin g × spread => D.cellOf x.1 x.2 := by
  intro x
  obtain ⟨v, p, hp, rfl⟩ := exists_cell x
  exact ⟨(v, ⟨p, hp⟩), (cell_of_mem hp).symm⟩

instance : CompactSpace D.polyhedron :=
  surjective_cellOf.compactSpace continuous_cellOf

/-- **Neighbourhoods** of a point are checked at its coordinates. -/
theorem mem_nhds_of_cell {x : D.polyhedron} {A : Set D.polyhedron}
    (h : ∀ v, ∀ p ∈ spread, D.cell v p = x → ∀ᶠ r in 𝓝[spread] p, D.cell v r ∈ A) : A ∈ 𝓝 x := by
  have hc := (continuous_cellOf (D := D)).isClosedMap.comap_nhds_eq continuous_cellOf x
  have h1 : (fun y : Fin g × spread => D.cellOf y.1 y.2) ⁻¹' A ∈
      comap (fun y : Fin g × spread => D.cellOf y.1 y.2) (𝓝 x) := by
    rw [hc, mem_nhdsSet_iff_forall]
    rintro ⟨v, p⟩ hp
    have h2 := h v p p.2 ((cell_of_mem p.2).trans hp)
    rw [nhdsWithin_eq_map_subtype_coe p.2, eventually_map] at h2
    rw [nhds_prod_eq, nhds_discrete, pure_prod]
    exact h2.mono fun r hr => by rwa [cell_of_mem r.2] at hr
  obtain ⟨B, hB, hBA⟩ := h1
  filter_upwards [hB] with y hy
  obtain ⟨z, rfl⟩ := surjective_cellOf y
  exact hBA hy

/-- The barycentric coordinates of a point of the vertex model. -/
def blockCoord (y : Fin 3 → ℝ) (i : Fin 4) : ℝ := 1 / 4 + vertexForm y i

theorem continuous_blockCoord : Continuous blockCoord :=
  continuous_pi fun i => continuous_const.add (continuous_vertexForm i)

theorem blockCoord_vertexPoint (hp : ∑ i, p i = 1) : blockCoord (vertexPoint p) = p := by
  funext i
  rw [blockCoord, vertexForm_vertexPoint, hp]
  ring

theorem vertexPoint_blockCoord (y : Fin 3 → ℝ) : vertexPoint (blockCoord y) = y := by
  funext i
  fin_cases i <;> simp [vertexPoint, blockCoord, vertexForm] <;> ring

theorem sum_blockCoord (y : Fin 3 → ℝ) : ∑ i, blockCoord y i = 1 := by
  simp [Fin.sum_univ_four, blockCoord, vertexForm]
  ring

theorem blockCoord_mem_spread {y : Fin 3 → ℝ} (hy : y ∈ LocalModel.vertex.carrier)
    (h : ∀ i, 0 ≤ blockCoord y i ∧ blockCoord y i ≤ 2 / 3) : blockCoord y ∈ spread := by
  obtain ⟨h0, i, j, hij, hi, hj⟩ := mem_vertex_iff.1 hy
  simp only [vertexCoord] at h0 hi hj
  refine ⟨⟨h, sum_blockCoord y⟩, i, j, hij, ?_, fun k => ?_⟩
  · simp only [blockCoord]
    linarith
  · simp only [blockCoord]
    linarith [h0 k]

theorem vertexPoint_mem_carrier (hp : p ∈ spread) : vertexPoint p ∈ LocalModel.vertex.carrier := by
  obtain ⟨-, i, j, hij, h, hi⟩ := hp
  have : vertexPoint p = vertexPoint fun k => p k - p i := by
    funext k
    fin_cases k <;> simp [vertexPoint] <;> ring
  rw [this]
  exact vertexPoint_mem
    ⟨fun k => sub_nonneg.2 (hi k), i, j, hij, sub_self _, sub_eq_zero.2 h.symm⟩

/-- **The interior of a tetrahedron**: near its centre the polyhedron is the model of a vertex. -/
theorem exists_vertexChart (v : Fin g) :
    ∃ φ : OpenPartialHomeomorph LocalModel.vertex.carrier D.polyhedron,
      φ.source = {y : LocalModel.vertex.carrier |
        ∀ i, 0 < blockCoord y i ∧ blockCoord y i < 2 / 3} ∧
        ∀ y, φ y = D.cell v (blockCoord y) := by
  set U : Set LocalModel.vertex.carrier := {y | ∀ i, 0 < blockCoord y i ∧ blockCoord y i < 2 / 3}
  have hUs : ∀ y ∈ U, blockCoord y ∈ spread := fun y hy =>
    blockCoord_mem_spread y.2 fun i => ⟨(hy i).1.le, (hy i).2.le⟩
  have hcb : Continuous fun y : LocalModel.vertex.carrier => blockCoord y :=
    continuous_blockCoord.comp continuous_subtype_val
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const ((continuous_apply i).comp hcb)).inter
        (isOpen_lt ((continuous_apply i).comp hcb) continuous_const)
  have hfib : ∀ y ∈ U, ∀ w, ∀ p ∈ spread, D.cell w p = D.cell v (blockCoord y) →
      w = v ∧ p = blockCoord y := by
    intro y hy w p hp h
    rcases (cell_eq_cell_iff hp (hUs y hy)).1 h with h | ⟨i, hi, h1, h2⟩
    · exact h
    · have := (hy (D.gluing (w, i) i)).2
      rw [← h2, Function.comp_apply, Equiv.symm_apply_apply, hi] at this
      exact absurd this (lt_irrefl _)
  have hcont : ContinuousOn (fun y : LocalModel.vertex.carrier => D.cell v (blockCoord y)) U :=
    continuousOn_cell.comp hcb.continuousOn hUs
  have hinj : InjOn (fun y : LocalModel.vertex.carrier => D.cell v (blockCoord y)) U := by
    intro y hy z hz h
    have h1 := (hfib z hz v _ (hUs y hy) h).2
    exact Subtype.ext (by rw [← vertexPoint_blockCoord y, h1, vertexPoint_blockCoord])
  have hopen : ∀ V ⊆ U, IsOpen V →
      IsOpen ((fun y : LocalModel.vertex.carrier => D.cell v (blockCoord y)) '' V) := by
    intro V hVU hV
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine mem_nhds_of_cell fun w p hp h => ?_
    obtain ⟨rfl, rfl⟩ := hfib y (hVU hy) w p hp h
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    have h1 : ∀ᶠ r in 𝓝 (blockCoord y), vertexPoint r ∈ O :=
      continuous_vertexPoint.continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by rw [vertexPoint_blockCoord]; exact hy))
    filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds] with r hr hrO
    exact ⟨⟨_, vertexPoint_mem_carrier hr⟩, hrO, by
      simp only [blockCoord_vertexPoint hr.1.2]⟩
  have : Nonempty LocalModel.vertex.carrier := ⟨vertexZero⟩
  let E := hinj.toPartialEquiv (fun y : LocalModel.vertex.carrier => D.cell v (blockCoord y)) U
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict E hcont ?_ hU, rfl, fun y => rfl⟩
  intro V hV
  have hV' : IsOpen (Subtype.val '' V : Set LocalModel.vertex.carrier) :=
    hU.isOpenMap_subtype_val V hV
  have := hopen _ (by rintro _ ⟨z, -, rfl⟩; exact z.2) hV'
  rw [image_image] at this
  exact this

end FundamentalShadowLink
