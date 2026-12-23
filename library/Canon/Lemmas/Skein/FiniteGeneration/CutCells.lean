/-
The cells of a cut system of a surface: their radial contraction, and the edges near their inner
points.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutGood

/-!
# The cells of a cut system and the edges near their inner points

Let `P` be a piece of a cut system of a surface `F` (`Skein.CutPiece`).  Every cell is the image
of a plane chart, so that it is contracted onto its centre by the maps
`P.cell j p ↦ P.cell j (r • p)`; these maps, for all cells at once, are
`Skein.CutPiece.cellRetract`.  A connected set covered by the cells lies in one cell.

For a cut system, the edges are closed in the interior of the surface and meet only in end
points.  Hence near a segment of inner points of an edge the union of the edges is the axis of
the chart around this edge.

## Main definitions

* `Skein.CutPiece.cells`: the union of the cells.
* `Skein.CutPiece.cellRetract`: the radial contractions of the cells.

## Main results

* `Skein.CutPiece.contMDiffOn_cellRetract`: the contractions are smooth on the cells.
* `Skein.CutPiece.exists_subset_range_cell`: a connected set covered by the cells lies in one
  cell.
* `Skein.CutSystem.exists_pos_forall_mem_graph_iff`: the graph near a segment of inner points of
  an edge.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The inner parameters of an edge form the open interval `(-1, 1)`, or the open half-line
`(-1, ∞)` for a ray. -/
theorem edgeDom_diff_edgeEnds (ray : Bool) :
    edgeDom ray \ edgeEnds ray = bif ray then Ioi (-1) else Ioo (-1) 1 := by
  cases ray
  · ext x
    simp only [edgeDom_false, edgeEnds_false, mem_sdiff, mem_Icc, mem_insert_iff,
      mem_singleton_iff, not_or, cond_false, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨lt_of_le_of_ne h1 (Ne.symm h3), lt_of_le_of_ne h2 h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.le, h2.le⟩, h1.ne', h2.ne⟩
  · ext x
    simp only [edgeDom_true, edgeEnds_true, mem_sdiff, mem_Ici, mem_singleton_iff, cond_true,
      mem_Ioi]
    constructor
    · rintro ⟨h1, h3⟩
      exact lt_of_le_of_ne h1 (Ne.symm h3)
    · intro h1
      exact ⟨h1.le, h1.ne'⟩

/-- The inner parameters of an edge form an open set. -/
theorem isOpen_edgeDom_diff_edgeEnds (ray : Bool) : IsOpen (edgeDom ray \ edgeEnds ray) := by
  rw [edgeDom_diff_edgeEnds]
  cases ray
  · exact isOpen_Ioo
  · exact isOpen_Ioi

/-- A segment between two inner parameters of an edge consists of inner parameters. -/
theorem uIcc_subset_edgeDom_diff_edgeEnds {ray : Bool} {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ edgeDom ray \ edgeEnds ray) (h₂ : x₂ ∈ edgeDom ray \ edgeEnds ray) :
    uIcc x₁ x₂ ⊆ edgeDom ray \ edgeEnds ray := by
  rw [edgeDom_diff_edgeEnds] at h₁ h₂ ⊢
  cases ray
  · exact (ordConnected_Ioo (a := (-1 : ℝ)) (b := 1)).uIcc_subset h₁ h₂
  · exact (ordConnected_Ioi (a := (-1 : ℝ))).uIcc_subset h₁ h₂

namespace CutPiece

variable (P : CutPiece I F)

/-- The union of the cells of a piece. -/
def cells : Set F :=
  ⋃ j, range (P.cell j)

/-- The union of the cells is open. -/
theorem isOpen_cells : IsOpen P.cells :=
  isOpen_iUnion fun j => (P.isPlaneChart_cell j).isOpen_range

/-- The points of the cells are interior points of the surface. -/
theorem isInteriorPoint_of_mem_cells {q : F} (hq : q ∈ P.cells) : I.IsInteriorPoint q := by
  obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hq
  exact (P.isPlaneChart_cell j).isInteriorPoint p

/-- The cells are disjoint from the edges. -/
theorem disjoint_cells_edgeSet (a : P.Edge) : Disjoint P.cells (P.edgeSet a) :=
  disjoint_iUnion_left.2 fun j => P.disjoint_cell_edge j a

/-- A point lies in at most one cell. -/
theorem eq_of_mem_range_cell {i j : P.Cell} {q : F} (hi : q ∈ range (P.cell i))
    (hj : q ∈ range (P.cell j)) : i = j := by
  by_contra hij
  exact disjoint_left.1 (P.disjoint_cell i j hij) hi hj

open Classical in
/-- The **radial contractions of the cells**: the map `cellRetract r` takes the point with
coordinates `p` in a cell to the point with coordinates `r • p` in the same cell, and fixes the
points outside the cells. -/
def cellRetract (r : ℝ) (q : F) : F :=
  if h : ∃ j, q ∈ range (P.cell j) then
    P.cell h.choose (r • planeCoord (P.cell h.choose) q)
  else q

/-- The contraction of a cell in the coordinates of the cell. -/
theorem cellRetract_apply (r : ℝ) (j : P.Cell) (p : ℝ × ℝ) :
    P.cellRetract r (P.cell j p) = P.cell j (r • p) := by
  have h : ∃ i, P.cell j p ∈ range (P.cell i) := ⟨j, mem_range_self p⟩
  have hj : h.choose = j := P.eq_of_mem_range_cell h.choose_spec (mem_range_self p)
  rw [cellRetract, dif_pos h, hj, (P.isPlaneChart_cell j).planeCoord_apply]

/-- The contraction with factor `1` is the identity. -/
theorem cellRetract_one (q : F) : P.cellRetract 1 q = q := by
  by_cases h : ∃ j, q ∈ range (P.cell j)
  · obtain ⟨j, p, rfl⟩ := h
    rw [cellRetract_apply, one_smul]
  · rw [cellRetract, dif_neg h]

/-- The contractions map the cells into the cells. -/
theorem cellRetract_mem_cells (r : ℝ) {q : F} (hq : q ∈ P.cells) : P.cellRetract r q ∈ P.cells := by
  obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hq
  rw [cellRetract_apply]
  exact mem_iUnion.2 ⟨j, mem_range_self _⟩

/-- The contraction with factor `0` takes two points of one cell to the same point. -/
theorem cellRetract_zero_eq {j : P.Cell} {q q' : F} (hq : q ∈ range (P.cell j))
    (hq' : q' ∈ range (P.cell j)) : P.cellRetract 0 q = P.cellRetract 0 q' := by
  obtain ⟨p, rfl⟩ := hq
  obtain ⟨p', rfl⟩ := hq'
  rw [cellRetract_apply, cellRetract_apply, zero_smul, zero_smul]

/-- The contractions of the cells are smooth, jointly in the factor and the point, on the
cells. -/
theorem contMDiffOn_cellRetract :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => P.cellRetract p.1 p.2)
      (univ ×ˢ P.cells) := by
  rintro ⟨r₀, q₀⟩ ⟨-, hq₀⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq₀
  have hε := P.isPlaneChart_cell j
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × F => p.1 • planeCoord (P.cell j) p.2) (r₀, q₀) :=
    contMDiffAt_fst.smul ((hε.contMDiffAt_planeCoord hj).comp (r₀, q₀) contMDiffAt_snd)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × F => P.cell j (p.1 • planeCoord (P.cell j) p.2)) (r₀, q₀) :=
    hε.contMDiff.contMDiffAt.comp (r₀, q₀) h1
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ range (P.cell j)) := isOpen_univ.prod hε.isOpen_range
  filter_upwards [hopen.mem_nhds ⟨mem_univ r₀, hj⟩] with p hp
  obtain ⟨z, hz⟩ := hp.2
  rw [← hz, cellRetract_apply, hε.planeCoord_apply]

/-- **A connected set covered by the cells lies in one cell.** -/
theorem exists_subset_range_cell {s : Set F} (hs : IsPreconnected s) (hne : s.Nonempty)
    (hsub : s ⊆ P.cells) : ∃ j, s ⊆ range (P.cell j) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨j, hs.subset_left_of_subset_union (P.isPlaneChart_cell j).isOpen_range
    (v := ⋃ i, ⋃ (_ : i ≠ j), range (P.cell i))
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => (P.isPlaneChart_cell i).isOpen_range) ?_
    (fun y hy => ?_) ⟨x, hx, hj⟩⟩
  · exact disjoint_iUnion₂_right.2 fun i hi => P.disjoint_cell j i (Ne.symm hi)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy)
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩)

end CutPiece

namespace CutSystem

variable (cs : CutSystem I F)

/-- The cells of a cut system are disjoint from its graph. -/
theorem disjoint_cells_graph : Disjoint cs.cells cs.graph :=
  disjoint_iUnion_right.2 fun a => cs.disjoint_cells_edgeSet a

/-- An interior point of the surface off the graph of a cut system lies in a cell. -/
theorem mem_cells_of_notMem_graph {q : F} (hq : I.IsInteriorPoint q) (hqG : q ∉ cs.graph) :
    q ∈ cs.cells := by
  have h : q ∈ cs.carrier := by
    rw [cs.carrier_eq]
    exact hq
  exact h.resolve_right hqG

/-- An inner point of an edge of a cut system is not in the closure of another edge. -/
theorem notMem_closure_edgeSet {a b : cs.Edge} (hab : a ≠ b) {x : ℝ}
    (hx : x ∈ cs.dom a \ edgeEnds (cs.ray a)) :
    cs.edge a (x, 0) ∉ closure (cs.edgeSet b) := by
  intro hmem
  rcases cs.closure_edgeSet_subset b hmem with h | h
  · obtain ⟨x', hx', heq⟩ := cs.mem_edgeSet_iff.1 h
    exact hx.2 (cs.mem_edgeEnds_of_edge_eq a b hab x hx.1 x' hx' heq.symm).1
  · rw [← ModelWithCorners.compl_interior] at h
    exact h ((cs.isPlaneChart_edge a).isInteriorPoint _)

/-- **The graph near inner points of an edge.**  Near a segment of inner points of an edge of a
cut system, the graph is the axis of the chart around the edge: there is `ρ > 0` such that for
every `x` between the inner parameters `x₁` and `x₂` and all `x'`, `y` with `|x' - x| < ρ` and
`|y| < ρ`, the point with coordinates `(x', y)` lies on the graph exactly when `y = 0`. -/
theorem exists_pos_forall_mem_graph_iff (a : cs.Edge) {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ cs.dom a \ edgeEnds (cs.ray a)) (h₂ : x₂ ∈ cs.dom a \ edgeEnds (cs.ray a)) :
    ∃ ρ > 0, ∀ x ∈ uIcc x₁ x₂, ∀ x' y : ℝ, |x' - x| < ρ → |y| < ρ →
      (cs.edge a (x', y) ∈ cs.graph ↔ y = 0) := by
  have hcont : Continuous (cs.edge a) := (cs.isPlaneChart_edge a).contMDiff.continuous
  -- the open set of the plane on which the graph is the axis
  set O : Set (ℝ × ℝ) := (Prod.fst ⁻¹' (cs.dom a \ edgeEnds (cs.ray a))) ∩
    ⋂ b, ⋂ (_ : a ≠ b), cs.edge a ⁻¹' (closure (cs.edgeSet b))ᶜ with hO
  have hOopen : IsOpen O :=
    ((isOpen_edgeDom_diff_edgeEnds _).preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        isClosed_closure.isOpen_compl.preimage hcont)
  have hsub : uIcc x₁ x₂ ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy
    subst hy
    have hx' : x ∈ cs.dom a \ edgeEnds (cs.ray a) := uIcc_subset_edgeDom_diff_edgeEnds h₁ h₂ hx
    exact ⟨hx', mem_iInter₂.2 fun b hab => cs.notMem_closure_edgeSet hab hx'⟩
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_uIcc.prod isCompact_singleton).exists_thickening_subset_open hOopen hsub
  refine ⟨ρ, hρ, fun x hx x' y hx' hy => ?_⟩
  have hmem : (x', y) ∈ O := by
    refine hthick (Metric.mem_thickening_iff.2 ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hx' hy
  constructor
  · intro hG
    obtain ⟨b, hb⟩ := cs.mem_graph_iff.1 hG
    by_cases hab : a = b
    · subst hab
      obtain ⟨x'', -, heq⟩ := cs.mem_edgeSet_iff.1 hb
      exact (congrArg Prod.snd ((cs.isPlaneChart_edge a).injective heq)).symm
    · exact absurd (subset_closure hb) (mem_iInter₂.1 hmem.2 b hab)
  · rintro rfl
    exact cs.mem_graph_iff.2 ⟨a, cs.mem_edgeSet_iff.2 ⟨x', hmem.1.1, rfl⟩⟩

end CutSystem

end Skein
