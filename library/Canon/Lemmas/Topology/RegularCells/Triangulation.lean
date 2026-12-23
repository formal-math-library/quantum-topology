/-
The triangulation of a space with regular cells by the flags of its cells.
-/
import Canon.Lemmas.Topology.RegularCells.Basic
import Canon.Triangulation.Basic

/-!
# The triangulation by flags

A compact space with finitely many regular cells is triangulated by the flags of its cells: the
vertices are the centres of the cells and the open simplex of a flag lies in the open cell of its
top.  The boundary sphere of a cell has regular cells, those below the cell.

* `Topology.RegularCells.triangulation`: the triangulation, for a numbering of the cells.
* `Topology.RegularCells.coe_symm_triangulation`: its barycentric coordinates.
* `Topology.RegularCells.boundary`: the regular cells of the boundary of a cell.
-/

open Metric Set AbstractSimplicialComplex

noncomputable section

namespace Topology.RegularCells

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} [Fintype C] [DecidableEq C]
  (R : RegularCells X C)

omit [T2Space X] [DecidableEq C] in
/-- The flags of the cells in a numbering form a simplicial complex. -/
def flagComplex {n : ℕ} (e : C ≃ Fin n) : AbstractSimplicialComplex (Fin n) where
  faces := {s | R.IsFlag (s.map e.symm.toEmbedding)}
  isRelLowerSet_faces s hs := ⟨Finset.map_nonempty.1 hs.1,
    fun t hts ht => hs.mono (Finset.map_subset_map.2 hts) ht.map⟩
  singleton_mem v := ⟨by simp, fun a ha b hb hne => by simp_all⟩

/-- The coordinates in a numbering lie in the realisation. -/
theorem bary_mem_stdRealization {n : ℕ} (e : C ≃ Fin n) (x : X) :
    (fun i => R.bary x (e.symm i)) ∈ (R.flagComplex e).stdRealization := by
  refine mem_iUnion₂.2 ⟨Finset.univ.filter fun i => R.bary x (e.symm i) ≠ 0, ⟨?_, ?_⟩,
    ⟨fun i => (R.bary_nonneg_pos x).1 _, ?_⟩, fun i hi => by simpa using hi⟩
  · refine Finset.map_nonempty.2 ⟨e (R.carrier x), ?_⟩
    simpa using (R.bary_nonneg_pos x).2.ne'
  · intro a ha b hb hne
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_symm, Equiv.symm_apply_apply] at ha hb
    exact (R.bary_flag x).2 a b ha hb hne
  · exact (Equiv.sum_comp e.symm (R.bary x)).trans (R.sum_bary x)

variable [CompactSpace X]

/-- The coordinates identify the space with the realisation of the complex of flags. -/
def baryHomeomorph {n : ℕ} (e : C ≃ Fin n) : X ≃ₜ (R.flagComplex e).stdRealization :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x => ⟨fun i => R.bary x (e.symm i), R.bary_mem_stdRealization e x⟩)
      ⟨fun x y h => R.injective_bary (funext fun a => by
          simpa using congrFun (congrArg Subtype.val h) (e a)),
        fun ⟨w, hw⟩ => by
          obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
          obtain ⟨x, hx⟩ := R.exists_bary_eq hs (w := fun a => w (e a))
            (fun a => hws.1.1 _) ((Equiv.sum_comp e w).trans hws.1.2)
            (fun a ha => hws.2 _ fun h => ha (by simpa using h))
          exact ⟨x, Subtype.ext (funext fun i => by simp [hx])⟩⟩)
    ((continuous_pi fun i => (continuous_apply _).comp R.continuous_bary).subtype_mk _)

/-- The triangulation of the space by the flags of its cells. -/
def triangulation {n : ℕ} (e : C ≃ Fin n) : TriangulationB X :=
  TriangulationB.ofHomeomorph (R.flagComplex e) (R.baryHomeomorph e).symm

/-- The barycentric coordinates of the triangulation are the coordinates in the flags. -/
theorem coe_symm_triangulation {n : ℕ} (e : C ≃ Fin n) (x : X) :
    Subtype.val ((R.triangulation e).toHomeomorph.symm x) =
      fun i : Fin n => R.bary x (e.symm i) :=
  rfl

open scoped Classical in
/-- The boundary sphere of a cell has regular cells, those below the cell. -/
def boundary (c : C) : RegularCells (R.cell c '' sphere 0 1) {f // R.Below f c} where
  dim f := R.dim f.1
  cell f v := if h : R.cell f.1 v ∈ R.cell c '' sphere 0 1 then ⟨R.cell f.1 v, h⟩ else
    ⟨R.cell f.1 0, f.2 ⟨0, mem_ball_self one_pos, rfl⟩⟩
  continuousOn_cell f := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine ((continuousOn_iff_continuous_domRestrict.1 (R.continuousOn_cell f.1)).subtype_mk
      fun v => f.2.image_closedBall_subset ⟨v, v.2, rfl⟩).congr fun v => ?_
    exact (dif_pos (f.2.image_closedBall_subset ⟨v, v.2, rfl⟩)).symm
  injOn_cell f v hv w hw h := by
    simp only [dif_pos (f.2.image_closedBall_subset ⟨v, hv, rfl⟩),
      dif_pos (f.2.image_closedBall_subset ⟨w, hw, rfl⟩), Subtype.mk.injEq] at h
    exact R.injOn_cell f.1 hv hw h
  existsUnique_open := by
    rintro ⟨x, hx⟩
    have hb := R.exists_below_of_mem_sphere hx
    refine ⟨⟨R.carrier x, hb⟩, ⟨R.coord x, R.coord_mem x, ?_⟩, ?_⟩
    · simp only [R.cell_coord, dif_pos hx]
    · rintro ⟨f, hf⟩ ⟨v, hv, hvx⟩
      simp only [dif_pos (hf.image_closedBall_subset ⟨v, ball_subset_closedBall hv, rfl⟩),
        Subtype.mk.injEq] at hvx
      exact Subtype.ext (R.carrier_eq ⟨v, hv, hvx⟩).symm
  exists_of_mem_sphere f v hv := by
    obtain ⟨g, hg, hgv, hgf⟩ := R.exists_of_mem_sphere f.1 v hv
    have hgc : R.Below g c := Below.trans (f := f.1) hgf f.2
    have hm : ∀ w ∈ closedBall (0 : Fin (R.dim f.1) → ℝ) 1,
        R.cell f.1 w ∈ R.cell c '' sphere 0 1 := fun w hw =>
      f.2.image_closedBall_subset ⟨w, hw, rfl⟩
    refine ⟨⟨g, hgc⟩, hg, ?_, ?_⟩
    · obtain ⟨u, hu, hue⟩ := hgv
      refine ⟨u, hu, ?_⟩
      simp only [dif_pos (hm v (sphere_subset_closedBall hv)), hue]
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hgf ⟨u, hu, rfl⟩
      refine ⟨w, hw, ?_⟩
      simp only [dif_pos (hgc.image_closedBall_subset ⟨u, ball_subset_closedBall hu, rfl⟩), hwe]

omit [Fintype C] [DecidableEq C] [CompactSpace X] in
/-- The boundary map of a cell on the underlying points. -/
theorem coe_boundary_cell {c : C} (f : {f // R.Below f c})
    {v : Fin (R.dim f.1) → ℝ} (hv : v ∈ closedBall (0 : Fin (R.dim f.1) → ℝ) 1) :
    ((R.boundary c).cell f v : X) = R.cell f.1 v := by
  simp only [boundary, dif_pos (f.2.image_closedBall_subset ⟨v, hv, rfl⟩)]

omit [Fintype C] [DecidableEq C] [CompactSpace X] in
/-- The order of the cells of the boundary is the order of the cells. -/
theorem below_boundary_iff {c : C} {f g : {f // R.Below f c}} :
    (R.boundary c).Below f g ↔ R.Below f.1 g.1 := by
  constructor
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, hwe⟩ := h ⟨u, hu, rfl⟩
    refine ⟨w, hw, ?_⟩
    have h1 := congrArg Subtype.val hwe
    rwa [R.coe_boundary_cell g (sphere_subset_closedBall hw),
      R.coe_boundary_cell f (ball_subset_closedBall hu)] at h1
  · rintro h _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hwe⟩ := h ⟨u, hu, rfl⟩
    refine ⟨w, hw, Subtype.ext ?_⟩
    rw [R.coe_boundary_cell g (sphere_subset_closedBall hw),
      R.coe_boundary_cell f (ball_subset_closedBall hu), hwe]

end Topology.RegularCells
