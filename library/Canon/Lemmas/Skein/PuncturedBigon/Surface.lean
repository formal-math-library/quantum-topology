/-
The standard punctured bigon on the closed annulus: the marked surface, its boundary punctures
and the boundary edges next to each of them.
-/
import Canon.Lemmas.Skein.AnnulusArcComponents
import Canon.Lemmas.Skein.AnnulusEdgeSurface
import Canon.Skein.BoundaryEdgeSurface.Punctures

/-!
# The standard punctured bigon

The closed annulus `circle × [0, 1]` with its standard orientation and the two arcs of the
boundary circle `circle × {0}` with the angles in `[0, 1]` and in `[2, 3]`, each parametrised by
increasing angle at unit speed, is a marked surface.  Its two boundary punctures are the open
arcs of this circle with the angles in `(1, 2)` and in `(3, 2 π)`.  Along the oriented boundary
the first of them goes from the end of the first boundary edge to the beginning of the second
one, and the second of them goes from the end of the second boundary edge to the beginning of
the first one.

## Main definitions

* `Skein.PuncturedBigonModel.surface`: the marked surface.
* `Skein.PuncturedBigonModel.edgeL`, `Skein.PuncturedBigonModel.edgeR`: its two boundary edges.

## Main statements

* `Skein.PuncturedBigonModel.boundary_surface`: its boundary punctures.
* `Skein.PuncturedBigonModel.corner_cases`: the boundary edges before and after each boundary
  puncture.
-/

open Set Real unitInterval Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PuncturedBigonModel

open BoundaryEdgeSurface

/-- The set of the two arcs of the circle `circle × {0}` with the angles in `[0, 1]` and in
`[2, 3]`. -/
abbrev edges : Set (Set Annulus) :=
  {annulusEdge 0 1, annulusEdge 2 3}

/-- The arc with the angles in `[0, 1]`, as one of the two arcs. -/
def edgeL : edges :=
  ⟨annulusEdge 0 1, mem_insert _ _⟩

/-- The arc with the angles in `[2, 3]`, as one of the two arcs. -/
def edgeR : edges :=
  ⟨annulusEdge 2 3, mem_insert_of_mem _ rfl⟩

open Classical in
/-- The standard punctured bigon: the closed annulus with its standard orientation and with the
two arcs of the circle `circle × {0}` with the angles in `[0, 1]` and in `[2, 3]` as boundary
edges, each parametrised by increasing angle at unit speed. -/
def surface : BoundaryEdgeSurface Annulus edges where
  orientation := annulusOrientation
  finite := (finite_singleton _).insert _
  param a := if a.1 = annulusEdge 0 1 then annulusEdgeParam 0 1 else annulusEdgeParam 2 3
  range_param := by
    rintro ⟨a, rfl | rfl⟩
    · rw [if_pos rfl]
      exact range_annulusEdgeParam zero_lt_one
    · rw [if_neg annulusEdge_zero_ne_two.symm]
      exact range_annulusEdgeParam (by norm_num)
  isOrientedEmbedding_param := by
    rintro ⟨a, rfl | rfl⟩
    · rw [if_pos rfl]
      exact exists_isOrientedHalfDisc_annulusEdgeParam zero_lt_one (by norm_num)
    · rw [if_neg annulusEdge_zero_ne_two.symm]
      exact exists_isOrientedHalfDisc_annulusEdgeParam (by norm_num) (by norm_num)
  pairwiseDisjoint := by
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact disjoint_annulusEdge_zero_two
    · exact disjoint_annulusEdge_zero_two.symm
    · exact absurd rfl hab

/-- The two arcs are different. -/
theorem edgeL_ne_edgeR : edgeL ≠ edgeR := fun h =>
  annulusEdge_zero_ne_two (congrArg Subtype.val h)

/-- There are no other boundary edges than the two arcs. -/
theorem eq_edgeL_or_edgeR (a : edges) : a = edgeL ∨ a = edgeR := by
  obtain ⟨a, rfl | rfl⟩ := a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The parametrisation of the first boundary edge: the point at the time `t` has the
angle `t`. -/
theorem param_edgeL (t : I) : surface.param edgeL t = annulusPt t := by
  have h : surface.param edgeL = annulusEdgeParam 0 1 := if_pos rfl
  rw [h, annulusEdgeParam]
  congr 1
  ring

/-- The parametrisation of the second boundary edge: the point at the time `t` has the angle
`2 + t`. -/
theorem param_edgeR (t : I) : surface.param edgeR t = annulusPt (2 + t) := by
  have h : surface.param edgeR = annulusEdgeParam 2 3 := if_neg annulusEdge_zero_ne_two.symm
  rw [h, annulusEdgeParam]
  congr 1
  ring

/-- The first boundary edge starts at the angle `0`. -/
theorem param_edgeL_zero : surface.param edgeL 0 = annulusPt 0 := by
  rw [param_edgeL, Icc.coe_zero]

/-- The first boundary edge ends at the angle `1`. -/
theorem param_edgeL_one : surface.param edgeL 1 = annulusPt 1 := by
  rw [param_edgeL, Icc.coe_one]

/-- The second boundary edge starts at the angle `2`. -/
theorem param_edgeR_zero : surface.param edgeR 0 = annulusPt 2 := by
  rw [param_edgeR, Icc.coe_zero, add_zero]

/-- The second boundary edge ends at the angle `3`. -/
theorem param_edgeR_one : surface.param edgeR 1 = annulusPt 3 := by
  rw [param_edgeR, Icc.coe_one]
  norm_num

/-- The punctures of a marked surface on the annulus with the two arcs as boundary edges: the
circle `circle × {1}` and the two open arcs of the circle `circle × {0}` between the edges. -/
theorem all_eq (M : BoundaryEdgeSurface Annulus edges) : punctureSets.all M =
    {range annulusTopPt, annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)} := by
  have h : punctureSets.edgeComplement M =
      (𝓡∂ 2).boundary Annulus \ (annulusEdge 0 1 ∪ annulusEdge 2 3) := by
    rw [punctureSets.edgeComplement, M.iUnion_range_param, sUnion_pair]
  rw [punctureSets.all, h]
  exact setOf_connectedComponentIn_boundary_diff_pair

/-- The boundary punctures of a marked surface on the annulus with the two arcs as boundary
edges: the two open arcs of the circle `circle × {0}` with the angles in `(1, 2)` and in
`(3, 2 π)`. -/
theorem boundary_eq (M : BoundaryEdgeSurface Annulus edges) :
    punctureSets.boundary M = {annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)} := by
  have hpi := Real.pi_gt_three
  ext P
  constructor
  · rintro ⟨hP, hc⟩
    rw [all_eq] at hP
    rcases hP with rfl | rfl | rfl
    · exact (not_nonempty_homeomorph_Ioo_range_annulusTopPt hc).elim
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  · rintro (rfl | rfl)
    · exact ⟨by rw [all_eq]; exact mem_insert_of_mem _ (mem_insert _ _),
        nonempty_homeomorph_image_annulusPt_Ioo (by norm_num) (by linarith)⟩
    · exact ⟨by rw [all_eq]; exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl),
        nonempty_homeomorph_image_annulusPt_Ioo (by linarith) (by linarith)⟩

/-- The inner punctures of a marked surface on the annulus with the two arcs as boundary edges:
the circle `circle × {1}` alone. -/
theorem inner_eq (M : BoundaryEdgeSurface Annulus edges) :
    punctureSets.inner M = {range annulusTopPt} := by
  have hpi := Real.pi_gt_three
  ext P
  constructor
  · rintro ⟨hP, hc⟩
    rw [all_eq] at hP
    rcases hP with rfl | rfl | rfl
    · rfl
    · exact (not_nonempty_homeomorph_circle_image_annulusPt_Ioo (by norm_num)
        (by linarith) hc).elim
    · exact (not_nonempty_homeomorph_circle_image_annulusPt_Ioo (by linarith)
        (by linarith) hc).elim
  · rintro rfl
    exact ⟨by rw [all_eq]; exact mem_insert _ _, nonempty_homeomorph_range_annulusTopPt⟩

/-- A point of the circle `circle × {0}` at an angle `s` lies in the closed arc with the angles
in `[a, b]` only if `s` lies in `[a, b]`, as soon as `s` is less than `2 π` away from these
angles. -/
theorem mem_Icc_of_annulusPt_mem {a b s : ℝ} (h : annulusPt s ∈ annulusPt '' Icc a b)
    (h1 : b - 2 * π < s) (h2 : s < a + 2 * π) : s ∈ Icc a b := by
  obtain ⟨t, ht, e⟩ := h
  have := eq_of_annulusPt_eq e (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rwa [← this]

/-- The boundary edges next to a boundary puncture of the standard punctured bigon.  If the
last point of the boundary edge `b` and the first point of the boundary edge `a` lie in the
closure of the boundary puncture `P`, then either `P` is the open arc with the angles in
`(1, 2)`, `b` is the first edge and `a` the second one, or `P` is the open arc with the angles
in `(3, 2 π)`, `b` is the second edge and `a` the first one. -/
theorem corner_cases {a b : edges} {P : Set Annulus} (hP : P ∈ punctureSets.boundary surface)
    (hb : surface.param b 1 ∈ closure P) (ha : surface.param a 0 ∈ closure P) :
    (a = edgeR ∧ b = edgeL ∧ P = annulusPt '' Ioo 1 2) ∨
      (a = edgeL ∧ b = edgeR ∧ P = annulusPt '' Ioo 3 (2 * π)) := by
  have hpi := Real.pi_gt_three
  rw [boundary_eq] at hP
  rcases hP with rfl | rfl
  · rw [closure_image_annulusPt_Ioo (by norm_num)] at ha hb
    left
    refine ⟨?_, ?_, rfl⟩
    · rcases eq_edgeL_or_edgeR a with rfl | rfl
      · rw [param_edgeL_zero] at ha
        have := mem_Icc_of_annulusPt_mem ha (by linarith) (by linarith)
        linarith [this.1]
      · rfl
    · rcases eq_edgeL_or_edgeR b with rfl | rfl
      · rfl
      · rw [param_edgeR_one] at hb
        have := mem_Icc_of_annulusPt_mem hb (by linarith) (by linarith)
        linarith [this.2]
  · rw [closure_image_annulusPt_Ioo (by linarith)] at ha hb
    right
    refine ⟨?_, ?_, rfl⟩
    · rcases eq_edgeL_or_edgeR a with rfl | rfl
      · rfl
      · rw [param_edgeR_zero] at ha
        have := mem_Icc_of_annulusPt_mem ha (by linarith) (by linarith)
        linarith [this.1]
    · rcases eq_edgeL_or_edgeR b with rfl | rfl
      · rw [param_edgeL_one] at hb
        have := mem_Icc_of_annulusPt_mem hb (by linarith) (by linarith)
        linarith [this.1]
      · rfl

/-- The last point of the first edge and the first point of the second edge lie in the closure
of the open arc with the angles in `(1, 2)`. -/
theorem param_mem_closure_top : surface.param edgeL 1 ∈ closure (annulusPt '' Ioo 1 2) ∧
    surface.param edgeR 0 ∈ closure (annulusPt '' Ioo 1 2) := by
  rw [closure_image_annulusPt_Ioo (by norm_num), param_edgeL_one, param_edgeR_zero]
  exact ⟨⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩⟩

/-- The last point of the second edge and the first point of the first edge lie in the closure
of the open arc with the angles in `(3, 2 π)`. -/
theorem param_mem_closure_bottom :
    surface.param edgeR 1 ∈ closure (annulusPt '' Ioo 3 (2 * π)) ∧
      surface.param edgeL 0 ∈ closure (annulusPt '' Ioo 3 (2 * π)) := by
  have hpi := Real.pi_gt_three
  rw [closure_image_annulusPt_Ioo (by linarith), param_edgeL_zero, param_edgeR_one]
  exact ⟨⟨3, ⟨le_rfl, by linarith⟩, rfl⟩, ⟨2 * π, ⟨by linarith, le_rfl⟩, annulusPt_two_pi⟩⟩

/-- The union of the second edge, the open arc with the angles in `(1, 2)` and the first edge
is the arc of the circle `circle × {0}` with the angles in `[0, 3]`. -/
theorem union_top : (edgeR : Set Annulus) ∪ annulusPt '' Ioo 1 2 ∪ edgeL =
    annulusPt '' Icc 0 3 := by
  change annulusPt '' Icc 2 3 ∪ annulusPt '' Ioo 1 2 ∪ annulusPt '' Icc 0 1 = _
  rw [← image_union, ← image_union]
  congr 1
  ext x
  simp only [mem_union, mem_Icc, mem_Ioo]
  constructor
  · rintro ((h | h) | h) <;> constructor <;> linarith [h.1, h.2]
  · intro h
    rcases le_or_gt x 1 with h1 | h1
    · exact Or.inr ⟨h.1, h1⟩
    · rcases lt_or_ge x 2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨h2, h.2⟩)

/-- The union of the first edge, the open arc with the angles in `(3, 2 π)` and the second edge
is the arc of the circle `circle × {0}` with the angles in `[2, 2 π + 1]`. -/
theorem union_bottom : (edgeL : Set Annulus) ∪ annulusPt '' Ioo 3 (2 * π) ∪ edgeR =
    annulusPt '' Icc 2 (2 * π + 1) := by
  have hpi := Real.pi_gt_three
  have hL : annulusPt '' Icc 0 1 = annulusPt '' Icc (2 * π) (2 * π + 1) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + 2 * π, ⟨by linarith [hx.1], by linarith [hx.2]⟩, periodic_annulusPt x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - 2 * π, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        (periodic_annulusPt.sub_eq x)⟩
  change annulusPt '' Icc 0 1 ∪ annulusPt '' Ioo 3 (2 * π) ∪ annulusPt '' Icc 2 3 = _
  rw [hL, ← image_union, ← image_union]
  congr 1
  ext x
  simp only [mem_union, mem_Icc, mem_Ioo]
  constructor
  · rintro ((h | h) | h) <;> constructor <;> linarith [h.1, h.2]
  · intro h
    rcases le_or_gt x 3 with h1 | h1
    · exact Or.inr ⟨h.1, h1⟩
    · rcases lt_or_ge x (2 * π) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨h2, h.2⟩)

end Skein.PuncturedBigonModel
