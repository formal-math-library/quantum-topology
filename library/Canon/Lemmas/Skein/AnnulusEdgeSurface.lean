/-
Marked surfaces with boundary edges on the closed annulus.
-/
import Canon.Skein.BoundaryEdgeSurface
import Canon.Lemmas.Skein.AnnulusBoundaryCharts

/-!
# Marked surfaces on the closed annulus

The closed annulus `circle × [0, 1]` with its standard orientation and with arcs of the boundary
circle `circle × {0}` as boundary edges, each parametrised by increasing angle, is a marked
surface in the sense of `Skein.BoundaryEdgeSurface`.

## Main statements

* `Surface.CutExamples.nonempty_boundaryEdgeSurface_annulusEdge`: the annulus with one boundary
  edge.
* `Surface.CutExamples.nonempty_boundaryEdgeSurface_annulusEdge_pair`: the annulus with two
  boundary edges on one boundary circle.
* `Surface.CutExamples.exists_annulusPt_eq_param`: in a marked surface on the annulus whose
  boundary edges are arcs of the boundary circle `circle × {0}`, the parametrisations of the
  edges take their values on this circle.
-/

open Set Skein
open scoped Manifold ContDiff

namespace Surface.CutExamples

/-- The closed annulus with the arc `annulusEdge t₀ t₁`, `t₀ < t₁ ≤ t₀ + 1`, as its only
boundary edge is a marked surface. -/
theorem nonempty_boundaryEdgeSurface_annulusEdge {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    Nonempty (BoundaryEdgeSurface Annulus {annulusEdge t₀ t₁}) :=
  ⟨⟨annulusOrientation, finite_singleton _, fun _ => annulusEdgeParam t₀ t₁,
    fun a => (range_annulusEdgeParam h).trans a.2.symm,
    fun _ => exists_isOrientedHalfDisc_annulusEdgeParam h h1, pairwiseDisjoint_singleton _ _⟩⟩

/-- The arcs `annulusEdge 0 1` and `annulusEdge 2 3` of the boundary circle are disjoint. -/
theorem disjoint_annulusEdge_zero_two : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
  disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)

/-- The arcs `annulusEdge 0 1` and `annulusEdge 2 3` of the boundary circle are different. -/
theorem annulusEdge_zero_ne_two : annulusEdge 0 1 ≠ annulusEdge 2 3 := by
  intro he
  have hd := disjoint_annulusEdge_zero_two
  rw [← he, disjoint_self] at hd
  have hm : annulusPt 0 ∈ annulusEdge 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [hd] at hm
  exact hm

/-- The closed annulus with the two arcs `annulusEdge 0 1` and `annulusEdge 2 3` of one boundary
circle as boundary edges is a marked surface. -/
theorem nonempty_boundaryEdgeSurface_annulusEdge_pair :
    Nonempty (BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) := by
  classical
  have hne := annulusEdge_zero_ne_two
  refine ⟨⟨annulusOrientation, (finite_singleton _).insert _,
    fun a => if a.1 = annulusEdge 0 1 then annulusEdgeParam 0 1 else annulusEdgeParam 2 3,
    ?_, ?_, ?_⟩⟩
  · rintro ⟨a, rfl | rfl⟩
    · rw [if_pos rfl]
      exact range_annulusEdgeParam zero_lt_one
    · rw [if_neg hne.symm]
      exact range_annulusEdgeParam (by norm_num)
  · rintro ⟨a, rfl | rfl⟩
    · rw [if_pos rfl]
      exact exists_isOrientedHalfDisc_annulusEdgeParam zero_lt_one (by norm_num)
    · rw [if_neg hne.symm]
      exact exists_isOrientedHalfDisc_annulusEdgeParam (by norm_num) (by norm_num)
  · rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact disjoint_annulusEdge_zero_two
    · exact disjoint_annulusEdge_zero_two.symm
    · exact absurd rfl hab

/-- In a marked surface on the annulus all of whose boundary edges are arcs `annulusEdge t₀ t₁`
of the boundary circle `circle × {0}`, every value of the parametrisation of a boundary edge is
a point `annulusPt u` of this circle. -/
theorem exists_annulusPt_eq_param {A : Set (Set Annulus)}
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, a = annulusEdge t₀ t₁) (M : BoundaryEdgeSurface Annulus A)
    (a : A) (t : unitInterval) : ∃ u : ℝ, annulusPt u = M.param a t := by
  obtain ⟨t₀, t₁, ha⟩ := hA a.1 a.2
  have hm : M.param a t ∈ annulusEdge t₀ t₁ := by
    rw [← ha, ← M.range_param a]
    exact mem_range_self t
  obtain ⟨u, -, hu⟩ := hm
  exact ⟨u, hu⟩

end Surface.CutExamples
