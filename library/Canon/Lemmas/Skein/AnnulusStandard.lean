/-
The closed annulus as a marked surface with boundary edges on its two boundary circles, and its
type among the surfaces of finite type.
-/
import Canon.Lemmas.Skein.AnnulusEdgeSurface
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.Punctures
import Canon.Lemmas.Surface.TypeBoundary

/-!
# The closed annulus among the standard marked surfaces

The closed annulus `circle × [0, 1]` is a surface of genus zero with two boundary circles.  Arcs
of its two boundary circles serve as boundary edges of marked surfaces in the sense of
`Skein.BoundaryEdgeSurface`, and each arc lies in the component of the boundary that is its own
circle and not in the other one.

## Main statements

* `Surface.IsOfType.boundaryCount_unique`: the number of boundary circles of a compact surface
  is determined by the surface.
* `Surface.IsOfType.eq_zero_of_compactSpace`: a compact surface has no puncture.
* `Surface.CutExamples.isOfType_closedAnnulus`: the closed annulus has type `(0, 2, 0)`.
* `Surface.CutExamples.nonempty_boundaryEdgeSurface_annulus_of_forall`: finitely many pairwise
  disjoint short arcs of the two boundary circles are the boundary edges of a marked surface.
* `Surface.CutExamples.annulusEdge_subset_connectedComponentIn` and its companions: which
  component of the boundary contains a given arc.
-/

open Set Skein
open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g g' n n' p : ℕ}

/-- **The number of boundary circles is well defined.**  A space that is a compact surface with
`n` boundary circles and also one with `n'` boundary circles has `n = n'`. -/
theorem IsOfType.boundaryCount_unique (h : IsOfType S g n 0) (h' : IsOfType S g' n' 0) :
    n = n' := by
  obtain rfl : g = g' := h.genus_unique h'
  obtain ⟨-, hpos, -⟩ := h.finrank_H1
  obtain ⟨-, hpos', -⟩ := h'.finrank_H1
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, eq_comm]
    exact h'.topManifold_boundary_eq_empty_iff.1 (h.topManifold_boundary_eq_empty_iff.2 hn)
  · rcases Nat.eq_zero_or_pos n' with hn' | hn'
    · rw [hn']
      exact h.topManifold_boundary_eq_empty_iff.1 (h'.topManifold_boundary_eq_empty_iff.2 hn')
    · have h1 := hpos hn
      have h2 := hpos' hn'
      omega

/-- **A compact surface has no puncture.**  Near a puncture the surface has points, since the
standard closed surface has no isolated point, and they have no limit in the surface. -/
theorem IsOfType.eq_zero_of_compactSpace [CompactSpace S] (h : IsOfType S g n p) : p = 0 := by
  by_contra hp
  obtain ⟨D, P, hD, -, hDP, hcard, ⟨e⟩⟩ := h
  have hne : (P : Set (standard g)).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero hp
  have hM : ∀ x : standard g, ¬ IsOpen ({x} : Set (standard g)) := fun x hx => by
    obtain ⟨y, hy, hyx⟩ :=
      IsPlanarAt.exists_mem_ne (StandardModel.exists_chart g x) (hx.mem_nhds rfl)
    exact hyx hy
  have hc : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ :=
    e.compactSpace
  exact not_isCompact_compl_discs_union hM D (fun j => (hD j).continuous) P.finite_toSet hne hDP
    (isCompact_iff_compactSpace.2 hc)

namespace CutExamples

/-- The closed annulus `circle × [0, 1]` is a surface of genus zero with two boundary circles. -/
theorem isOfType_closedAnnulus : IsOfType Annulus 0 2 0 :=
  isOfType_cylinder.of_homeomorph
    (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _)

/-! ### Arcs of the two boundary circles as boundary edges -/

/-- An arc of the circle `circle × {0}` is not an arc of the circle `circle × {1}`. -/
theorem annulusEdge_ne_annulusTopEdge {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (t₂ t₃ : ℝ) :
    annulusEdge t₀ t₁ ≠ annulusTopEdge t₂ t₃ := by
  intro he
  have hm : annulusPt t₀ ∈ annulusTopEdge t₂ t₃ := he ▸ ⟨t₀, ⟨le_rfl, h⟩, rfl⟩
  obtain ⟨s, -, hs⟩ := hm
  exact annulusTopPt_ne_annulusPt s t₀ hs

/-- Finitely many pairwise disjoint arcs of the two boundary circles of the closed annulus, each
shorter than one radian, are the boundary edges of a marked surface. -/
theorem nonempty_boundaryEdgeSurface_annulus_of_forall {A : Set (Set Annulus)} (hfin : A.Finite)
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧
      (a = annulusEdge t₀ t₁ ∨ a = annulusTopEdge t₀ t₁))
    (hdis : A.PairwiseDisjoint id) : Nonempty (BoundaryEdgeSurface Annulus A) := by
  have key : ∀ a : A, ∃ φ : unitInterval → Annulus, range φ = a ∧
      ∃ ψ : EuclideanHalfSpace 2 → Annulus, IsOrientedHalfDisc annulusOrientation ψ ∧
        ∀ t : unitInterval, φ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
    rintro ⟨a, ha⟩
    obtain ⟨t₀, t₁, hlt, hle, h | h⟩ := hA a ha
    · exact ⟨annulusEdgeParam t₀ t₁, (range_annulusEdgeParam hlt).trans h.symm,
        exists_isOrientedHalfDisc_annulusEdgeParam hlt hle⟩
    · exact ⟨annulusTopEdgeParam t₀ t₁, (range_annulusTopEdgeParam hlt).trans h.symm,
        exists_isOrientedHalfDisc_annulusTopEdgeParam hlt hle⟩
  choose φ hφ hψ using key
  exact ⟨⟨annulusOrientation, hfin, φ, hφ, hψ, hdis⟩⟩

/-- The closed annulus with one boundary edge on each of its two boundary circles is a marked
surface. -/
theorem nonempty_boundaryEdgeSurface_annulus_both :
    Nonempty (BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusTopEdge 0 1}) := by
  refine nonempty_boundaryEdgeSurface_annulus_of_forall ((finite_singleton _).insert _) ?_ ?_
  · rintro a (rfl | rfl)
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inl rfl⟩
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inr rfl⟩
  · have hd := disjoint_annulusEdge_annulusTopEdge 0 1 0 1
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact hd
    · exact hd.symm
    · exact absurd rfl hab

/-- The closed annulus with two boundary edges on one boundary circle and one boundary edge on
the other is a marked surface. -/
theorem nonempty_boundaryEdgeSurface_annulus_three :
    Nonempty (BoundaryEdgeSurface Annulus
      {annulusEdge 0 1, annulusEdge 2 3, annulusTopEdge 0 1}) := by
  refine nonempty_boundaryEdgeSurface_annulus_of_forall
    (((finite_singleton _).insert _).insert _) ?_ ?_
  · rintro a (rfl | rfl | rfl)
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inl rfl⟩
    · exact ⟨2, 3, by norm_num, by norm_num, Or.inl rfl⟩
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inr rfl⟩
  · have h1 := disjoint_annulusEdge_zero_two
    have h2 := disjoint_annulusEdge_annulusTopEdge 0 1 0 1
    have h3 := disjoint_annulusEdge_annulusTopEdge 2 3 0 1
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
    · exact absurd rfl hab
    · exact h1
    · exact h2
    · exact h1.symm
    · exact absurd rfl hab
    · exact h3
    · exact h2.symm
    · exact h3.symm
    · exact absurd rfl hab

/-! ### The component of the boundary that contains an arc -/

/-- An arc of the circle `circle × {0}` lies in the component of the boundary of the annulus
through any point of this circle. -/
theorem annulusEdge_subset_connectedComponentIn (t₀ t₁ u : ℝ) :
    annulusEdge t₀ t₁ ⊆ connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusPt u) := by
  rw [connectedComponentIn_boundary_annulusPt]
  exact image_subset_range _ _

/-- An arc of the circle `circle × {1}` lies in the component of the boundary of the annulus
through any point of this circle. -/
theorem annulusTopEdge_subset_connectedComponentIn (t₀ t₁ u : ℝ) :
    annulusTopEdge t₀ t₁ ⊆
      connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusTopPt u) := by
  rw [connectedComponentIn_boundary_annulusTopPt]
  exact image_subset_range _ _

/-- An arc of the circle `circle × {0}` does not lie in the component of the boundary of the
annulus through a point of the circle `circle × {1}`. -/
theorem not_annulusEdge_subset_connectedComponentIn {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (u : ℝ) :
    ¬ annulusEdge t₀ t₁ ⊆
      connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusTopPt u) := by
  intro hs
  rw [connectedComponentIn_boundary_annulusTopPt] at hs
  obtain ⟨s, hs'⟩ := hs ⟨t₀, ⟨le_rfl, h⟩, rfl⟩
  exact annulusTopPt_ne_annulusPt s t₀ hs'

/-- An arc of the circle `circle × {1}` does not lie in the component of the boundary of the
annulus through a point of the circle `circle × {0}`. -/
theorem not_annulusTopEdge_subset_connectedComponentIn {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (u : ℝ) :
    ¬ annulusTopEdge t₀ t₁ ⊆
      connectedComponentIn ((𝓡∂ 2).boundary Annulus) (annulusPt u) := by
  intro hs
  rw [connectedComponentIn_boundary_annulusPt] at hs
  obtain ⟨s, hs'⟩ := hs ⟨t₀, ⟨le_rfl, h⟩, rfl⟩
  exact annulusTopPt_ne_annulusPt t₀ s hs'.symm

end CutExamples

end Surface
