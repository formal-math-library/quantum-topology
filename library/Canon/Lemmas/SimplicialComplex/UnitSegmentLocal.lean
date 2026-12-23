/-
The segment as a simplicial complex: its polyhedron and its local homology.
-/
import Canon.Lemmas.SingularHomology.LocalChart
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The segment: polyhedron and local homology

`Geometry.SimplicialComplex.unitSegment` is the segment `[0, 1]` of the real line as a
simplicial complex with the faces `{0}`, `{1}` and `{0, 1}`.  Its polyhedron is the interval
`[0, 1]` (`Geometry.SimplicialComplex.space_unitSegment`), a `1`-manifold with boundary.  The
local homology `H_i(|K|, |K| ∖ x; ℚ)`, the relative singular homology
`TopCat.relativeSingularHomologyFunctor` of the pair, is computed from the two charts of the
interval:

* at the ends `0` and `1` it vanishes in every degree
  (`Geometry.SimplicialComplex.isZero_relativeSingularHomology_unitSegment_zero`,
  `Geometry.SimplicialComplex.isZero_relativeSingularHomology_unitSegment_one`);
* at a point `x` with `0 < x < 1` it is `ℚ` in degree `1`
  (`Geometry.SimplicialComplex.nonempty_iso_relativeSingularHomology_unitSegment`);
* at every point it vanishes in the degrees other than `1`
  (`Geometry.SimplicialComplex.isZero_relativeSingularHomology_unitSegment_of_ne_one`).
-/

open CategoryTheory Limits

namespace Geometry.SimplicialComplex

/-- The segment `[0, 1]` of the real line as a simplicial complex: its faces are `{0}`, `{1}`
and `{0, 1}`. -/
noncomputable def unitSegment : SimplicialComplex ℝ ℝ :=
  SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (E := ℝ)
    { faces := {s | s.Nonempty ∧ s ⊆ {0, 1}}
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩ }
    ((affineIndependent_of_ne ℝ (zero_ne_one : (0 : ℝ) ≠ 1)).range.mono fun x hx => by
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨s, hs, hxs⟩ := hx
      have := hs.2 hxs
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)

/-- The faces of the segment are the nonempty subsets of `{0, 1}`. -/
theorem mem_faces_unitSegment {s : Finset ℝ} :
    s ∈ unitSegment.faces ↔ s.Nonempty ∧ s ⊆ {0, 1} :=
  Iff.rfl

/-- The segment has finitely many faces. -/
theorem finite_faces_unitSegment : unitSegment.faces.Finite :=
  (Finset.finite_toSet (({0, 1} : Finset ℝ).powerset)).subset fun _ hs =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 (mem_faces_unitSegment.1 hs).2)

/-- The polyhedron of the segment is the interval `[0, 1]`. -/
theorem space_unitSegment : unitSegment.space = Set.Icc 0 1 := by
  ext x
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    refine convexHull_min (fun y hy => ?_) (convex_Icc (0 : ℝ) 1) hx
    have := (mem_faces_unitSegment.1 hs).2 (Finset.mem_coe.1 hy)
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  · intro hx
    refine ⟨{0, 1}, mem_faces_unitSegment.2 ⟨by simp, subset_rfl⟩, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc zero_le_one]
    exact hx

/-- The chart of the segment about its end `0`: on the points `p < 1`, with `p ↦ p` into the
closed half line. -/
noncomputable def unitSegmentLeftChart :
    OpenPartialHomeomorph unitSegment.space (EuclideanHalfSpace 1) :=
  (Homeomorph.setCongr space_unitSegment).toOpenPartialHomeomorph.trans (IccLeftChart 0 1)

/-- The chart of the segment about its end `1`: on the points `p > 0`, with `p ↦ 1 - p` into the
closed half line. -/
noncomputable def unitSegmentRightChart :
    OpenPartialHomeomorph unitSegment.space (EuclideanHalfSpace 1) :=
  (Homeomorph.setCongr space_unitSegment).toOpenPartialHomeomorph.trans (IccRightChart 0 1)

/-- The source of the chart `unitSegmentLeftChart` consists of the points `p < 1` of the segment. -/
theorem mem_source_unitSegmentLeftChart {p : unitSegment.space} :
    p ∈ unitSegmentLeftChart.source ↔ (p : ℝ) < 1 := by
  simp only [unitSegmentLeftChart, IccLeftChart, Homeomorph.setCongr,
    OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter,
    Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_ofPred_eq]
  exact Iff.rfl

/-- The chart `unitSegmentLeftChart` sends a point `p` of the segment to the point with coordinate
`p`. -/
theorem unitSegmentLeftChart_apply_zero (p : unitSegment.space) :
    (unitSegmentLeftChart p).1 0 = p := by
  simp [unitSegmentLeftChart, IccLeftChart, Homeomorph.setCongr]

/-- The source of the chart `unitSegmentRightChart` is the set of the points `p` of the segment with
`0 < p`. -/
theorem mem_source_unitSegmentRightChart {p : unitSegment.space} :
    p ∈ unitSegmentRightChart.source ↔ 0 < (p : ℝ) := by
  simp only [unitSegmentRightChart, IccRightChart, Homeomorph.setCongr,
    OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter,
    Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_ofPred_eq]
  exact Iff.rfl

/-- The chart `unitSegmentRightChart` sends a point `p` of the segment to the point with coordinate
`1 - p`. -/
theorem unitSegmentRightChart_apply_zero (p : unitSegment.space) :
    (unitSegmentRightChart p).1 0 = 1 - p := by
  simp [unitSegmentRightChart, IccRightChart, Homeomorph.setCongr]

/-- The local homology of the segment at its end `0` vanishes in every degree. -/
theorem isZero_relativeSingularHomology_unitSegment_zero (i : ℕ) :
    IsZero ((TopCat.relativeSingularHomologyFunctor ℚ (i : ℤ)).obj
      (TopCat.pair (TopCat.of unitSegment.space) {p : unitSegment.space | (p : ℝ) ≠ 0})) := by
  have h0 : (0 : ℝ) ∈ unitSegment.space := by rw [space_unitSegment]; simp
  exact TopCat.isZero_relativeSingularHomology_of_mem_source_of_boundary ℚ unitSegmentLeftChart
    (x := ⟨0, h0⟩) (mem_source_unitSegmentLeftChart.2 zero_lt_one)
    (unitSegmentLeftChart_apply_zero _) (Set.setOf_val_ne_eq_compl_singleton h0) i

/-- The local homology of the segment at its end `1` vanishes in every degree. -/
theorem isZero_relativeSingularHomology_unitSegment_one (i : ℕ) :
    IsZero ((TopCat.relativeSingularHomologyFunctor ℚ (i : ℤ)).obj
      (TopCat.pair (TopCat.of unitSegment.space) {p : unitSegment.space | (p : ℝ) ≠ 1})) := by
  have h1 : (1 : ℝ) ∈ unitSegment.space := by rw [space_unitSegment]; simp
  exact TopCat.isZero_relativeSingularHomology_of_mem_source_of_boundary ℚ unitSegmentRightChart
    (x := ⟨1, h1⟩) (mem_source_unitSegmentRightChart.2 zero_lt_one)
    ((unitSegmentRightChart_apply_zero _).trans (sub_self 1))
    (Set.setOf_val_ne_eq_compl_singleton h1) i

/-- The local homology of the segment at a point `x` with `0 < x < 1` is `ℚ` in degree `1`. -/
theorem nonempty_iso_relativeSingularHomology_unitSegment {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Nonempty ((TopCat.relativeSingularHomologyFunctor ℚ ((1 : ℕ) : ℤ)).obj
      (TopCat.pair (TopCat.of unitSegment.space) {p : unitSegment.space | (p : ℝ) ≠ x}) ≅
        ModuleCat.of ℚ ℚ) := by
  have hx : x ∈ unitSegment.space := by rw [space_unitSegment]; exact ⟨h0.le, h1.le⟩
  exact TopCat.nonempty_iso_relativeSingularHomology_of_mem_source_of_interior ℚ
    unitSegmentLeftChart (x := ⟨x, hx⟩) (mem_source_unitSegmentLeftChart.2 h1)
    ((unitSegmentLeftChart_apply_zero _).symm ▸ h0) (Set.setOf_val_ne_eq_compl_singleton hx)

/-- The local homology of the segment at each of its points vanishes in the degrees other than
`1`. -/
theorem isZero_relativeSingularHomology_unitSegment_of_ne_one {x : ℝ}
    (hx : x ∈ unitSegment.space) {i : ℕ} (hi : i ≠ 1) :
    IsZero ((TopCat.relativeSingularHomologyFunctor ℚ (i : ℤ)).obj
      (TopCat.pair (TopCat.of unitSegment.space) {p : unitSegment.space | (p : ℝ) ≠ x})) := by
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := space_unitSegment ▸ hx
  rcases hx'.1.eq_or_lt with rfl | h0
  · exact isZero_relativeSingularHomology_unitSegment_zero i
  rcases hx'.2.eq_or_lt with rfl | h1
  · exact isZero_relativeSingularHomology_unitSegment_one i
  exact TopCat.isZero_relativeSingularHomology_of_mem_source_of_interior ℚ
    unitSegmentLeftChart (x := ⟨x, hx⟩) (mem_source_unitSegmentLeftChart.2 h1)
    ((unitSegmentLeftChart_apply_zero _).symm ▸ h0) (Set.setOf_val_ne_eq_compl_singleton hx) hi

end Geometry.SimplicialComplex
