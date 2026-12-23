/-
The boundary of the glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Smooth
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary of the glued space of ideal triangles

For a labelling `side : F → Fin 3 → E` in which no edge is a side three times, the boundary of the
manifold `Surface.IdealRealization side` is the union of the sides that are glued to no other
side: a point of a triangle gives a boundary point exactly when it lies on a boundary side.
-/

open Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A point of the source of a chart of the atlas is an interior point of the manifold exactly
when the chart sends it to a point of positive height. -/
theorem isInteriorPoint_iff_of_mem_atlasSet [hs : Fact (SideLeTwo side)]
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs.out) {z : IdealRealization side} (hz : z ∈ c.source) :
    (𝓡∂ 2).IsInteriorPoint z ↔ 0 < (c z).1 0 := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero hc hz,
    OpenPartialHomeomorph.extend_target, interior_inter,
    (c.open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace]
  constructor
  · exact fun h => h.2
  · refine fun h => ⟨?_, h⟩
    change (𝓡∂ 2).symm ((𝓡∂ 2) (c z)) ∈ c.target
    rw [(𝓡∂ 2).left_inv]
    exact c.map_source hz

/-- A point of a triangle gives a boundary point of the glued space exactly when it lies on a
side that is glued to no other side. -/
theorem mk_mem_boundary_iff [hs : Fact (SideLeTwo side)] (g : F) (x : idealTriangle) :
    mk side g x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔
      ∃ j, (x : Fin 3 → ℝ) (j + 2) = 0 ∧ IsBoundarySide side g j := by
  change (𝓡∂ 2).IsBoundaryPoint (mk side g x) ↔ _
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint]
  by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · have hint : (𝓡∂ 2).IsInteriorPoint (mk side g x) := by
      rw [isInteriorPoint_iff_of_mem_atlasSet (c := faceChart hs.out g) (Or.inl ⟨g, rfl⟩)
        ⟨x, rfl, hpos⟩, faceChart_coe hs.out g hpos, sideCoord_zero]
      exact hpos _
    refine iff_of_false (fun h => h hint) ?_
    rintro ⟨j, hj, -⟩
    exact (hpos (j + 2)).ne' hj
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    have hnear : NearSide (x : Fin 3 → ℝ) k := nearSide_of_side x.2 hk
    have hsrc : mk side g x ∈ (edgeChart hs.out g k).source := ⟨g, x, k, rfl, hnear, rfl⟩
    have hval : (edgeChart hs.out g k (mk side g x)).1 0 = edgeShift side g k 0 := by
      rw [edgeChart_coe hs.out g k hsrc, edgeChartMap_mk, edgeChartFun_self hnear,
        PiLp.add_apply, sideCoord_zero, hk, zero_add]
    rw [isInteriorPoint_iff_of_mem_atlasSet (c := edgeChart hs.out g k) (Or.inr ⟨g, k, rfl⟩) hsrc,
      hval]
    by_cases hb : IsBoundarySide side g k
    · rw [edgeShift_of_boundary hb]
      exact iff_of_true (by simp) ⟨k, hk, hb⟩
    · rw [edgeShift_of_not_boundary hb]
      refine iff_of_false (by simp) ?_
      rintro ⟨j, hj, hbj⟩
      obtain rfl : j = k := side_unique x.2 hj hk
      exact hb hbj

/-- The boundary of the glued space is the set of points of the sides glued to no other side. -/
theorem boundary_eq [Fact (SideLeTwo side)] :
    (𝓡∂ 2).boundary (IdealRealization side) =
      {z | ∃ (g : F) (x : idealTriangle) (j : Fin 3), mk side g x = z ∧
        (x : Fin 3 → ℝ) (j + 2) = 0 ∧ IsBoundarySide side g j} := by
  ext z
  obtain ⟨g, x, rfl⟩ := exists_rep z
  rw [mk_mem_boundary_iff]
  constructor
  · rintro ⟨j, hj, hb⟩
    exact ⟨g, x, j, rfl, hj, hb⟩
  · rintro ⟨g', x', j, he, hj, hb⟩
    rcases (mk_eq_mk_iff (Fact.out : SideLeTwo side)).1 he with ⟨rfl, rfl⟩ | hglue
    · exact ⟨j, hj, hb⟩
    · obtain ⟨k, l, hne, hkl, hk, -, -, -⟩ := hglue
      obtain rfl : k = j := side_unique x'.2 hk hj
      exact absurd (hb (g, l) hkl.symm) (fun h => hne h.symm)

end IdealRealization

end Surface
