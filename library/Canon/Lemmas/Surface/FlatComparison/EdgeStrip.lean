/-
The chart of the glued space of ideal triangles around an edge with two sides, with values in
the plane.
-/
import Canon.Lemmas.Surface.FlatComparison.Strip
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The chart around an interior edge, with values in the plane

Around an edge with two sides the glued space `Surface.IdealRealization side` has the affine
chart `Surface.IdealRealization.edgeChart`, whose image is the open quadrilateral
`Surface.edgeRegion` moved by one unit into the half-plane.  Composed with the parametrisation
of the strip by the plane (`Surface.stripMap`), it becomes a diffeomorphism from the
neighbourhood of the edge onto the open subset `Surface.stripRegion` of the plane `ℝ × ℝ`, in
which the edge is the line `t = 0`, the face of the chosen side lies above it and the face of
the other side below.

## Main definitions

* `Surface.IdealRealization.edgeStrip f k hb`: the chart around the side `k` of the face `f`,
  a side glued to another side, as a partial diffeomorphism to the plane.

## Main statements

* `Surface.IdealRealization.edgeStrip_symm_of_nonneg`,
  `Surface.IdealRealization.edgeStrip_symm_of_nonpos`: the inverse of the chart above and below
  the edge, in the coordinates adapted to the two sides.
* `Surface.IdealRealization.isInteriorPoint_of_mem_edgeNhd`: the points near an edge with two
  sides are interior points of the glued space.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The translated chart map around a side glued to another side takes its values in
`Surface.edgeRegion`. -/
theorem edgeChartMap_sub_mem [hs : Fact (SideLeTwo side)] {f : F} {k : Fin 3}
    (hb : ¬ IsBoundarySide side f k) {z : IdealRealization side}
    (hz : z ∈ edgeNhd side (side f k)) : edgeChartMap hs.out f k z - !₂[1, 0] ∈ edgeRegion := by
  have h := (edgeChartMap_mem hs.out f k hz).1
  rwa [edgeShift_of_not_boundary hb] at h

/-- The height of a point of the strip region, moved by one unit, is non-negative. -/
theorem stripInv_add_nonneg {p : ℝ × ℝ} (hp : p ∈ stripRegion) :
    0 ≤ (stripInv p + !₂[(1 : ℝ), 0]) 0 := by
  have h := (edgeRegion_height hp).1
  rw [stripInv_zero] at h
  rw [PiLp.add_apply, stripInv_zero]
  simp only [Matrix.cons_val_zero]
  linarith

/-- The chart around a side glued to another side is a chart of the smooth structure. -/
theorem edgeChart_mem_maximalAtlas [hs : Fact (SideLeTwo side)] (f : F) (k : Fin 3) :
    edgeChart hs.out f k ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (IdealRealization side) :=
  IsManifold.subset_maximalAtlas (Or.inr ⟨f, k, rfl⟩)

/-- The chart of the glued space around the side `k` of the face `f`, a side glued to another
side, with values in the plane `ℝ × ℝ`: the affine chart around the side followed by the
parametrisation of the strip by the plane.  The edge goes to the line `t = 0`, the face `f` to
the upper half-plane. -/
def edgeStrip [hs : Fact (SideLeTwo side)] (f : F) (k : Fin 3)
    (hb : ¬ IsBoundarySide side f k) :
    PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (IdealRealization side) (ℝ × ℝ) ∞ where
  toFun z := stripMap (edgeChartMap hs.out f k z - !₂[1, 0])
  invFun p := edgeChartInv side f k (stripInv p + !₂[1, 0])
  source := edgeNhd side (side f k)
  target := stripRegion
  map_source' z hz := by
    have h := edgeChartMap_sub_mem hb hz
    change stripInv (stripMap _) ∈ edgeRegion
    rwa [stripInv_stripMap (edgeRegion_subset_strip h).1 (edgeRegion_subset_strip h).2]
  map_target' p hp := by
    refine edgeChartInv_mem hs.out f k ?_ (stripInv_add_nonneg hp)
    rw [edgeShift_of_not_boundary hb, add_sub_cancel_right]
    exact hp
  left_inv' z hz := by
    have h := edgeChartMap_sub_mem hb hz
    rw [stripInv_stripMap (edgeRegion_subset_strip h).1 (edgeRegion_subset_strip h).2,
      sub_add_cancel]
    exact edgeChartInv_edgeChartMap hs.out f k hz
  right_inv' p hp := by
    rw [edgeChartMap_edgeChartInv hs.out f k _ (stripInv_add_nonneg hp), add_sub_cancel_right,
      stripMap_stripInv]
    rw [edgeShift_of_not_boundary hb, add_sub_cancel_right]
    exact hp
  open_source := isOpen_edgeNhd hs.out _
  open_target := isOpen_stripRegion
  contMDiffOn_toFun := by
    have hext := (edgeChart hs.out f k).contMDiffOn_extend (edgeChart_mem_maximalAtlas f k)
    have hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun v : EuclideanSpace ℝ (Fin 2) => stripMap (v - !₂[1, 0]))
        {v | v - !₂[(1 : ℝ), 0] ∈ {w : EuclideanSpace ℝ (Fin 2) | -1 < w 1 ∧ w 1 < 0}} := by
      rw [contMDiffOn_iff_contDiffOn]
      exact contDiffOn_stripMap.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun v hv => hv
    refine (hg.comp hext fun z hz => ?_).congr fun z hz => ?_
    · change (edgeChart hs.out f k z).1 - !₂[(1 : ℝ), 0] ∈
        {w : EuclideanSpace ℝ (Fin 2) | -1 < w 1 ∧ w 1 < 0}
      rw [edgeChart_coe hs.out f k hz]
      exact edgeRegion_subset_strip (edgeChartMap_sub_mem hb hz)
    · change _ = stripMap ((edgeChart hs.out f k z).1 - !₂[1, 0])
      rw [edgeChart_coe hs.out f k hz]
  contMDiffOn_invFun := by
    have hext := contMDiffOn_extend_symm (I := 𝓡∂ 2) (edgeChart_mem_maximalAtlas (side := side) f k)
    have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : ℝ × ℝ => stripInv p + !₂[(1 : ℝ), 0]) stripRegion :=
      (contDiff_stripInv.add contDiff_const).contMDiff.contMDiffOn
    have hmem : ∀ p ∈ stripRegion, ((𝓡∂ 2).symm (stripInv p + !₂[(1 : ℝ), 0])).1 =
        stripInv p + !₂[(1 : ℝ), 0] := fun p hp => coe_modelSymm (stripInv_add_nonneg hp)
    refine (hext.comp hg fun p hp => ?_).congr fun p hp => ?_
    · refine ⟨(𝓡∂ 2).symm (stripInv p + !₂[(1 : ℝ), 0]), ?_, hmem p hp⟩
      change ((𝓡∂ 2).symm (stripInv p + !₂[(1 : ℝ), 0])).1 - edgeShift side f k ∈ edgeRegion
      rw [hmem p hp, edgeShift_of_not_boundary hb, add_sub_cancel_right]
      exact hp
    · change _ = edgeChartInv side f k ((𝓡∂ 2).symm (stripInv p + !₂[(1 : ℝ), 0])).1
      rw [hmem p hp]

section

variable [hs : Fact (SideLeTwo side)] (f : F) (k : Fin 3) (hb : ¬ IsBoundarySide side f k)

/-- The chart around a side glued to another side, in terms of the affine chart map. -/
theorem edgeStrip_apply (z : IdealRealization side) :
    edgeStrip f k hb z = stripMap (edgeChartMap hs.out f k z - !₂[1, 0]) :=
  rfl

/-- The inverse of the chart around a side glued to another side, in terms of the inverse of the
affine chart. -/
theorem edgeStrip_symm_apply (p : ℝ × ℝ) :
    (edgeStrip f k hb).symm p = edgeChartInv side f k (stripInv p + !₂[1, 0]) :=
  rfl

/-- Above the edge, the inverse of the chart around a side is the point of the face of that side
with the adapted coordinates given by the parametrisation of the strip. -/
theorem edgeStrip_symm_of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    (edgeStrip f k hb).symm p = mkOfPlane side f (sidePoint k (stripInv p)) := by
  rw [edgeStrip_symm_apply, edgeChartInv_of_le, edgeShift_of_not_boundary hb,
    add_sub_cancel_right]
  rw [edgeShift_of_not_boundary hb, PiLp.add_apply, stripInv_zero]
  simp only [Matrix.cons_val_zero]
  linarith

/-- Below the edge, the inverse of the chart around a side is the point of the face of the
other side of the edge with the adapted coordinates given by the parametrisation of the strip,
turned by the half-turn. -/
theorem edgeStrip_symm_of_nonpos {p : ℝ × ℝ} (hp : p ∈ stripRegion) (hp0 : p.2 ≤ 0) :
    (edgeStrip f k hb).symm p = mkOfPlane side (partner side f k).1
      (sidePoint (partner side f k).2 (edgeFlip (stripInv p))) := by
  obtain ⟨hp1, hp2⟩ := partner_spec' hb
  rw [edgeStrip_symm_apply, edgeChartInv_of_ne hs.out hp1 hp2, edgeShift_of_not_boundary hb,
    add_sub_cancel_right]
  · rw [edgeShift_of_not_boundary hb, add_sub_cancel_right]
    exact hp
  · rw [edgeShift_of_not_boundary hb, PiLp.add_apply, stripInv_zero]
    simp only [Matrix.cons_val_zero]
    linarith

/-- The points near an edge with two sides are interior points of the glued space. -/
theorem isInteriorPoint_of_mem_edgeNhd {f : F} {k : Fin 3} (hb : ¬ IsBoundarySide side f k)
    {z : IdealRealization side} (hz : z ∈ edgeNhd side (side f k)) :
    (𝓡∂ 2).IsInteriorPoint z := by
  rw [isInteriorPoint_iff_of_mem_atlasSet (c := edgeChart hs.out f k) (Or.inr ⟨f, k, rfl⟩) hz,
    edgeChart_coe hs.out f k hz]
  have h := (edgeRegion_height (edgeChartMap_sub_mem hb hz)).1
  rw [PiLp.sub_apply] at h
  simp only [Matrix.cons_val_zero] at h
  linarith

end

end IdealRealization

end Surface
