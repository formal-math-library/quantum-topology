/-
Homeomorphisms of the ideal triangle supported in collars of its sides.
-/
import Canon.Lemmas.Surface.FlatComparison.EdgeStrip
import Canon.Lemmas.Topology.PartialEquivPatch

/-!
# Corrections of the ideal triangle along its sides

The points of the ideal triangle near its side `k` are parametrised by the part on and above the
line `t = 0` of the open subset `Surface.stripRegion` of the plane: this is the chart
`Surface.sideStrip k`, in which the side is the line.  A collar correction of the plane
(`Surface.IsCollarCorrection`) for each of the three sides gives a homeomorphism of the ideal
triangle, `Surface.triangleCorrection`, which fixes the three sides pointwise and is the
identity outside the collars `Surface.sideCollar k` of the sides.

The charts `Surface.IdealRealization.edgeStrip` of a glued space of triangles around its edges
with two sides restrict, on the face of the chosen side, to the charts `Surface.sideStrip`.

## Main definitions

* `Surface.sideStrip k`: the chart of the ideal triangle near its side `k`.
* `Surface.sideCollar k`: the closed collar of the side `k`.
* `Surface.triangleCorrection J hJ`: the homeomorphism of the ideal triangle acting as `J k`
  near the side `k`.
-/

open scoped Topology
open Set

noncomputable section

namespace Surface

open IdealRealization

open Classical in
/-- The chart of the ideal triangle near its side `k`, with values in the plane: the adapted
coordinates of the side followed by the parametrisation of the strip by the plane.  The side is
sent to the line `t = 0` and the points near the side to the points of `Surface.stripRegion` on
and above the line. -/
def sideStrip (k : Fin 3) : PartialEquiv idealTriangle (ℝ × ℝ) where
  toFun x := stripMap (sideCoord k x)
  invFun p := if h : sidePoint k (stripInv p) ∈ idealTriangle then ⟨sidePoint k (stripInv p), h⟩
    else centre
  source := {x | NearSide x k}
  target := stripRegion ∩ {p | 0 ≤ p.2}
  map_source' x hx := by
    obtain ⟨h1, h2⟩ := sideCoord_mem_edgeRegion x.2 hx
    have h3 := edgeRegion_subset_strip h1
    refine ⟨?_, h2⟩
    change stripInv (stripMap _) ∈ edgeRegion
    rwa [stripInv_stripMap h3.1 h3.2]
  map_target' p hp := by
    have h := sidePoint_mem_idealTriangle hp.1 (by rw [stripInv_zero]; exact hp.2) k
    rw [dif_pos h.1]
    exact h.2
  left_inv' x hx := by
    obtain ⟨h1, -⟩ := sideCoord_mem_edgeRegion x.2 hx
    have h3 := edgeRegion_subset_strip h1
    have h4 : sidePoint k (stripInv (stripMap (sideCoord k x))) = x := by
      rw [stripInv_stripMap h3.1 h3.2, sidePoint_sideCoord k (idealTriangle_sum x.2 k)]
    have h5 : sidePoint k (stripInv (stripMap (sideCoord k (x : Fin 3 → ℝ)))) ∈ idealTriangle := by
      rw [h4]
      exact x.2
    rw [dif_pos h5]
    exact Subtype.ext h4
  right_inv' p hp := by
    have h := sidePoint_mem_idealTriangle hp.1 (by rw [stripInv_zero]; exact hp.2) k
    rw [dif_pos h.1]
    change stripMap (sideCoord k (sidePoint k (stripInv p))) = p
    rw [sideCoord_sidePoint, stripMap_stripInv]

/-- The chart near a side, in terms of the adapted coordinates. -/
theorem sideStrip_apply (k : Fin 3) (x : idealTriangle) :
    sideStrip k x = stripMap (sideCoord k x) :=
  rfl

/-- The second coordinate of the chart near the side `k` is the height above that side. -/
theorem sideStrip_snd (k : Fin 3) (x : idealTriangle) :
    (sideStrip k x).2 = (x : Fin 3 → ℝ) (k + 2) :=
  sideCoord_zero k x

open Classical in
/-- The inverse of the chart near a side, at a point of the target. -/
theorem coe_sideStrip_symm {k : Fin 3} {p : ℝ × ℝ} (hp : p ∈ (sideStrip k).target) :
    ((sideStrip k).symm p : Fin 3 → ℝ) = sidePoint k (stripInv p) := by
  have h := sidePoint_mem_idealTriangle hp.1 (by rw [stripInv_zero]; exact hp.2) k
  change ((if h : sidePoint k (stripInv p) ∈ idealTriangle then
    (⟨sidePoint k (stripInv p), h⟩ : idealTriangle) else centre : idealTriangle) : Fin 3 → ℝ) = _
  rw [dif_pos h.1]

/-- The sources of the charts near two different sides are disjoint. -/
theorem sideStrip_source_disjoint (i j : Fin 3) (x : idealTriangle)
    (hi : x ∈ (sideStrip i).source) (hj : x ∈ (sideStrip j).source) : i = j :=
  NearSide.unique hi hj

/-- The chart near a side is continuous on its source. -/
theorem continuousOn_sideStrip (k : Fin 3) : ContinuousOn (sideStrip k) (sideStrip k).source :=
  contDiffOn_stripMap.continuousOn.comp
    ((continuous_sideCoord k).comp continuous_subtype_val).continuousOn
    fun x hx => edgeRegion_subset_strip (sideCoord_mem_edgeRegion x.2 hx).1

/-- The inverse of the chart near a side is continuous on its target. -/
theorem continuousOn_sideStrip_symm (k : Fin 3) :
    ContinuousOn (sideStrip k).symm (sideStrip k).target := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact ((continuous_sidePoint k).comp contDiff_stripInv.continuous).continuousOn.congr
    fun p hp => coe_sideStrip_symm hp

/-- The closed collar of the side `k` in the ideal triangle: the points whose height above the
side is at most a quarter of their distances, along the side, to its two ends. -/
def sideCollar (k : Fin 3) : Set idealTriangle :=
  {x | 4 * (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) (k + 1) ∧
    3 * (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) k}

/-- The collar of a side is closed in the ideal triangle. -/
theorem isClosed_sideCollar (k : Fin 3) : IsClosed (sideCollar k) := by
  have h : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  exact (isClosed_le (continuous_const.mul (h _)) (h _)).inter
    (isClosed_le (continuous_const.mul (h _)) (h _))

/-- The points of the collar of a side are near that side. -/
theorem nearSide_of_mem_sideCollar {k : Fin 3} {x : idealTriangle} (hx : x ∈ sideCollar k) :
    NearSide x k := by
  obtain ⟨h1, h2⟩ := hx
  rcases (idealTriangle_nonneg x.2 (k + 2)).eq_or_lt with h0 | h0
  · exact nearSide_of_side x.2 h0.symm
  · exact ⟨by linarith, by linarith⟩

/-- A point near a side which the chart near that side sends into the collar of the line is a
point of the collar of the side. -/
theorem mem_sideCollar_of_sideStrip_mem {k : Fin 3} {x : idealTriangle} (hx : NearSide x k)
    (hc : sideStrip k x ∈ stripCollar) : x ∈ sideCollar k := by
  obtain ⟨h1, -⟩ := sideCoord_mem_edgeRegion x.2 hx
  have h3 := edgeRegion_subset_strip h1
  obtain ⟨c1, c2⟩ := hc
  rw [sideStrip_apply, stripInv_stripMap h3.1 h3.2, sideCoord_one] at c1 c2
  have h0 : ((stripMap (sideCoord k (x : Fin 3 → ℝ))).2 : ℝ) = (x : Fin 3 → ℝ) (k + 2) :=
    sideCoord_zero k x
  rw [h0, abs_of_nonneg (idealTriangle_nonneg x.2 (k + 2))] at c1 c2
  have hs := idealTriangle_sum x.2 k
  exact ⟨by linarith, by linarith⟩

/-- The homeomorphism of the ideal triangle which acts near each side `k`, in the chart
`Surface.sideStrip k`, as the collar correction `J k`, and which is the identity elsewhere. -/
def triangleCorrection (J : Fin 3 → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hJ : ∀ k, IsCollarCorrection (J k)) :
    idealTriangle ≃ₜ idealTriangle :=
  PartialEquiv.patchHomeomorph sideStrip sideStrip_source_disjoint
    (fun k => isOpen_nearSide k) continuousOn_sideStrip continuousOn_sideStrip_symm J
    (fun k p => (hJ k).mem_upper_iff p) sideCollar isClosed_sideCollar
    (fun _ _ hx => nearSide_of_mem_sideCollar hx)
    fun k _ hx hxC =>
      (hJ k).eq_self _ (Or.inl fun hc => hxC (mem_sideCollar_of_sideStrip_mem hx hc))

variable (J : Fin 3 → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hJ : ∀ k, IsCollarCorrection (J k))

/-- Near a side the correction of the triangle is the collar correction of that side read in
the chart near the side. -/
theorem triangleCorrection_of_nearSide {x : idealTriangle} {k : Fin 3} (hx : NearSide x k) :
    triangleCorrection J hJ x = (sideStrip k).symm (J k (sideStrip k x)) :=
  PartialEquiv.patch_of_mem sideStrip_source_disjoint (fun i => J i) hx

/-- The correction of the triangle fixes the points near no side. -/
theorem triangleCorrection_of_forall_not_nearSide {x : idealTriangle}
    (hx : ∀ k, ¬ NearSide x k) : triangleCorrection J hJ x = x :=
  PartialEquiv.patch_of_forall_notMem (fun i => J i) hx

/-- The correction of the triangle fixes the points near a side whose image in the chart near
that side is fixed by the collar correction of the side. -/
theorem triangleCorrection_of_eq {x : idealTriangle} {k : Fin 3} (hx : NearSide x k)
    (h : J k (sideStrip k x) = sideStrip k x) : triangleCorrection J hJ x = x := by
  rw [triangleCorrection_of_nearSide J hJ hx, h]
  exact (sideStrip k).left_inv hx

/-- The correction of the triangle fixes the three sides pointwise. -/
theorem triangleCorrection_of_eq_zero {x : idealTriangle} {i : Fin 3}
    (hx : (x : Fin 3 → ℝ) i = 0) : triangleCorrection J hJ x = x := by
  obtain ⟨k, hk⟩ := exists_side_of_eq_zero hx
  exact triangleCorrection_of_eq J hJ (nearSide_of_side x.2 hk)
    ((hJ k).eq_self _ (Or.inr (by rw [sideStrip_snd, hk])))

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)] {f : F} {k : Fin 3}
  (hb : ¬ IsBoundarySide side f k)

/-- On the face of the chosen side, the chart of the glued space around an edge with two sides
is the chart of the triangle near that side. -/
theorem edgeStrip_mk_of_nearSide {x : idealTriangle} (hx : NearSide x k) :
    edgeStrip f k hb (mk side f x) = sideStrip k x := by
  rw [edgeStrip_apply, edgeChartMap_mk, edgeChartFun_self hx, edgeShift_of_not_boundary hb,
    add_sub_cancel_right]
  rfl

/-- On the face of the other side of the edge, the chart of the glued space around an edge with
two sides takes its values on and below the line. -/
theorem edgeStrip_mk_snd_nonpos {g : F} {j : Fin 3} (hne : (g, j) ≠ (f, k))
    (he : side g j = side f k) {x : idealTriangle} (hx : NearSide x j) :
    (edgeStrip f k hb (mk side g x)).2 ≤ 0 := by
  rw [edgeStrip_apply, edgeChartMap_mk, edgeChartFun_of_ne hx he hne, add_sub_cancel_right]
  change edgeFlip (sideCoord j x) 0 ≤ 0
  rw [edgeFlip_zero, sideCoord_zero]
  linarith [idealTriangle_nonneg x.2 (j + 2)]

/-- On and above the line, the inverse of the chart of the glued space around an edge with two
sides is the inverse of the chart of the triangle near the chosen side, followed by the
inclusion of the face. -/
theorem edgeStrip_symm_eq_mk {p : ℝ × ℝ} (hp : p ∈ (sideStrip k).target) :
    (edgeStrip f k hb).symm p = mk side f ((sideStrip k).symm p) := by
  have h := sidePoint_mem_idealTriangle hp.1 (by rw [stripInv_zero]; exact hp.2) k
  rw [edgeStrip_symm_of_nonneg f k hb hp.2, mkOfPlane_of_mem f h.1]
  congr 1
  exact Subtype.ext (coe_sideStrip_symm hp).symm

end IdealRealization

end Surface
