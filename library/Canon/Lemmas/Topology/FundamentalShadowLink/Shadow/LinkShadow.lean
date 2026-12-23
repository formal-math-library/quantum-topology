/-
The shadow of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Boundary
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LocallyFlat
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Strata

/-!
# The shadow of a fundamental shadow link

The polyhedron in the thickening of a fundamental shadow link is a shadow of it.

## Main definitions

* `FundamentalShadowLink.shadow`: the shadow.

## Main results

* `FundamentalShadowLink.toThickening_linkPoint`: the points of the link in the polyhedron.
-/

noncomputable section

open Set Topology SimplePolyhedron
open Checks.ShadowLinkBlocks
open scoped Manifold

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The points of the link lie in the polyhedron. -/
theorem toThickening_linkPoint (v : Fin g) (b : strands) :
    D.toThickening (D.linkPoint v b) = D.cell v b := by
  obtain ⟨b, i, j, h⟩ := b
  obtain ⟨k, -, -, ⟨hki, hkj⟩, -⟩ := exists_other_corners h.ne
  have h0 : height (⟨b, h.block⟩, false) = 0 := by
    refine abs_nonpos_iff.1 ((abs_height _).trans_le ((low_le _ k).trans ?_))
    exact (h.eq_zero k hki hkj).le
  have hb : b ∈ spread := h.ray_zero ▸ h.ray_mem ⟨le_rfl, zero_le_one⟩
  rw [cell_of_mem hb]
  exact congrArg (Quot.mk D.ThickGlued) (Prod.ext rfl (Subtype.ext (Prod.ext rfl h0)))

/-- The polyhedron meets the boundary in the link. -/
theorem polyhedron_inter_boundary :
    D.polyhedron ∩ (𝓡∂ 4).boundary D.Thickening = D.toThickening '' D.link := by
  rw [D.boundary_thickening]
  ext x
  obtain ⟨⟨v, ⟨⟨q, t⟩, h⟩⟩, rfl⟩ := Quot.mk_surjective x
  refine .trans (and_congr (D.mk_mem_polyhedron_iff _) (D.mk_mem_range_toThickening_iff _))
    (.trans ?_ (D.mk_mem_image_link_iff _).symm)
  constructor
  · rintro ⟨⟨rfl, i, j, hij, hq, hi⟩, h0⟩
    have h1 : q.1 i = 0 := (le_low_iff.2 hi).antisymm (low_le _ i) |>.trans (h0.symm.trans abs_zero)
    exact ⟨i, j, hij, h1, hq ▸ h1⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    obtain rfl : t = 0 := abs_nonpos_iff.1 ((h i).trans_eq hi)
    exact ⟨⟨rfl, i, j, hij, hi.trans hj.symm, fun k => hi.trans_le (q.2.1 k).1⟩,
      (le_low_iff.2 h).antisymm ((low_le _ i).trans_eq (hi.trans abs_zero.symm))⟩

/-- **The shadow** of a fundamental shadow link. -/
def shadow : LinkShadow D.Space D.link where
  W := D.Thickening
  boundaryEquiv := D.boundaryHomeo
  P := D.polyhedron
  isSimplePolyhedron := D.isSimplePolyhedron_polyhedron
  exists_flat_chart x hx := by
    obtain ⟨m, c, e, hxe, h0, h⟩ := D.isLocallyFlat_polyhedron x hx
    first
      | exact ⟨m, c, e, hxe, fun y hy => (h y hy).symm⟩
      | exact ⟨m, c, e, hxe, h⟩
      | exact ⟨m, c, e, hxe, h0, h⟩
      | exact ⟨m, c, e, hxe, h0, fun y hy => (h y hy).symm⟩
  isSpine := D.exists_spine_boundary
  inter_boundary := D.polyhedron_inter_boundary.trans
    (image_image Subtype.val D.boundaryHomeo D.link).symm
  mem_boundary_iff x := by
    rw [D.pointsOf_boundaryPlane, D.pointsOf_boundaryEdge, union_empty]
    constructor
    · intro hx
      obtain ⟨n, hn, h⟩ := D.polyhedron_inter_boundary.subset ⟨x.2, hx⟩
      obtain ⟨v, b, hb⟩ := D.exists_linkPoint ⟨n, hn⟩
      obtain ⟨i, j, h'⟩ := b.2
      refine ⟨v, b, b.2, 0, rfl, Subtype.ext ?_⟩
      rw [h'.ray_zero, ← toThickening_linkPoint, hb]
      exact h
    · rintro ⟨v, b, ⟨i, j, hb⟩, _, rfl, rfl⟩
      rw [hb.ray_zero, D.boundary_thickening]
      exact ⟨_, D.toThickening_linkPoint v ⟨b, i, j, hb⟩⟩
  boundaryEdge_eq_empty := D.pointsOf_boundaryEdge

end FundamentalShadowLink
