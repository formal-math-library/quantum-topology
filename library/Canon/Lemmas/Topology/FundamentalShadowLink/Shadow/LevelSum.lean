/-
The state sums on the shadow of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LinkShadow
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Regions
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.StateSum

/-!
# The state sums of the shadow

The state sums of the shadow of a fundamental shadow link are sums over its cells: the regions are
the classes of wings, the triple lines lie over the edges of the graph and the vertices over its
vertices.

## Main results

* `FundamentalShadowLink.isRegionNear_shadow_iff`: the region along a component of the link.
* `FundamentalShadowLink.gleamedStateSum_shadow`: the state sum of level `r`.
-/

noncomputable section

open Set Topology SimplePolyhedron
open scoped Real

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The vertices of the shadow. -/
def vertexEquiv : Fin g ≃ pointsOf D.polyhedron .vertex :=
  Equiv.ofBijective (fun v => ⟨D.cell v fun _ => 1 / 4, D.pointsOf_vertex ▸ ⟨v, rfl⟩⟩) <| by
    refine ⟨fun v w h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · rcases (cell_eq_cell_iff centre_mem_spread centre_mem_spread).1 (congrArg Subtype.val h) with
        h | ⟨i, hi, -⟩
      exacts [h.1, by norm_num at hi]
    · rw [D.pointsOf_vertex] at hx
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, Subtype.ext hv⟩

/-- A region adjoins its component of the link only. -/
theorem adjoins_iff (Y : D.Region) (l : ConnectedComponents D.link) :
    D.Adjoins Y l ↔ D.regionComponent Y = l := by
  constructor
  · rintro ⟨v, j, rfl, rfl⟩
    rfl
  · rintro rfl
    exact Quot.inductionOn Y fun x => ⟨x.1, x.2, rfl, rfl⟩

/-- **The region at a component** of the link is the one along it. -/
theorem isRegionNear_shadow_iff {x : D.shadow.P} {n : D.link}
    (hx : (D.shadow.boundaryEquiv n : D.shadow.W) = x)
    {e : OpenPartialHomeomorph D.shadow.P LocalModel.boundaryPlane.carrier} (he : IsChartAt e x)
    (Y : SimplePolyhedron.Region D.shadow.P) :
    IsRegionNear e (wing 0) Y ↔ Y = D.regionEquiv (ConnectedComponents.mk n) := by
  obtain ⟨v, c, rfl⟩ := D.exists_linkPoint n
  obtain rfl : D.cell v c = x := Subtype.ext ((D.toThickening_linkPoint v c).symm.trans hx)
  exact isRegionNear_boundary_iff he Y

/-- **The state sums of the shadow** are sums over the cells. -/
theorem gleamedStateSum_shadow (b : ConnectedComponents D.link → ℕ) (r : ℕ) :
    D.shadow.gleamedStateSum (fun _ => 0) b r =
      ∑ᶠ s ∈ {s | ShadowSum.IsLevelState D.Adjoins D.edgeRegions r b s},
        ShadowSum.stateWeight D.regionAt D.edgeRegions D.regionEulerChar (fun _ => 1) (fun _ => 0)
          (Units.mk0 (Complex.exp (π * Complex.I / (4 * r))) (Complex.exp_ne_zero _)) s := by
  refine D.shadow.gleamedStateSum_eq (wings := D.regionAt) (sides := D.edgeRegions)
    (adjoins := D.Adjoins) D.shadowRegionEquiv D.edgeEquiv D.vertexEquiv
    (fun x => exists_edgeChart (D.edgeEquiv.apply_symm_apply _).symm)
    (fun v => exists_centreChart_region (D := D) v)
    (fun Y => (D.eulerChar_region _).trans (D.regionEulerChar_eq_zero Y).symm) D.eulerChar_edge
    (fun x n hx d hd Y => ?_) _ b r
  rw [D.adjoins_iff]
  exact (D.isRegionNear_shadow_iff hx hd _).trans D.regionEquiv.apply_eq_iff_eq

end FundamentalShadowLink
