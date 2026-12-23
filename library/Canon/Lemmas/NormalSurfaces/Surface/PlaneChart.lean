/-
Charts from the plane of a surface all whose sides are glued.
-/
import Canon.Lemmas.NormalSurfaces.Surface.Orientation

/-!
# Charts of a surface all whose sides are glued

The points inside the polygons, on their sides and at their corners have charts from the plane.

## Main results

* `NormalSurfaces.exists_planeChart_univ`: every point has a chart from the plane.
-/

open Set Metric Surface

namespace NormalSurfaces

variable {ι : Type} [Fintype ι]

/-- Every point of a surface all whose sides are glued has a chart from the plane. -/
theorem exists_planeChart_univ {X : Type} [TopologicalSpace X] [T2Space X]
    {P : PolygonPresentation X ι} (hJ : JoinedCorners P univ) (x : carrier P univ) :
    ∃ e : OpenPartialHomeomorph ℂ (carrier P univ), x ∈ e.target := by
  rcases carrierPolygon_cases x with ⟨i, z, hz, rfl⟩ | ⟨s, hs, t, ht, rfl⟩ | ⟨d, hd, rfl⟩
  · obtain ⟨e, he, hez⟩ := exists_discChart (P := P) i
    exact ⟨e, hez z hz ▸ e.map_source (he.superset hz)⟩
  · obtain ⟨e, he, hup, -⟩ := exists_sideChart (P := P) (κ := univ) s hs (mem_univ _)
    have hts : (t : ℂ) ∈ strip := ht
    refine ⟨e, ?_⟩
    rw [← sideExp_ofReal, ← hup _ hts (by simp)]
    exact e.map_source (he.superset hts)
  · rcases exists_vertexChart_or_mem_boundary hJ d hd with
      ⟨⟨c, -, hc⟩, -⟩ | ⟨ρ, hρ, Φ, hΦ, h0⟩
    · rw [glueEnd_of_mem (mem_univ _)] at hc
      exact absurd (congrArg Prod.fst hc) (P.partner_ne c.1)
    · exact ⟨Φ, h0 ▸ Φ.map_source (hΦ.superset (mem_ball_self hρ))⟩

end NormalSurfaces
