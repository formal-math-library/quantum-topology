/-
The union of some polygons of a presentation as a space covered by these polygons.
-/
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler

/-!
# Unions of polygons as spaces

The union of the polygons in a set `κ` of a presentation is a space covered by their closed discs.
A subset is open as soon as its preimages in these discs are traces of open sets of the plane.

## Main definitions and results

* `NormalSurfaces.carrierPolygon`: the map of a polygon into the union.
* `NormalSurfaces.isOpen_of_preimages`: openness read in the discs.
-/

open Set Metric Topology Surface

namespace NormalSurfaces

variable {X : Type} [TopologicalSpace X] {ι : Type} (P : PolygonPresentation X ι) (κ : Set ι)

open scoped Classical in
/-- The map of a polygon of `κ` into the union of these polygons; outside the disc it takes the
value at the centre. -/
noncomputable def carrierPolygon (i : κ) (z : ℂ) : carrier P κ :=
  if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨P.map i z, i.1, i.2, z, hz, rfl⟩
  else ⟨P.map i 0, i.1, i.2, 0, mem_closedBall_self zero_le_one, rfl⟩

variable {P κ}

/-- In the disc it is the map of the presentation. -/
theorem coe_carrierPolygon (i : κ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (carrierPolygon P κ i z : X) = P.map i z := by
  simp only [carrierPolygon, dif_pos hz]

/-- It is continuous on the disc. -/
theorem continuousOn_carrierPolygon (i : κ) :
    ContinuousOn (carrierPolygon P κ i) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((P.continuousOn i).domRestrict.subtype_mk
    fun z => ⟨i.1, i.2, z, z.2, rfl⟩).congr fun z => ?_
  exact Subtype.ext (coe_carrierPolygon i z.2).symm

/-- Every point of the union is in some polygon. -/
theorem exists_carrierPolygon_eq (x : carrier P κ) :
    ∃ i : κ, ∃ z ∈ closedBall (0 : ℂ) 1, carrierPolygon P κ i z = x := by
  obtain ⟨i, hi, z, hz, hx⟩ := x.2
  exact ⟨⟨i, hi⟩, z, hz, Subtype.ext ((coe_carrierPolygon ⟨i, hi⟩ hz).trans hx)⟩

variable [Finite ι]

variable [T2Space X]

/-- **Openness is read in the discs.** -/
theorem isOpen_of_preimages {U : Set (carrier P κ)}
    (h : ∀ i : κ, ∃ O : Set ℂ, IsOpen O ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, carrierPolygon P κ i z ∈ U ↔ z ∈ O) : IsOpen U := by
  choose O hO hU using h
  have hc : Uᶜ = ⋃ i : κ, carrierPolygon P κ i '' (closedBall 0 1 \ O i) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, z, hz, rfl⟩ := exists_carrierPolygon_eq x
      exact mem_iUnion.2 ⟨i, z, ⟨hz, fun h' => hx ((hU i z hz).2 h')⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hzO⟩, rfl⟩
      exact fun h' => hzO ((hU i z hz).1 h')
  rw [← isClosed_compl_iff, hc]
  exact isClosed_iUnion_of_finite fun i =>
    (((isCompact_closedBall 0 1).diff (hO i)).image_of_continuousOn
      ((continuousOn_carrierPolygon i).mono sdiff_subset)).isClosed

end NormalSurfaces
