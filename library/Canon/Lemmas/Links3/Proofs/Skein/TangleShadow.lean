import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Export.Skein.VerticalLift
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.CurveFamilies

/-!
# The shadow of a tangle

The shadow `Canon.MarkedSurface.tangleShadow α` of a tangle over the complement of the marked points
is the family of its projected curves. The official shadow `Export.tangleShadow T` of a stated
tangle of bands is the set of points below the bands. For the vertical bands over the curves of `α`
it is the set of points on the curves of the family; an embedded diagram has such bands.

## Main results

* `Published3.Links.TangleShadow.tangleShadow_eq_iUnion`
* `Published3.Links.TangleShadow.exists_isDiagramLift_tangleShadow_eq`
-/

open Set Canon.MarkedSurface
open scoped Manifold

namespace Published3.Links.TangleShadow

variable {S : Canon.MarkedSurface} {α : Canon.Skein.StatedTangle S.punctured}
  {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured}

/-- The official shadow of the vertical bands over the curves of a tangle, at any heights and of any
width, consists of the points on the curves of its shadow. -/
theorem tangleShadow_eq_iUnion {ζ : Fin α.numLoops → ℝ → ℝ} {η : Fin α.numArcs → ℝ → ℝ} {ρ : ℝ}
    (hT : Export.IsBandLift α ζ η ρ T) :
    Export.tangleShadow T = ⋃ i, tangleShadow α.toTangle i '' paramDomain i.isRight := by
  obtain ⟨h, rfl⟩ := hT
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, -, rfl⟩ | hz, rfl⟩
    · exact mem_iUnion.2 ⟨.inl i, s, trivial, rfl⟩
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨.inr j, p.1, hp.1, rfl⟩
  · intro hx
    obtain ⟨i | j, s, hs, rfl⟩ := mem_iUnion.1 hx
    · exact ⟨_, .inl ⟨i, s, 0, by simp, rfl⟩, rfl⟩
    · exact ⟨_, .inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, by simp⟩, rfl⟩), rfl⟩

/-- An embedded diagram is the shadow of a stated tangle of vertical bands at its own heights, and
the official shadow of this tangle consists of the points on the curves of the diagram. -/
theorem exists_isDiagramLift_tangleShadow_eq (hα : α.IsEmbeddedDiagram) :
    ∃ T, Export.IsDiagramLift α T ∧
      Export.tangleShadow T = ⋃ i, tangleShadow α.toTangle i '' paramDomain i.isRight := by
  obtain ⟨T, ρ, hρ, hT⟩ := Export.exists_diagramLift hα
  exact ⟨T, ⟨ρ, hρ, hT⟩, tangleShadow_eq_iUnion hT⟩

end Published3.Links.TangleShadow
