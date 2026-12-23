/-
General position of two curve diagrams at a marked point: the reduction to the two kinds of
charts.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.GeneralPosition.PlanarHalfPlanar

/-!
# General position at a marked point: planar and half-planar charts

At a marked point `p` of two curve diagrams `K` and `L` each diagram is a star in a planar or in
a half-planar chart, and a point does not have charts of both kinds.  So the question whether `L`
can be moved into general position with `K` at `p` reduces to the two cases in which the charts
of `K` and of `L` are of the same kind.

## Main results

* `MarkedSurface.exists_ambientIsotopic_isGeneralAt_marked_of`: if the second diagram can be
  moved into general position at `p` when both diagrams are stars in planar charts, and when
  both are stars in half-planar charts, then it can be moved into general position at `p`.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- At a marked point `p` of the curve diagram `K`, the curve diagram `L` can be moved off a
given set `U` only, by an ambient isotopy, into general position with `K` at `p`, as soon as
this is possible when `K` and `L` are both stars in planar charts at `p` and when they are both
stars in half-planar charts at `p`: if `p` is not on `L` nothing moves, and a point has no
charts of both kinds. -/
theorem exists_ambientIsotopic_isGeneralAt_marked_of {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) {p : S} (hp : p ∈ M) (hpK : p ∈ K)
    {U : Set S}
    (hP : ∀ dK dL : Finset ℂ, (∀ u ∈ dK, ‖u‖ = 1) → (∀ u ∈ dL, ‖u‖ = 1) →
      PlanarAt K p (star dK) → PlanarAt L p (star dL) →
        ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p)
    (hH : ∀ dK dL : Finset ℂ, (∀ u ∈ dK, ‖u‖ = 1) → (∀ u ∈ dL, ‖u‖ = 1) →
      (∀ u ∈ dK, 0 < u.im) → (∀ u ∈ dL, 0 < u.im) →
      HalfPlanarAt K p (star dK) → HalfPlanarAt L p (star dL) →
        ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p := by
  by_cases hpL : p ∈ L
  · obtain ⟨dK, -, hdK, hKp⟩ := hK.marked p hpK hp
    obtain ⟨dL, -, hdL, hLp⟩ := hL.marked p hpL hp
    rcases hKp with hKp | ⟨hdK', hKp⟩
    · rcases hLp with hLp | ⟨-, hLp⟩
      · exact hP dK dL hdK hdL hKp hLp
      · exact absurd hKp (not_planarAt_of_halfPlanarAt hLp)
    · rcases hLp with hLp | ⟨hdL', hLp⟩
      · exact absurd hLp (not_planarAt_of_halfPlanarAt hKp)
      · exact hH dK dL hdK hdL hdK' hdL' hKp hLp
  · exact ⟨L, ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ => rfl,
      Set.image_id L⟩, rfl, isGeneralAt_of_notMem M K hpL⟩

end MarkedSurface
