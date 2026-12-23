/-
Mod 2 Khovanov homology of Conway mutants of oriented links.
-/
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology

/-!
# Khovanov homology of mutant links where `2 = 0`

A Conway mutant of an oriented link with any number of components is isotopic to a turned pair,
so the two links have the same Khovanov homology over every ring in which `2 = 0`, taken from any
oriented diagrams.  The turn may exchange arcs of different components.

* `StandardForms.EvenMutation.nonempty_linearEquiv_of_isMutant`.
-/

open scoped Manifold

universe u

namespace StandardForms.EvenMutation

/-- An oriented link of the sphere and a Conway mutant of it have isomorphic Khovanov homology in
every bidegree over a ring in which `2 = 0`, whatever the number of components. -/
theorem nonempty_linearEquiv_of_isMutant (R : Type u) [CommRing R] (h2 : (2 : R) = 0) {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsMutant L') {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ) :
    Nonempty (KhovanovB.homology R D o i j ≃ₗ[R] KhovanovB.homology R D' o' i j) := by
  obtain ⟨M, M', hL, hL', ⟨T⟩⟩ := h.exists_turnedPair
  exact T.nonempty_evenHomologyEquiv hL hL' R h2 hD hD' i j

end StandardForms.EvenMutation
