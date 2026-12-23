/-
Jaco and Oertel: Haken manifolds can be recognised.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Recognition
import Canon.Manifold3.TopologicalHaken.Proofs.SummandTraces
import Canon.Manifold3.TopologicalHaken.Statements

/-!
# Recognition of Haken manifolds

Two searches decide whether a triangulated irreducible 3-manifold is Haken.

## Main results

* `Manifold3.exists_algorithm_isPi1Haken_proved`: being Haken is decidable.
-/

namespace Manifold3

/-- **Jaco–Oertel**: being Haken is decidable among triangulated irreducible 3-manifolds.

Route: with boundary, being Haken is having a component of the boundary that is no sphere
(`isPi1Haken_iff_hasExactSidesList`); without, a class of integral cohomology makes the manifold
Haken (`isPi1Haken_of_classTest`).  Otherwise, as for Jaco and Oertel, an injective surface is
straightened to normal coordinates (`exists_isLeastDeveloping_of_isPi1Haken`) and some candidate
in a computable box is injective (`exists_injective_candidate_of`).  Departures: two searches run
side by side in place of one procedure (`exists_algorithm_isPi1Haken_of`); the candidates are all
solutions in the box and their doubles, not fundamental or vertex surfaces; that one of
them is injective comes from least developing coordinates, regluing along traces in the lift to the
universal cover (`twins_and_traces_of_leastDefect`), not from least weight; and a candidate is
tested by odd discs in towers of double covers of its sides, not by Haken's search for compressing
discs among the normal surfaces of the sides (`hakenCandidateTest`): a surface that is not injective
compresses into a side by the loop theorem (`exists_not_isPi1Injective_end`), and then a disc is in
a tower of that side (`exists_listDiscTest_of_candidateCut`). -/
theorem exists_algorithm_isPi1Haken_proved :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c) →
        ConnectedSpace (tetrahedraSpace c) →
        Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)) →
        IsIrreducible (tetrahedraSpace c) →
        ∃ b : Bool, b ∈ f c ∧ (b = true ↔ IsPi1Haken (tetrahedraSpace c)) :=
  NormalSurfaces.Haken.exists_algorithm_isPi1Haken_of_summands fun hin =>
    NormalSurfaces.Haken.twins_and_traces_of_leastDefect hin

end Manifold3
