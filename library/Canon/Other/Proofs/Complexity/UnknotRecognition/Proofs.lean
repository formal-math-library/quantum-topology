import Canon.Other.Proofs.Complexity.UnknotRecognition
import Canon.Other.Proofs.Complexity.Verifier
import Canon.Other.Proofs.Lemmas.Complexity.CrossingVerifier
import Canon.Other.Proofs.Lemmas.Complexity.UnknottingInNP

/-!
# Proofs: the complexity of recognising the unknot
-/

namespace Canon.Complexity

/-- The unknotting problem is in NP.

Route: the published certificate is kept: a vertex solution of the matching equations with the
Euler characteristic of a disc and odd on a meridian. What the published proof cites is replaced
as follows.
* The straight-line drawing and the twice subdivided triangulation: the certificate holds a layout
  of the code (`UnorientedDiagram.IsPlanar.exists_isValid_layout`), whose lattice polygon has the
  knot of the code as its type (`UnorientedDiagram.Layout.IsValid.exists_knot_type_eq`), and the
  exterior is the Kuhn triangulation of the grid cells off its tube
  (`IsLatticePolygon.isPseudoManifold_exterior`). Its size is polynomial, not linear.
* An unknot has an essential disc in the exterior: a spanning disc of the polygon in general
  position gives a pattern of points and arcs mod 2 (`IsLatticePolygon.exists_isSpanning`).
* Haken's Hauptsatz: `TetraComplex.coord_ofVector`, `TetraComplex.isReduced_ofVector` and
  `TetraComplex.Pattern.IsReduced.isEmbedded_disc`.
* Haken's additivity lemma and the connectivity of fundamental surfaces:
  `TetraComplex.Pattern.IsReduced.isConnected_of_indecomposable`.
* The vertex surface theorem of Jaco and Tollefson: `TetraComplex.exists_vertex_isSpanning`,
  proved on patterns, without incompressible surfaces.
* A connected surface with boundary and Euler characteristic one is a disc:
  `TetraComplex.Pattern.IsConnected.isAcyclic_iff_eulerChar_eq_one`; its count of Euler
  characteristic is `NormalDisc.two_mul_eulerChar_ofVector`.
* An essential disc unknots the knot: `IsLatticePolygon.isUnknot_of_isVertexDisc`.
* The bound on vertex solutions by Hadamard's inequality: the vertex is checked with multipliers
  of the equations, short by Cramer's rule (`NormalDisc.exists_certificate`).
* Time bounded by the crossings alone: a verifier that reads a bounded part of the code and of the
  certificate (`exists_verifier_numCrossings_of_mem_NP`). -/
theorem unknotting_mem_NP_proved :
    unknottingLanguage ∈ NP ∧
      ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
        ∀ D : UnorientedDiagram, D.IsPlanar →
          (∀ y, ∃ b, GivesVerdictWithin M D.code y b (p.eval D.numCrossings)) ∧
          (D.IsUnknotted ↔
            ∃ y, GivesVerdictWithin M D.code y true (p.eval D.numCrossings)) := by
  obtain ⟨M, p, hM⟩ :=
    exists_verifier_numCrossings_of_mem_NP (fun _ hD => hD.1) unknottingLanguage_mem_NP
  exact ⟨unknottingLanguage_mem_NP, M, p, fun D _ => hM D⟩

end Canon.Complexity
