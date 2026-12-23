/-
A normal spanning disc of the unknot with small coordinates: the proof.
-/
import Canon.Bridge.Proofs.Complexity.DiagramCodeTranslation
import Canon.Bridge.Proofs.NormalSurface.DiagramTriangulationCode
import Canon.Bridge.Proofs.NormalSurface.VertexSpanningDisc
import Canon.NormalSurface.SpanningDisc.Statements

/-!
# A normal spanning disc of the unknot with small coordinates: proof

The two halves of the theorem of Hass, Lagarias and Pippenger are put together from
`NormalSurface.exists_vertex_spanning_disc` and `Diagram.PD.exists_inFP_triangulation_code`.
-/

open Metric

namespace NormalSurface

/-- The theorem of Hass, Lagarias and Pippenger on spanning discs of the unknot.

Route: (1) The source takes the disc from the vertex surface theorem of Jaco and Tollefson and
bounds its coordinates by Cramer's rule and Hadamard's inequality (Lemma 6.1). Here the disc is
that of `Canon.exists_vertex_normal_spanning_disc_proved`: a disc with essential rim from the loop
theorem, cut by the triangulation to a pattern of points on the edges, of which one of least
weight gives a vertex solution and its normal disc; it is carried to the exterior and the
triangulation given by `NormalSurface.exists_vertex_spanning_disc`, and the bound is the source's
(`NormalSurface.IsMinimalVertexSolution.le_two_pow`). (2) The source draws the diagram with
straight edges, thickens it to a polyhedron and subdivides. Here the word of the diagram is turned
into its code on bit strings (`Complexity.exists_polyFunOn_toUnoriented_code`), a greedy layout
gives straight runs in the lattice, the complement of boxes about them is cut into prisms and
cones (`Canon.RunTube.exists_triangulation_exterior`), which triangulate every exterior of the
knot (`Diagram.PD.IsDiagramOfKnot.exists_triangulationB_faceList`), and the faces are written in
lexicographic order without repetition (`Complexity.inFP_listedFaceCode`). Departures: parities
of crossings with edges stand in for the homology class of the rim, the surfaces are handled as
patterns, and the layout and prisms replace the planar embedding and the subdivided
polyhedron. -/
theorem exists_vertex_spanning_disc_and_polynomial_triangulation_proved :
    (∀ K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsExterior K E →
      Knot.AmbientIsotopic K Knot.sphereUnknot →
      ∀ T : TriangulationB ↥E,
        ∃ D : Set ↥E,
          Manifold3.IsEssentialDisc D ∧
          T.IsNormalSurface D ∧
          NormalSurface.IsMinimalVertexSolution (NormalSurface.hakenCone T.complex)
            (fun i => (T.normalCoord D i : ℤ)) ∧
          ∀ i, T.normalCoord D i ≤ 2 ^ (7 * Nat.card
              {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} - 1) ∧
            Nat.size (T.normalCoord D i) ≤ 7 * Nat.card
              {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) ∧
    ∃ (C : ℕ) (f : Diagram.PD → List Computability.Γ'),
      (∃ q : Polynomial ℕ, ∀ (P : Diagram.PD) (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        P.IsDiagramOfKnot K → P.code.length ≤ q.eval P.numCrossings) ∧
      Complexity.InFP Diagram.PD.code id f ∧
      ∀ (K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (P : Diagram.PD),
        Knot.IsExterior K E → P.IsDiagramOfKnot K →
        ∃ T : TriangulationB ↥E, T.code = f P ∧
          Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} ≤
            C * (P.numCrossings + 1) :=
  ⟨fun _ _ hE hK T => exists_vertex_spanning_disc hE hK T,
    Diagram.PD.exists_inFP_triangulation_code Complexity.exists_polyFunOn_toUnoriented_code⟩

end NormalSurface
