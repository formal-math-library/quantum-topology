/-
The bound of Hass, Lagarias and Pippenger on a normal spanning disc of the unknot: statement.
-/
import Canon.NormalSurface.Basic
import Canon.Manifold3.EssentialDisc
import Canon.Knot.Exterior
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Diagram.KnotImage
import Canon.Diagram.Code
import Canon.Complexity.Basic
import Canon.Triangulation.Code

/-!
# A normal spanning disc of the unknot with small coordinates

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)` and a knot is a subset `K` of it.
An exterior of `K` is a subset `E` of the sphere with `Knot.IsExterior K E`: the complement of an
open regular neighbourhood of `K`, a compact 3-manifold whose boundary is a torus.  The subsets
that have an exterior are the tame knots.  The knot `K` is the unknot when it is ambient isotopic
to the great circle `Knot.sphereUnknot`.

If `K` is the unknot, every triangulation of an exterior of `K` with `t` tetrahedra has a spanning
disc that is a normal surface, whose vector of normal coordinates is the least integral point of an
extreme ray of the Haken cone, with all coordinates at most `2 ^ (7 * t - 1)`.  Moreover a knot
diagram of `K` with `n` crossings yields, in time polynomial in `n`, a triangulation of the
exterior of `K` with at most `C * (n + 1)` tetrahedra, for an absolute constant `C`.
-/

open Metric

namespace NormalSurface

/-- The theorem of Hass, Lagarias and Pippenger on spanning discs of the unknot.

(1) Let `K` be a tame knot in the 3-sphere and `E` an exterior of `K`, the complement of an open
regular neighbourhood of `K`.  Suppose that `K` is the unknot, that is, ambient isotopic to the
great circle `Knot.sphereUnknot`, and let `T` be a triangulation of `E`, with `t` tetrahedra.
Then `E` contains an essential disc `D`, that is a spanning disc, which is a normal surface of
`T`, whose normal coordinates form a minimal vertex solution of the Haken cone of `T`, and each of
whose normal coordinates is at most `2 ^ (7 * t - 1)`, hence has at most `7 * t` binary digits.

(2) There are a constant `C` and a function `f` from link diagram codes to words, computable in
time polynomial in the length of the code, such that whenever `P` is a knot diagram, with `n`
crossings, of a tame knot `K` in the 3-sphere and `E` is an exterior of `K`, the word `f P` is the
code of a triangulation of `E` with at most `C * (n + 1)` tetrahedra.  The code of a knot diagram
is no longer than a polynomial in its number of crossings, so on knot diagrams `f` is computed in
time polynomial in `n`.

Convention: a tame knot is a subset `K` of the 3-sphere that has an exterior `E`; only tame knots have one. The algorithm is a function `f` on all link diagram codes; its values on codes that are not knot diagrams are not constrained.

Catalogue: qt-thm-newst-147
First proved or stated (we believe): Jaco–Tollefson (1995), Algorithms for the complete decomposition of a closed 3-manifold; Hass–Lagarias–Pippenger (1999), The computational complexity of knot and link problems. -/
theorem exists_vertex_spanning_disc_and_polynomial_triangulation :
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
  sorry

end NormalSurface
