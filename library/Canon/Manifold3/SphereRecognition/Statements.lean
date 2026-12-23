/-
Recognition of the 3-sphere: statements.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Topology.PiecewiseLinear.PartialGluing
import Canon.Complexity.Decision
import Mathlib.Computability.Partrec
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The 3-sphere recognition problem

The 3-sphere is decidable among triangulated closed 3-manifolds, and the recognition problem for
gluing data of tetrahedra lies in NP.
-/

open Computability Metric

namespace Manifold3

/-- Rubinstein–Thompson: there is an algorithm that, given the number of labels and the list of
tetrahedra of a triangulated closed 3-manifold, halts and answers whether the manifold is
homeomorphic to the 3-sphere.  On other inputs nothing is required of it.

Convention: an algorithm is a partial recursive function of the encodings, which is the same as one computed by a Turing machine; the answer YES is `true` and NO is `false`.

Catalogue: qt-thm-w-decidability-of-3-sphere-recognition-rubinsteint
First proved or stated (we believe): Rubinstein (1995), An algorithm to recognize the 3-sphere [first proof, in lectures in 1992]; Thompson (1994), Thin position and the recognition problem for S^3 [different proof]. -/
theorem exists_algorithm_sphere_recognition :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), IsTriangulatedClosedManifold c →
        ∃ b : Bool, b ∈ f c ∧
          (b = true ↔
            Nonempty (tetrahedraSpace c ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  sorry

/-- Schleimer, Ivanov: recognising the 3-sphere lies in NP.  The instances are all finite words
over the alphabet of the codes of gluing data, measured by their lengths; the positive ones are
the words that write data whose space is homeomorphic to the 3-sphere.  Words that write no data,
and data whose space is not a closed manifold, are thereby negative.

Convention: a space homeomorphic to the 3-sphere is a compact 3-manifold without boundary, so this is not repeated.

Catalogue: qt-thm-w-recognising-the-3-sphere-is-in-np
First proved or stated (we believe): Schleimer (2004), Sphere recognition lies in NP [first proof]; Ivanov (2008), The computational complexity of basic decision problems in 3-dimensional topology [different proof]. -/
theorem inNP_sphere_recognition :
    Complexity.InNP (id : List Γ' → List Γ') List.length
      {w | ∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧
        Nonempty (G.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :=
  sorry

end Manifold3
