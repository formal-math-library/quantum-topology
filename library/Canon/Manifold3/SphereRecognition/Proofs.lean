/-
Recognition of the 3-sphere: proofs.
-/
import Canon.Manifold3.SphereRecognition.Proofs.Algorithm
import Canon.Manifold3.SphereRecognition.Proofs.Certificates
import Canon.Manifold3.SphereRecognition.Statements
import Canon.NormalSurfaces.Closing.Proofs.Sphere
import Canon.NormalSurfaces.Crushing.Proofs.Step
import Canon.NormalSurfaces.ZeroEfficient.Proofs.AlmostNormalGivesSphere
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereContainsAlmostNormal

/-!
# Recognising the 3-sphere: proofs

## Main results

* `Manifold3.exists_algorithm_sphere_recognition_proved`: the 3-sphere is decidable.
* `Manifold3.inNP_sphere_recognition_proved`: recognising the 3-sphere lies in NP.
-/

open Computability Metric

namespace Manifold3

/-- Rubinstein–Thompson: the 3-sphere is recognised by an algorithm.

Route: the listed tetrahedra are glued to a gluing with homeomorphic space
(`NormalSurfaces.exists_gluing_of_isTriangulatedClosedManifold`), which is crushed along normal
spheres that are no vertex links until none is left (`NormalSurfaces.crushLoop_spec`, from the
theorem of Jaco and Rubinstein on one step, `NormalSurfaces.isSoundStep`).  A piece left over is a
sphere exactly when it has an almost normal sphere: one direction is
`NormalSurfaces.homeomorph_sphere_of_almostNormal_sphere_proved`, the other, Thompson's theorem, is
`NormalSurfaces.exists_octagonal_sphere_of_homeomorph_sphere`.  Such a sphere is found among the
bounded coordinates
(`TetrahedralGluing.IsCellDictionary.sphereSearch_eq_true_iff`).  Departures: crushing takes the
place of a maximal family of disjoint normal spheres (Kneser, Haken) and of the description of the
pieces between them, a sweep by growing sets of vertices (`NormalSurfaces.exists_linked_top`) that
of thin position and its incompressible thin spheres; the homology is replaced by the exactness of
the edge cocycles modulo two and three, the orientability by signs of the tetrahedra, and a piece
with two vertices has a tubed sphere (`NormalSurfaces.exists_almostNormal_sphere_of_two_vertices`),
so that the search is for octagons alone. -/
theorem exists_algorithm_sphere_recognition_proved :
    ∃ f : ℕ × List (List ℕ) →. Bool, Partrec f ∧
      ∀ c : ℕ × List (List ℕ), IsTriangulatedClosedManifold c →
        ∃ b : Bool, b ∈ f c ∧
          (b = true ↔
            Nonempty (tetrahedraSpace c ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  NormalSurfaces.exists_algorithm_sphere_recognition_of NormalSurfaces.isSoundStep
    ⟨@NormalSurfaces.homeomorph_sphere_of_almostNormal_sphere_proved,
      fun g _ hM _ hN hv h =>
        NormalSurfaces.exists_octagonal_sphere_of_homeomorph_sphere g hM hN hv h⟩

/-- **Schleimer, Ivanov: recognising the 3-sphere lies in NP.**

Route: Schleimer's proof guesses short normal and almost normal spheres, crushes along the former
and follows the normalisation of the latter.  Here too a certificate is a chain of crushings
(`NormalSurfaces.exists_sphereChain`), which is read in polynomial time
(`NormalSurfaces.inNP_sphere_of_chains`).  For the results that the cited proof takes from others:

* where normal spheres other than the vertex links exist, one of them is short: a union of spheres
  that does not close has an extreme crushing sphere, or a component with one vertex whose only
  normal sphere is the link (`NormalSurfaces.exists_extreme_crushingSphere_or_component`), and
  extreme solutions have coordinates of short binary length
  (`NormalSurfaces.IsExtremeSolution.apply_le_factorial`);
* a crushing step keeps being a union of spheres both ways (`NormalSurfaces.isSoundStep`);
* a 3-sphere with one vertex and no normal sphere but the link has an almost normal sphere, which
  is Thompson's theorem (`NormalSurfaces.exists_octagonal_sphere_of_homeomorph_sphere`).

Departures: the octagonal sphere is not normalised.  The tetrahedron with the octagon is subdivided,
which makes the sphere normal, and is crushed in turn (`NormalSurfaces.exists_octagon_descent`).
The chain ends at gluings that close: a growth of spent faces reaches every edge, so that each
component is two balls with one sphere (`NormalSurfaces.isSphereUnion_of_closes`).  Where the cited
proof counts the components of a surface by counting orbits of pairings, a step here carries a
witness modulo a number that its solution is extreme, which gives connectedness
(`NormalSurfaces.isExtremeSolution_of_certificate`, `NormalSurfaces.exists_isStepList`).  Where it
computes the homology, a step carries witnesses that the edge cocycles modulo two and three are
exact (`NormalSurfaces.exists_exactnessCertificate`). -/
theorem inNP_sphere_recognition_proved :
    Complexity.InNP (id : List Γ' → List Γ') List.length
      {w | ∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧
        Nonempty (G.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :=
  NormalSurfaces.inNP_sphere_recognition_of NormalSurfaces.isSoundStep
    (fun _ h hM hC => NormalSurfaces.isSphereUnion_of_closes h hM hC)
    fun g _ hM _ hN hv h =>
      NormalSurfaces.exists_octagonal_sphere_of_homeomorph_sphere g hM hN hv h

end Manifold3
