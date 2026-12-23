/-
Recognising the 3-sphere lies in NP, from the theorems on crushing, closing and octagons.
-/
import Canon.NormalSurfaces.Certificate.Proofs.OctagonStep
import Canon.NormalSurfaces.Complexity.Proofs.SphereVerifier
import Canon.NormalSurfaces.Manifold.Proofs.ManifoldList

/-!
# Short certificates of 3-spheres

A word is accepted with the bits of a chain of crushings and subdivisions to a gluing that
closes.  Such chains are short, and they certify a sphere.

## Main result

* `NormalSurfaces.inNP_sphere_recognition_of`: the theorem, from the soundness of a crushing step,
  the sphericity of gluings that close and the octagonal sphere of a sphere with one vertex.
-/

open Computability Metric TetrahedralGluing

namespace NormalSurfaces

/-- **Recognising the 3-sphere lies in NP**, from the theorems on crushing, closing and
octagons. -/
theorem inNP_sphere_recognition_of (hstep : IsSoundStep)
    (hclose : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      TopManifold.IsClosedManifold 3 h.space → Closes h → IsSphereUnion h.space)
    (hoct : ∀ {k : ℕ} (c : TetrahedralGluing (Fin k)) [ConnectedSpace c.space],
      TopManifold.IsClosedManifold 3 c.space → Nonempty (TopManifold.Orientation 3 c.space) →
      (∀ S : Set c.space, c.IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, c.IsVertexLink v S) →
      (∀ p q : Fin k × Fin 4, c.vertex p.1 p.2 = c.vertex q.1 q.2) →
      Nonempty (c.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      ∃ S : Set c.space, c.IsOctagonalAlmostNormalSurface S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Complexity.InNP (id : List Γ' → List Γ') List.length
      {w | ∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧
        Nonempty (G.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} := by
  refine inNP_sphere_of_chains hstep (fun _ h => isManifoldList_iff_isClosedManifold h) hclose
    fun n g ⟨e⟩ => ?_
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  exact exists_sphereChain hstep hoct g
    ((TopManifold.isClosedManifold_sphere 3).of_homeomorph e.symm)
    ((isSphereUnion_iff_of_connectedSpace.2 ⟨Homeomorph.refl _⟩).of_homeomorph e.symm)

end NormalSurfaces
