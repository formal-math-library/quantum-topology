/-
The algebra map of the triangle into its Fock–Goncharov torus.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerInstances
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Canon.Lemmas.Skein.SLnTriangle.Descent

/-!
# The functional of the triangle

The values of the arcs at two corners of a triangle in its torus are values at corners that exchange
with each other, so the images of webs under a band model of the triangle are the values of an
algebra map into the torus.

## Main results

* `SLnTriangle.exists_algHom_triangleTorus`: the algebra map.
-/

open scoped Manifold ContDiff
open Surface SLnSkein Skein Skein.SLnTriangle

noncomputable section

universe u

namespace SLnTriangle

/-- **The images of the webs of a triangle in its torus are the values of an algebra map.** -/
theorem exists_algHom_triangleTorus {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ)
    {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] [T2Space D] {E : Type*} (τ : IdealTriangulation D Unit E)
    (hside : Function.Injective (τ.side ())) {o : Manifold.Orientation (𝓡∂ 2) D}
    {ι : D → EuclideanHalfSpace 2} (hι : IsBandModel o ι)
    {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε) :
    let z := fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () k)
    ∃ φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n,
      ∀ W, φ (StatedSLnSkein.mk o R (w ^ n) W) =
        hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) W := by
  intro z
  have hn' : 0 < n := by omega
  have hz : IsQuiverFamily n w z := isQuiverFamily_triangleExponent w τ ()
    (fun g => Subsingleton.elim g ()) (τ.smallVertex_injective hside)
  exact hι.exists_algHom_triangleImage hn hε (isCorner_firstCornerArcs hz hn')
    (isCorner_lastCornerArcs hz hn') (isQMatrix_firstCornerArcs hz hn')
    (isQMatrix_lastCornerArcs hz hn') (isExchange_cornerArcs hz hn')

end SLnTriangle
