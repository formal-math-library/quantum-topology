/-
The quantum trace of the model triangle.
-/
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.QuantumTrace.SLn.TriangleFunctional
import Canon.Lemmas.Skein.SLnTriangle.ModelBand
import Canon.Lemmas.Skein.SLnTriangle.SimpleArcImage
import Canon.QuantumTrace.SLn.TriangleMap

/-!
# The quantum trace of the model triangle

The algebra map of the images under a band model of the model triangle takes on the simple arcs at
the corners the values that Lê and Yu's quantum trace of the triangle prescribes.

## Main results

* `SLnTriangle.isSLnTriangleMap_of_triangleImage`: a map with the images as values is the quantum
  trace of the triangle.
* `SLnTriangle.exists_isSLnTriangleMap`: the quantum trace of the model triangle exists.
-/

open scoped Manifold ContDiff
open Surface SLnSkein Skein Skein.SLnTriangle

noncomputable section

universe u

namespace SLnTriangle

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **A map with the images of webs as values is the quantum trace of the triangle.** -/
theorem isSLnTriangleMap_of_triangleImage (hn : 0 < n) (w : Rˣ) {D : Type u} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] [T2Space D] {E : Type*}
    {τ : IdealTriangulation D Unit E} {o : Manifold.Orientation (𝓡∂ 2) D}
    (hτ : τ.IsSmooth (𝓡∂ 2) o) (hside : Function.Injective (τ.side ()))
    {ι : D → EuclideanHalfSpace 2} (hι : IsBandModel o ι)
    (hband : ∀ x ∈ (𝓡∂ 2).boundary D, ∀ k,
      x ∈ τ.edgeSet (τ.side () k) ↔ bandValue ((ι x).1 1) = sideBand k)
    {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε)
    {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : let z := fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () k)
      ∀ W, φ (StatedSLnSkein.mk o R (w ^ n) W) =
        hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) W) :
    IsSLnTriangleMap w τ () φ := by
  refine FurtherNotions.SLnTriangleMap.iff_hasArcValues.2
    ⟨hτ, fun p q h => Prod.ext rfl (hside h), fun a s t W => ?_⟩
  rw [hφ]
  exact triangleImage_of_isSimpleArc hι hside hband hn hε a s t W

/-- **The quantum trace of the model triangle**: for an evaluation of the half-plane a band model
and an algebra map whose values are the images, which is the quantum trace. -/
theorem exists_isSLnTriangleMap (hn : 2 ≤ n) (w : Rˣ)
    {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε) :
    let τ := ModelTriangle.triangulation.{u}
    let z := fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () k)
    ∃ (ι : ModelTriangle.{u} → EuclideanHalfSpace 2)
      (hι : IsBandModel ModelTriangle.orientation ι)
      (φ : StatedSLnSkein n ModelTriangle.orientation R (w ^ n) →ₐ[R]
        FockGoncharovTorus R w τ n),
      (∀ x ∈ (𝓡∂ 2).boundary ModelTriangle.{u}, ∀ k,
        x ∈ τ.edgeSet (τ.side () k) ↔ bandValue ((ι x).1 1) = sideBand k) ∧
      (∀ W, φ (StatedSLnSkein.mk ModelTriangle.orientation R (w ^ n) W) =
        hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) W) ∧
      IsSLnTriangleMap w τ () φ := by
  intro τ z
  have := τ.t2Space
  have hside : Function.Injective (τ.side ()) := fun _ _ h => h
  obtain ⟨ι, hι, hband⟩ := exists_isBandModel.{u}
  obtain ⟨φ, hφ⟩ := exists_algHom_triangleTorus hn w τ hside hι hε
  exact ⟨ι, hι, φ, hband, hφ,
    isSLnTriangleMap_of_triangleImage (by omega) w ModelTriangle.isSmooth_triangulation hside hι
      hband hε hφ⟩

end SLnTriangle
