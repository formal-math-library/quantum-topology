/-
The SLn quantum trace of disjoint triangles in terms of arcs.
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.TriangleTraceArcs
import Canon.QuantumTrace.SLn.Trace

/-!
# The `SLₙ` quantum trace and the arcs of triangles

On a disjoint union of ideal triangles a quantum trace sends the arcs around the corners to the
entries of the quantum transport matrices.

## Main results

* `Skein.IsSLnQuantumTrace.hasArcValues`: the values on the arcs.
* `Skein.IsSLnQuantumTrace.isSLnTriangleMap`: a quantum trace is the triangle map on each triangle.
-/

open scoped Manifold ContDiff

universe u v t

namespace Skein.IsSLnQuantumTrace

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  (hTr : IsSLnQuantumTrace n w Tr) {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {F : Type v} {E : Type t} [Fintype F]
  {τ : Surface.IdealTriangulation D F E} (hτ : τ.IsSmooth (𝓡∂ 2) o)
  (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F)

include hTr hinj

/-- On a disjoint union of ideal triangles a quantum trace has the values of the quantum transport
matrices on the arcs around the corners. -/
theorem hasArcValues : IsSLnTriangleMap.HasArcValues w τ f (Tr D o F E τ hτ) :=
  let ⟨_, hn, h⟩ := hTr
  (FurtherTheorems.SLnQuantumTrace.forall_hasArcValues_iff hn hτ hinj).2 (h D o F E τ hτ hinj) f

/-- On a disjoint union of ideal triangles a quantum trace is the triangle map on each of them. -/
theorem isSLnTriangleMap : IsSLnTriangleMap w τ f (Tr D o F E τ hτ) :=
  FurtherNotions.SLnTriangleMap.iff_hasArcValues.2 ⟨hτ, hTr.hasArcValues hτ hinj f⟩

end Skein.IsSLnQuantumTrace
