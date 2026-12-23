/-
A smooth surface with boundary of type `(g, n, p)` is orientable.
-/
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Surfaces of finite type are orientable

The predicate `Surface.IsOfType S g n p` is topological: it asks for a homeomorphism of `S` with
a subspace of the standard closed surface of genus `g`.  This file shows that it implies
orientability in the differentiable sense: every structure of `C¹` surface with boundary on a
space of type `(g, n, p)` is orientable (`Manifold.IsOrientableB`), because the standard surface
is oriented by its outward normal and orientability passes along continuous injections of
surfaces (`Manifold.IsOrientableB.of_continuous_injective`).

## Main result

* `Surface.IsOfType.isOrientable`: a `C¹` surface with boundary of type `(g, n, p)` is
  orientable.
-/

open scoped Manifold ContDiff

namespace Surface

/-- **A surface of finite type is orientable.**  A topological space of type `(g, n, p)`, with
any structure of `C¹` surface with boundary, is orientable: it maps continuously and injectively
into the standard closed surface of genus `g`, which is oriented. -/
theorem IsOfType.isOrientable {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F] {g n p : ℕ}
    (h : IsOfType F g n p) : Manifold.IsOrientableB (𝓡∂ 2) F := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
  have : IsManifold (𝓡 2) 1 (standard g) := IsManifold.of_le (n := ∞) (by simp)
  exact Manifold.IsOrientableB.of_continuous_injective (I' := 𝓡 2)
    (f := fun x => (e x : standard g)) (continuous_subtype_val.comp e.continuous)
    (fun x y hxy => e.injective (Subtype.ext hxy)) ⟨standardOrientation g⟩

end Surface
