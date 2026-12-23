/-
Witness surfaces of open and closed pieces of 3-manifolds.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.TopologicalHaken

/-!
# Witness surfaces of pieces

## Main results

* `NormalSurfaces.Haken.Hierarchy.isWitness_image_of_isOpenEmbedding`.
-/

open Set Function Topology Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- A witness surface of an open and closed piece of a 3-manifold is one of the manifold. -/
theorem isWitness_image_of_isOpenEmbedding {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {f : M → N} {S : Set M} (h : IsTopologicalHaken.IsWitness S) (hf : IsOpenEmbedding f)
    (hc : IsClosed (range f)) (hN : TopManifold.IsTopologicalManifold 3 N) :
    IsTopologicalHaken.IsWitness (f '' S) :=
  ⟨h.1.image_of_isOpenEmbedding hf hc, h.2.1.image_of_isOpenEmbedding hf,
    h.2.2.image_of_isOpenEmbedding hf hc hN⟩

end NormalSurfaces.Haken.Hierarchy
