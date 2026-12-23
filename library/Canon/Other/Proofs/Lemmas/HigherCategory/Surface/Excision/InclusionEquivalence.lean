import Canon.Other.Proofs.HigherCategory.Surface.Tuple
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.EquivalenceEdge

/-!
# Inclusions of surfaces invertible up to isotopy

An inclusion of tuples of open subsets of a surface with an inverse up to one-parameter families of
embeddings starting at the identities goes to an equivalence of tuples of surfaces.

## Main results

* `Canon.SurfaceTuple.isEquivalenceEdge_chainSimplex`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped Manifold ContDiff

namespace Canon.SurfaceTuple

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanQuadrant 2) M]
  [IsManifold surfaceModel ∞ M] {k : SurfaceStructureKind} (σ : SurfaceStructure M k)

/-- The edge of tuples of surfaces of an inclusion is that of its family of embeddings. -/
theorem chainSimplex_eq_coherentEdge (c : ComposableArrows (SurfaceTuple M) 1) :
    chainSimplex σ (m := op ⦋1⦌) c = coherentEdge (C := LabelledSurface k c.right.obj.index)
      (chainInclusion σ c (Fin.zero_le (1 : Fin 2)) 0) :=
  edge_ext rfl rfl (heq_of_eq (edgeMap_coherentEdge (C := LabelledSurface k c.right.obj.index)
    (chainInclusion σ c (Fin.zero_le (1 : Fin 2)) 0)).symm)

/-- An inclusion with an inverse up to families from the identities gives an equivalence. -/
theorem isEquivalenceEdge_chainSimplex (c : ComposableArrows (SurfaceTuple M) 1)
    (b : SurfaceEmbeddingFamily ((c.obj 1).pushed σ (c.map (homOfLE (Fin.le_last _))).hom.1)
      ((c.obj 0).pushed σ (c.map (homOfLE (Fin.le_last _))).hom.1) 0)
    (h : SSet.Edge (X := surfaceEmbeddingSpace _ _) (SurfaceEmbeddingFamily.id _ 0)
      ((chainInclusion σ c (Fin.zero_le (1 : Fin 2)) 0).comp b))
    (h' : SSet.Edge (X := surfaceEmbeddingSpace _ _) (SurfaceEmbeddingFamily.id _ 0)
      (b.comp (chainInclusion σ c (Fin.zero_le (1 : Fin 2)) 0))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (chainSimplex σ (m := op ⦋1⦌) c)) := by
  rw [chainSimplex_eq_coherentEdge σ c]
  exact coherentNerve.isEquivalenceEdge_coherentEdge (C := LabelledSurface k c.right.obj.index)
    (chainInclusion σ c (Fin.zero_le (1 : Fin 2)) 0) b h h'

end Canon.SurfaceTuple
