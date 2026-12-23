import Canon.Other.Proofs.HigherCategory.Surface.Tuple

/-!
# Values of composites and inclusions of families of embeddings

The points and homotopies of framings of composites and of inclusions of tuples, as equations, so
that they can be rewritten without unfolding the unions of parts.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace SurfaceEmbeddingFamily

variable {k : SurfaceStructureKind} {X : SegalGamma} {l : ℕ}

theorem comp_apply {A B C : LabelledSurface k X} (f : SurfaceEmbeddingFamily A B l)
    (g : SurfaceEmbeddingFamily B C l) (p : TopologicalSimplex l × A.support) :
    (f.comp g).toFun p = g.toFun (p.1, f.toFun p) :=
  rfl

theorem homotopy_comp_apply {A B C : LabelledSurface .framed X} (f : SurfaceEmbeddingFamily A B l)
    (g : SurfaceEmbeddingFamily B C l) (q : (TopologicalSimplex l × A.support) × unitInterval) :
    (f.comp g).homotopy q = g.homotopy ((q.1.1, f.toFun q.1), q.2) * f.homotopy q :=
  rfl

end SurfaceEmbeddingFamily

theorem SurfaceTuple.homotopy_inclusion_apply {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanQuadrant 2) M] [IsManifold surfaceModel ∞ M] {Y : SegalGamma}
    (σ : SurfaceStructure M .framed) {T T' : SurfaceTuple M} (g : T ⟶ T')
    (f : T'.obj.index ⟶ Y) {f₀ : T.obj.index ⟶ Y} (h : f₀ = g.hom.1 ≫ f) {l : ℕ}
    (q : (TopologicalSimplex l × (T.pushed σ f₀).support) × unitInterval) :
    (SurfaceTuple.inclusion σ g f h l).homotopy q = 1 :=
  rfl

end Canon
