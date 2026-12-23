/-
Decomposed cylinders whose ends are carried by a triangulation.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.PolytopeDecomposition

/-!
# Cylinders with carried ends

The complexes on the way from one triangulation of a cylinder to another one have vertices with
carriers in a triangulation `T`.  The ends of a cylinder decomposed in this way need not be drawn
straight: it is enough that every 2-cell lies in the simplex of `T` that carries its corners.

## Main definitions

* `TuraevViro.DecomposedCylinder.IsCarried`
-/

namespace TuraevViro

open BordismPresentation.StringNet Set
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- The 2-cells at the ends of the decomposed cylinder `X` lie in simplices of the triangulation
`T`.  The dart `x` of an end belongs to the triangle `out x`, and `car` gives the carrier of a
vertex.  A dart at the height `0` has this triangle on its right. -/
structure DecomposedCylinder.IsCarried (X : DecomposedCylinder σ)
    (T : TriangulationB (S × Icc (0 : ℝ) 1)) {U : Type*} (car : U → Finset (Fin T.numVertices))
    (out : X.D ⊕ X.D' → U × U × U) : Prop where
  source_cell : ∀ x, (fun z => (X.source.cell (X.M.face (X.M.flip x)) z, 0)) '' unitSquare ⊆
    T.simplex (car (out (.inl x)).1 ∪ car (out (.inl x)).2.1 ∪ car (out (.inl x)).2.2)
  target_cell : ∀ x, (fun z => (X.target.cell (X.M'.face x) z, 1)) '' unitSquare ⊆
    T.simplex (car (out (.inr x)).1 ∪ car (out (.inr x)).2.1 ∪ car (out (.inr x)).2.2)

end TuraevViro
