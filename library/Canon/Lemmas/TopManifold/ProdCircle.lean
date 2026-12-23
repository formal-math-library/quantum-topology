/-
The product of a surface without boundary and the circle is a 3-manifold.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

/-!
# Products with the circle

* `TopManifold.isTopologicalManifold_prod_circle`: for a second countable Hausdorff space `X` in
  which every point has a neighbourhood homeomorphic to an open subset of the plane, `X × S¹` is
  a 3-manifold.
* `TopManifold.isTopologicalManifold_complex_prod_circle`: the open solid torus `ℂ × S¹` is a
  3-manifold.
-/

namespace TopManifold

variable {X : Type*} [TopologicalSpace X]

/-- For a second countable Hausdorff space `X` in which every point has a neighbourhood
homeomorphic to an open subset of the plane, a surface without boundary, the product `X × S¹` is
a 3-manifold. -/
theorem isTopologicalManifold_prod_circle [SecondCountableTopology X] [T2Space X]
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source) :
    IsTopologicalManifold 3 (X × Circle) :=
  ⟨inferInstance, inferInstance, fun p => Or.inl
    (exists_chart_prod (k := 2) (m := 1) (hX p.1) (exists_chart_circle p.2))⟩

/-- The open solid torus `ℂ × S¹` is a 3-manifold. -/
theorem isTopologicalManifold_complex_prod_circle : IsTopologicalManifold 3 (ℂ × Circle) :=
  isTopologicalManifold_prod_circle fun _ =>
    ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, Set.mem_univ _⟩

end TopManifold
