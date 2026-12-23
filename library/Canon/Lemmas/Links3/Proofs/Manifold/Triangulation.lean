/-
Triangulations of a space: the proofs' version and the official one.
-/
import Canon.Other.Proofs.Manifold.Triangulation
import Canon.Triangulation.Basic
import Mathlib.Data.Set.Card

/-!
# Triangulations

`Canon.Triangulation` holds an abstract simplicial complex and a homeomorphism from its realisation
onto the space; `TriangulationB` holds the family of the simplices, with its axioms, and the same
homeomorphism.  The two carry the same data.

## Main results

* `triangulationEquiv`: the correspondence.
* `triangulationEquiv_agrees`: it keeps the vertices, the simplices, the
  homeomorphism, the closed simplices in the space and the number of tetrahedra.
-/

namespace Published3.Links.SpaceTriangulation

/-- The closed face of the standard simplex spanned by a set of vertices is the same in both
versions. -/
theorem closedSimplex_eq_closedFace {V : Type*} [Fintype V] (s : Finset V) :
    Canon.closedSimplex s = AbstractSimplicialComplex.closedFace s :=
  rfl

/-- The geometric realisation of a finite simplicial complex is the same in both versions. -/
theorem geometricRealization_eq_stdRealization {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) : Canon.geometricRealization K = K.stdRealization :=
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- A triangulation of the proofs, read as an official one, and conversely: the same vertices, the
same simplices and the same homeomorphism. -/
@[simps]
def triangulationEquiv : Canon.Triangulation X ≃ TriangulationB X where
  toFun T := .ofHomeomorph T.complex T.homeo
  invFun T := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding triangulations have the same vertices, simplices and homeomorphism, the same
closed simplices in the space, and the same number of tetrahedra. -/
theorem triangulationEquiv_agrees (T : Canon.Triangulation X) :
    (triangulationEquiv T).numVertices = T.numVertices ∧
      (triangulationEquiv T).complex = T.complex ∧
      (triangulationEquiv T).toHomeomorph = T.homeo ∧
      (∀ s, (triangulationEquiv T).simplex s = T.simplex s) ∧
      {s | s ∈ (triangulationEquiv T).faces ∧ s.card = 4}.ncard = T.numTetrahedra := by
  have h : {s | s ∈ T.complex.faces ∧ s.card = 4} =
      (T.simplicesOfDim 3 : Set (Finset (Fin T.numVertices))) := by
    ext s
    simp [Canon.Triangulation.simplicesOfDim]
  exact ⟨rfl, rfl, rfl, fun _ => rfl, (congrArg Set.ncard h).trans (Set.ncard_coe_finset _)⟩

end Published3.Links.SpaceTriangulation
