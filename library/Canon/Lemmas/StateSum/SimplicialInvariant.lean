/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model

/-!
# Unfolding the simplicial invariant

The simplicial invariant of a state sum model is defined on complexes whose vertices carry a
relation `<` that orders every simplex, and is zero elsewhere.  When the simplices of the complex
are known to be ordered (`PreAbstractSimplicialComplex.IsOrdered`, which holds for every total
order of the vertices), the definition unfolds to the contraction of the partition functions on
oriented singular manifolds.
-/

universe u v w

namespace StateSum

open PreAbstractSimplicialComplex

variable {k : Type u} [Field k] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V}

open Classical in
/-- On a complex whose simplices are ordered, the simplicial invariant is the contraction of the
partition functions in the standard bases if the complex is a singular manifold and the set of
positively ordered tetrahedra an orientation, and zero otherwise. -/
theorem simplicialInvariant_eq_ite [K.IsOrdered] (M : Model.{u, v, w} k I)
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) :
    simplicialInvariant M K P ℓ =
      if K.IsSingularManifold ∧ K.IsOrientation P then
        M.contraction (fun x y z => Module.finBasis k (M.H x y z)) K P ℓ
      else 0 := by
  unfold simplicialInvariant
  by_cases h : K.IsSingularManifold ∧ K.IsOrientation P
  · rw [dif_pos ⟨IsOrdered.isVertexOrder, h⟩, if_pos h]
  · rw [dif_neg fun h' => h h'.2, if_neg h]

/-- The simplicial invariant is zero when the relation `<` does not order every simplex. -/
theorem simplicialInvariant_of_not_isVertexOrder (M : Model.{u, v, w} k I)
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) (h : ¬ K.IsVertexOrder (· < ·)) :
    simplicialInvariant M K P ℓ = 0 :=
  dif_neg fun h' => h h'.1

end StateSum
