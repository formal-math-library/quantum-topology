/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.LabelModel

/-!
# State sums with weights that depend on the position

In a state sum with holonomies the weight of a label depends on the edge that carries it, and
in a state sum with boundary the states of the boundary triangles are frozen.  Both are the
positional sum `StateSum.positionalSum`: the weight of a label is a function of the two ends of
its edge, every triangle carries a weight of its state, and the tetrahedra that meet a set of
ghost vertices have weight one.  A manifold with boundary is completed to a closed complex by
cones with ghost apices over its boundary.
-/

open PreAbstractSimplicialComplex

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*} {V : Type*} [LT V] [DecidableEq V]

open Classical in
/-- The state sum on a complex `K` with ordered simplices for the tetrahedron weights `gp`, `gn`,
the weights `de x y` of the labels of the edge `(x, y)`, the weights `wt x y z` of the states of
the triangle `(x, y, z)` and the ghost vertices `Q`: the sum over the labellings of the edges and
the states of the triangles of the product of the weights, where a tetrahedron with a vertex in
`Q` has weight one. -/
noncomputable def positionalSum (gp gn : TetWeights k J I₀) (Q : Set V) (de : V → V → J → k)
    (wt : V → V → V → I₀ → k) (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) : k :=
  ∑ᶠ ℓ : K.OrdEdge → J,
    (∑ᶠ s : K.OrdTriangle → I₀,
      (∏ᶠ σ : K.OrdTetrahedron,
          if ∃ i, σ.toFun i ∈ Q then 1 else tetScalar gp gn P ℓ s σ) *
        ∏ᶠ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2 (s t)) *
      ∏ᶠ e : K.OrdEdge, de e.1.1 e.1.2 (ℓ e)

end StateSum
