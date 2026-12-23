/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.LabelModel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Pi

/-!
# The identities of the patterns of a simplex on five vertices

Some of the five facets of a simplex on five ordered vertices, named by the vertex that they miss,
make one side of a move, the other facets the second side.  On a side the edges that join all the
vertices of the other side and the triangles between two of its facets are inner.  The sum of a
side runs over the labels of the prescribed degrees of its inner edges and over the states of its
inner triangles; the identity of a pattern says that the two sides have one sum, a side of four
facets, which has an inner vertex, being divided by a constant.

## Main definitions

* `StateSum.facetWeight`: the weight of a facet, signs alternating with the missing vertex.
* `StateSum.sideSum`: the sum of a side.
* `StateSum.IsPatternIdentity`: the identity of a pattern.
-/

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)

/-- The weight of the facet that misses the vertex `p`, for labels `ℓ` on the increasing pairs
of vertices and states `s` on the increasing pairs of missing vertices: the facet is positive
for an odd `p` exactly when `σ` is true. -/
def facetWeight (σ : Bool) (p : Fin 5) (ℓ : Fin 5 × Fin 5 → J) (s : Fin 5 × Fin 5 → I₀) : k :=
  let e := fun i j : Fin 4 => ℓ (p.succAbove i, p.succAbove j)
  let f := fun i : Fin 4 => s (min p (p.succAbove i), max p (p.succAbove i))
  (if xor σ (decide (Even (p : ℕ))) then gp else gn) (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3)
    (e 0 3) (f 0) (f 1) (f 2) (f 3)

/-- The inner edges of the side `P`: those that contain every vertex missed by no facet of it. -/
def sideEdges (P : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ Pᶜ ⊆ {x.1, x.2}

/-- The inner triangles of the side `P`, each named by the two vertices outside it. -/
def sideTriangles (P : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ x.1 ∈ P ∧ x.2 ∈ P

/-- The vertex in the place `i` of the triangle that misses the vertices of an increasing
pair. -/
def triangleVertex (x : Fin 5 × Fin 5) (i : Fin 3) : Fin 5 :=
  x.2.succAbove ((⟨min (x.1 : ℕ) 3, by omega⟩ : Fin 4).succAbove i)

variable {G : Type*} (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (c : k)

/-- The sum of the side `P` of five facets: the inner edges take the labels of their degrees
`g`, the inner triangles the states of their labels, the other edges and triangles are given by
`ℓ` and `s`, and an inner vertex divides by `c`. -/
def sideSum (σ : Bool) (g : Fin 5 → Fin 5 → G) (P : Finset (Fin 5)) (ℓ : Fin 5 × Fin 5 → J)
    (s : Fin 5 × Fin 5 → I₀) : k :=
  (if P.card = 4 then c⁻¹ else 1) *
    ∑ l ∈ Fintype.piFinset fun x => if x ∈ sideEdges P then col (g x.1 x.2) else {ℓ x},
      (∏ x ∈ sideEdges P, d (l x)) *
        ∑ r ∈ Fintype.piFinset fun x => if x ∈ sideTriangles P then
            st (l (triangleVertex x 1, triangleVertex x 2))
              (l (triangleVertex x 0, triangleVertex x 2))
              (l (triangleVertex x 0, triangleVertex x 1))
          else {s x},
          ∏ p ∈ P, facetWeight gp gn σ p l r

/-- **The identity of the pattern `P`**: for degrees that multiply along the triangles and
labels of these degrees on the edges, the sides `P` and its complement, of opposite signs, have
one sum. -/
def IsPatternIdentity [Mul G] (P : Finset (Fin 5)) : Prop :=
  ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) (ℓ : Fin 5 × Fin 5 → J) (s : Fin 5 × Fin 5 → I₀),
    (∀ a b e, a < b → b < e → g a e = g b e * g a b) →
    (∀ a b, a < b → ℓ (a, b) ∈ col (g a b)) →
    sideSum gp gn col st d c σ g P ℓ s = sideSum gp gn col st d c (!σ) g Pᶜ ℓ s

/-- The identity of a pattern is that of the complementary one. -/
theorem IsPatternIdentity.compl [Mul G] {P : Finset (Fin 5)}
    (h : IsPatternIdentity gp gn col st d c P) : IsPatternIdentity gp gn col st d c Pᶜ :=
  fun σ g ℓ s hg hℓ => by rw [compl_compl, h (!σ) g ℓ s hg hℓ, Bool.not_not]

end StateSum
