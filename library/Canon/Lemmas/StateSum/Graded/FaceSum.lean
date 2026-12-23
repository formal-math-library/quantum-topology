/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.Positional

/-!
# Positional sums with weights of the triangles that see the labels

A renaming of the vertices that reverses the order on a boundary triangle changes its state
weight into one that depends on the labels of its edges.  `StateSum.faceSum` is the positional
sum without ghosts in which the weight of a triangle is a function of the labels of its edges
and of its state.

* `StateSum.faceSum`, `StateSum.faceSum_of_states`: this sum; for weights of the states alone it
  is `StateSum.positionalSum`.
* `StateSum.IsTwoThreeOn`, `StateSum.IsOneFourOn`: the identities behind the two elementary moves
  for edge weights that depend on the edge, on the five vertices of a move.
* `StateSum.faceSum_const`: with weights that do not depend on the position it is
  `StateSum.combSum`.
-/

open PreAbstractSimplicialComplex

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*} {V : Type*} [LT V] [DecidableEq V]

/-- The weights of the ordered triangles: a function of the three vertices, of the labels of the
edges opposite to them and of the state. -/
abbrev FaceWeights (k J I₀ V : Type*) : Type _ :=
  V → V → V → J → J → J → I₀ → k

variable {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

/-- The weight of an ordered triangle of a labelled complex with a state. -/
def faceScalar (β : FaceWeights k J I₀ V) (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀)
    (t : K.OrdTriangle) : k :=
  β t.1.1 t.1.2.1 t.1.2.2 (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (s t)

/-- The state sum on a complex `K` with ordered simplices for the tetrahedron weights `gp`, `gn`,
the weights `de x y` of the labels of the edge `(x, y)` and the weights `β x y z` of the labels
and the states of the triangle `(x, y, z)`: the sum over the labellings of the edges and the
states of the triangles of the product of all the weights. -/
noncomputable def faceSum (gp gn : TetWeights k J I₀) (de : V → V → J → k)
    (β : FaceWeights k J I₀ V) (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) : k :=
  ∑ᶠ ℓ : K.OrdEdge → J,
    (∑ᶠ s : K.OrdTriangle → I₀, (∏ᶠ σ : K.OrdTetrahedron, tetScalar gp gn P ℓ s σ) *
      ∏ᶠ t : K.OrdTriangle, faceScalar β ℓ s t) *
    ∏ᶠ e : K.OrdEdge, de e.1.1 e.1.2 (ℓ e)

/-- The positional sum depends on the positive orderings and the weights only through their
values on the simplices of the complex. -/
theorem faceSum_congr {de de' : V → V → J → k} {β β' : FaceWeights k J I₀ V}
    (gp gn : TetWeights k J I₀) {P P' : Set (Fin 4 → V)}
    (hde : ∀ e : K.OrdEdge, de' e.1.1 e.1.2 = de e.1.1 e.1.2)
    (hβ : ∀ t : K.OrdTriangle, β' t.1.1 t.1.2.1 t.1.2.2 = β t.1.1 t.1.2.1 t.1.2.2)
    (hP : ∀ σ : K.OrdTetrahedron, σ.toFun ∈ P' ↔ σ.toFun ∈ P) :
    faceSum gp gn de' β' K P' = faceSum gp gn de β K P := by
  unfold faceSum
  refine finsum_congr fun ℓ => ?_
  have hsign : ∀ s σ, tetScalar gp gn P' ℓ s σ = tetScalar gp gn P ℓ s σ := by
    intro s σ
    unfold tetScalar
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos ((hP σ).2 h)]
    · rw [if_neg h, if_neg (mt (hP σ).1 h)]
  simp only [hde, faceScalar, hβ, hsign]

/-- For weights of the states alone the sum is the positional sum without ghosts. -/
theorem faceSum_of_states (gp gn : TetWeights k J I₀) (de : V → V → J → k)
    (wt : V → V → V → I₀ → k) (P : Set (Fin 4 → V)) :
    faceSum gp gn de (fun x y z _ _ _ => wt x y z) K P = positionalSum gp gn ∅ de wt K P := by
  simp only [faceSum, positionalSum, faceScalar, Set.mem_empty_iff_false, exists_false, if_false]

section Moves

variable [Fintype J] [Fintype I₀]

/-- The identity `StateSum.IsTwoThree` for weights `de i j` of the labels of the edges `(ij)` of
the five vertices `0, …, 4`, asked only of labels of the nine outer edges of non-zero weight. -/
def IsTwoThreeOn (de : Fin 5 → Fin 5 → J → k) (gp : TetWeights k J I₀) : Prop :=
  ∀ (e01 e02 e03 e04 e12 e14 e23 e24 e34 : J) (s012 s014 s023 s034 s124 s234 : I₀),
    de 0 1 e01 ≠ 0 → de 0 2 e02 ≠ 0 → de 0 3 e03 ≠ 0 → de 0 4 e04 ≠ 0 → de 1 2 e12 ≠ 0 →
    de 1 4 e14 ≠ 0 → de 2 3 e23 ≠ 0 → de 2 4 e24 ≠ 0 → de 3 4 e34 ≠ 0 →
    ∑ m, gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
        gp e01 e02 e12 e24 e14 e04 s124 m s014 s012 =
      ∑ e13, de 1 3 e13 * ∑ p, ∑ q, ∑ r, gp e01 e02 e12 e23 e13 e03 p s023 q s012 *
        gp e01 e03 e13 e34 e14 e04 r s034 s014 q * gp e12 e13 e23 e34 e24 e14 s234 r s124 p

/-- The identity `StateSum.IsOneFour` with the factor `c`, for weights `de i j` of the labels of
the edges `(ij)` of the five vertices `0, …, 4`, asked only of labels of the six old edges of
non-zero weight. -/
def IsOneFourOn (de : Fin 5 → Fin 5 → J → k) (gp gn : TetWeights k J I₀) (c : k) : Prop :=
  ∀ (e02 e03 e04 e23 e24 e34 : J) (s023 s024 s034 s234 : I₀),
    de 0 2 e02 ≠ 0 → de 0 3 e03 ≠ 0 → de 0 4 e04 ≠ 0 → de 2 3 e23 ≠ 0 → de 2 4 e24 ≠ 0 →
    de 3 4 e34 ≠ 0 →
    ∑ e01, ∑ e12, ∑ e13, ∑ e14, de 0 1 e01 * de 1 2 e12 * de 1 3 e13 * de 1 4 e14 *
        ∑ s012, ∑ s013, ∑ s014, ∑ s123, ∑ s124, ∑ s134,
          gp e01 e02 e12 e23 e13 e03 s123 s023 s013 s012 *
          gp e01 e03 e13 e34 e14 e04 s134 s034 s014 s013 *
          gp e12 e13 e23 e34 e24 e14 s234 s134 s124 s123 *
          gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      c * gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023

/-- The identity `StateSum.IsTwoThree` holds on every five vertices for a weight of the labels
alone. -/
theorem IsTwoThree.isTwoThreeOn {d : J → k} {gp : TetWeights k J I₀} (h : IsTwoThree d gp) :
    IsTwoThreeOn (fun _ _ => d) gp :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The identity `StateSum.IsOneFour` holds on every five vertices for a weight of the labels
alone, with the sum of its squares as the factor. -/
theorem IsOneFour.isOneFourOn {d : J → k} {gp gn : TetWeights k J I₀} (h : IsOneFour d gp gn) :
    IsOneFourOn (fun _ _ => d) gp gn (∑ j, d j ^ 2) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h _ _ _ _ _ _ _ _ _ _

end Moves

/-- With weights that do not depend on the position and without weights on the triangles, the
positional sum is the state sum of the scalar weights. -/
theorem faceSum_const (d : J → k) (gp gn : TetWeights k J I₀) (P : Set (Fin 4 → V)) :
    faceSum gp gn (fun _ _ => d) (fun _ _ _ _ _ _ _ => 1) K P = combSum d gp gn K P := by
  simp only [faceSum, combSum, faceScalar, finprod_one, mul_one]

end StateSum
