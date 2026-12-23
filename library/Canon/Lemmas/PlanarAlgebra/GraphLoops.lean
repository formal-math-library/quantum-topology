/-
The number of loops of a bipartite graph.
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Counting the loops of a bipartite graph

The edge paths of length `n` from one vertex of a finite bipartite graph with multiple edges to
another are counted by the `n`-th power of the adjacency matrix.  So the loops of length `2k` at the
vertices of one side are counted by the diagonal entries of its power `2k`.

## Main results

* `BipartiteMultigraph.card_isPath`: the number of edge paths between two vertices.
* `BipartiteMultigraph.card_loop`: the number of loops of a colour.
-/

universe u

namespace BipartiteMultigraph

variable {V : Type u} (G : BipartiteMultigraph V)

/-- An edge path of length `n + 1` is an edge at its first vertex followed by an edge path of
length `n`. -/
def pathSuccEquiv (n : ℕ) (v w : V) :
    {l : List G.Dart // l.length = n + 1 ∧ IsPath v l w} ≃
      Σ u : V, Fin (G.adj v u) × {l : List G.Dart // l.length = n ∧ IsPath u l w} where
  toFun
    | ⟨d :: l, h⟩ => ⟨d.dst, Fin.cast (by rw [h.2.1]) d.index, l, by simpa using h.1, h.2.2⟩
  invFun x := ⟨⟨v, x.1, x.2.1⟩ :: x.2.2.1, by simpa using x.2.2.2.1, rfl, x.2.2.2.2⟩
  left_inv := by
    rintro ⟨_ | ⟨⟨a, b, i⟩, l⟩, h⟩
    · simp at h
    · obtain ⟨h1, rfl, h2⟩ := h
      rfl
  right_inv _ := rfl

variable [Fintype V] [DecidableEq V]

/-- The edge paths of length `n` between two vertices are finite in number, and their number is the
entry of the `n`-th power of the adjacency matrix. -/
theorem card_isPath (n : ℕ) (v w : V) :
    Finite {l : List G.Dart // l.length = n ∧ IsPath v l w} ∧
      Nat.card {l : List G.Dart // l.length = n ∧ IsPath v l w} = (Matrix.of G.adj ^ n) v w := by
  induction n generalizing v with
  | zero =>
    have hl (l : {l : List G.Dart // l.length = 0 ∧ IsPath v l w}) : v = w := by
      obtain ⟨l, h0, h⟩ := l
      obtain rfl := List.length_eq_zero_iff.1 h0
      exact h
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · have : Unique {l : List G.Dart // l.length = 0 ∧ IsPath v l w} :=
        ⟨⟨⟨[], rfl, h⟩⟩, fun l => Subtype.ext (List.length_eq_zero_iff.1 l.2.1)⟩
      exact ⟨inferInstance, Nat.card_unique⟩
    · have : IsEmpty {l : List G.Dart // l.length = 0 ∧ IsPath v l w} := ⟨fun l => h (hl l)⟩
      exact ⟨inferInstance, Nat.card_of_isEmpty⟩
  | succ n ih =>
    have (u : V) := (ih u).1
    refine ⟨Finite.of_equiv _ (G.pathSuccEquiv n v w).symm, ?_⟩
    rw [Nat.card_congr (G.pathSuccEquiv n v w), Nat.card_sigma, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Nat.card_prod, (ih u).2, Nat.card_fin, Matrix.of_apply]

/-- **The number of loops of colour `(ε, k)`** is the sum of the diagonal entries of the power `2k`
of the adjacency matrix at the vertices on the side `ε`. -/
theorem card_loop (c : ShadedPlanar.Colour) :
    Nat.card (G.Loop c) =
      ∑ v with G.side v = c.1, (Matrix.of G.adj ^ (2 * c.2)) v v := by
  let e : G.Loop c ≃ Σ v : {v // G.side v = c.1},
      {l : List G.Dart // l.length = 2 * c.2 ∧ IsPath v.1 l v.1} :=
    { toFun := fun r => ⟨⟨r.1.1, r.2.1⟩, r.1.2, r.2.2⟩
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have (v : {v // G.side v = c.1}) := (G.card_isPath (2 * c.2) v.1 v.1).1
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_subtype (p := fun v => G.side v = c.1)]
  · exact Finset.sum_congr rfl fun v _ => (G.card_isPath (2 * c.2) v.1 v.1).2
  · simp

end BipartiteMultigraph
