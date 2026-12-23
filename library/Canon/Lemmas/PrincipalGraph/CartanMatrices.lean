/-
The simply-laced Dynkin diagrams and the Cartan matrices of their types.
-/
import Canon.PrincipalGraph.Dynkin
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Dynkin diagrams and Cartan matrices

The Dynkin diagram of a simply-laced Cartan matrix has a vertex for each row, and two different
vertices are joined by as many edges as the entry at their place says, up to its sign.  So the
pointed graphs of type `A`, `D` and `E` are the Dynkin diagrams of Mathlib's Cartan matrices.

## Main results

* `PointedGraph.adj_dynkinTypeA_eq_cartanMatrix`, `PointedGraph.adj_dynkinTypeD_eq_cartanMatrix`,
  `PointedGraph.exists_equiv_dynkinTypeE_cartanMatrix`: the numbers of edges.
-/

namespace PointedGraph

/-- The graph `Aₙ` is the Dynkin diagram of the Cartan matrix of type `A` and rank `n`. -/
theorem adj_dynkinTypeA_eq_cartanMatrix (n : ℕ) (v w : Fin (n + 1)) :
    ((dynkinTypeA (n + 1)).adj v w : ℤ) = if v = w then 0 else -CartanMatrix.A (n + 1) v w := by
  change (((if (SimpleGraph.fromRel fun i j : Fin (n + 1) => i.val + 1 = j.val).Adj v w
    then 1 else 0 : ℕ) : ℤ)) = _
  simp only [CartanMatrix.A, Matrix.of_apply, SimpleGraph.fromRel_adj]
  split_ifs <;> simp_all

/-- The graph `Dₙ` is the Dynkin diagram of the Cartan matrix of type `D` and rank `n`. -/
theorem adj_dynkinTypeD_eq_cartanMatrix (n : ℕ) (v w : Fin (n + 3)) :
    ((dynkinTypeD (n + 3)).adj v w : ℤ) = if v = w then 0 else -CartanMatrix.D (n + 3) v w := by
  change (((if (SimpleGraph.fromRel fun i j : Fin (n + 3) =>
    (i.val + 1 = j.val ∧ (j.val ≤ n + 1 ∨ n + 1 + 1 ≤ i.val)) ∨
      (i.val = n ∧ j.val = n + 1 + 1)).Adj v w then 1 else 0 : ℕ) : ℤ)) = _
  simp only [CartanMatrix.D, Matrix.of_apply, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  have := v.2
  have := w.2
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The graphs `E₆`, `E₇` and `E₈` are the Dynkin diagrams of the Cartan matrices of these types,
up to the numbering of the vertices. -/
theorem exists_equiv_dynkinTypeE_cartanMatrix :
    (∃ e : Fin 6 ≃ Fin 6, ∀ v w, ((dynkinTypeE 6).adj v w : ℤ) =
      if v = w then 0 else -CartanMatrix.E₆ (e v) (e w)) ∧
    (∃ e : Fin 7 ≃ Fin 7, ∀ v w, ((dynkinTypeE 7).adj v w : ℤ) =
      if v = w then 0 else -CartanMatrix.E₇ (e v) (e w)) ∧
    ∃ e : Fin 8 ≃ Fin 8, ∀ v w, ((dynkinTypeE 8).adj v w : ℤ) =
      if v = w then 0 else -CartanMatrix.E₈ (e v) (e w) := by
  refine ⟨⟨⟨![0, 2, 3, 4, 5, 1], ![0, 5, 1, 2, 3, 4], by decide, by decide⟩, ?_⟩,
    ⟨⟨![6, 5, 4, 3, 2, 0, 1], ![5, 6, 4, 3, 2, 1, 0], by decide, by decide⟩, ?_⟩,
    ⟨⟨![7, 6, 5, 4, 3, 2, 0, 1], ![6, 7, 5, 4, 3, 2, 1, 0], by decide, by decide⟩, ?_⟩⟩ <;> decide

end PointedGraph
