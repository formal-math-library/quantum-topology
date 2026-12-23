/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Foundations.ConnectionTranspose
import Canon.Lemmas.SmallIndexSubfactors.SuThree.Field
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Field
import Canon.Lemmas.Subfactor.Connection.Count

/-!
# The numbers of morphisms of the `su(3)₄` connection

For the connection `α` of the `su(3)₄` graph and `G = α ᾱ`: the unit and `G` have the bounds of
an irreducible inclusion with one further vertex at depth two, `G` receives nothing from and
sends nothing to `α` and `ᾱ`, and `G α` none to `ᾱ`. These are counts of vertical paths out of
the vertex `0`. The flat field gives a non-zero morphism from `α G` to `G`.

## Main definitions

* `SmallIndexSubfactors.SuThree.algebraObj`, `connObj`: the objects `G` and `α`.
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace SuThree

/-- The algebra object `α ᾱ` of the category of connections of the graph. -/
noncomputable abbrev algebraObj : ConnCat graph :=
  conn.comp conn.dual

/-- The connection as an object. -/
noncomputable abbrev connObj : ConnCat graph :=
  conn

/-- The numbers of vertical edges of the connection between two vertices. -/
def countTable (a b : Fin 10) : ℕ :=
  if (a, b) ∈ ([(0, 3), (1, 1), (1, 4), (1, 3), (2, 0), (2, 1), (3, 2), (3, 4), (4, 2), (4, 1),
    (5, 6), (5, 8), (6, 7), (6, 8), (7, 5), (7, 7), (7, 6), (8, 9), (8, 7), (9, 5)] :
    List (Fin 10 × Fin 10)) then 1 else 0

/-- The multiplicities of the connection are the entries of `countTable`. -/
theorem count_conn : ∀ a b : Fin 10, conn.count a b = countTable a b := by
  decide +kernel

/-- The multiplicities of a product are the matrix product of those of the factors. -/
theorem count_tensorObj (γ δ : ConnCat graph) (a c : graph.V) :
    Connection.count (K := graph) (L := graph) (γ ⊗ δ : ConnCat graph) a c =
      ∑ b, Connection.count (K := graph) (L := graph) γ a b *
        Connection.count (K := graph) (L := graph) δ b c :=
  Connection.count_comp _ _ _ _

/-- The multiplicities of the unit form the identity matrix. -/
theorem count_tensorUnit (a c : graph.V) :
    Connection.count (K := graph) (L := graph) (𝟙_ (ConnCat graph)) a c =
      if a = c then 1 else 0 :=
  Connection.count_ofAut (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl) a c

/-- The multiplicities of `algebraObj` are `countTable` times its transpose. -/
theorem count_algebraObj (a c : graph.V) :
    Connection.count (K := graph) (L := graph) algebraObj a c =
      ∑ b : Fin 10, countTable a b * countTable c b := by
  rw [Connection.count_comp]
  exact Finset.sum_congr rfl fun b _ => by rw [Connection.count_dual, count_conn, count_conn]

/-- The multiplicities of the conjugate of the connection are the transposed table. -/
theorem count_connDual (a c : graph.V) :
    Connection.count (K := graph) (L := graph) (connDual connObj) a c = countTable c a :=
  (Connection.count_dual conn a c).trans (count_conn c a)

/-- The dimension of a space of morphisms is at most the number of pairs of parallel paths out of
the vertex `0`. -/
theorem finrank_hom_le (X Y : ConnCat graph) (n : ℕ)
    (h : ∑ b, Connection.count (K := graph) (L := graph) Y (0 : Fin 10) b *
      Connection.count (K := graph) (L := graph) X (0 : Fin 10) b ≤ n) :
    Module.finrank ℂ (X ⟶ Y) ≤ n :=
  (Connection.finrank_hom_le_sum_count isConnected_graph X Y (0 : Fin 10)).trans h

/-- `Hom(𝟙, G)` has dimension at most one. -/
theorem hom_unit_G : Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) ≤ 1 :=
  finrank_hom_le _ _ 1 (by
    simp only [count_tensorUnit, count_algebraObj]
    decide +kernel)

/-- `End G` has dimension at most two. -/
theorem hom_G_G : Module.finrank ℂ (algebraObj ⟶ algebraObj) ≤ 2 :=
  finrank_hom_le _ _ 2 (by
    simp only [count_algebraObj]
    decide +kernel)

/-- `End α` has dimension at most one. -/
theorem hom_conn_conn : Module.finrank ℂ (connObj ⟶ connObj) ≤ 1 :=
  finrank_hom_le _ _ 1 (by
    simp only [count_conn]
    decide +kernel)

/-- `End ᾱ` has dimension at most one. -/
theorem hom_dual_dual : Module.finrank ℂ (connDual connObj ⟶ connDual connObj) ≤ 1 :=
  (finrank_hom_connDual isConnected_graph _ _).trans_le hom_conn_conn

/-- There is no non-zero morphism from `G` to `α`. -/
theorem hom_G_conn : Module.finrank ℂ (algebraObj ⟶ connObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_algebraObj, count_conn]
    decide +kernel))

/-- There is no non-zero morphism from `G` to `ᾱ`. -/
theorem hom_G_dual : Module.finrank ℂ (algebraObj ⟶ connDual connObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_algebraObj, count_connDual]
    decide +kernel))

/-- There is no non-zero morphism from `G ⊗ α` to `ᾱ`. -/
theorem hom_G_conn_dual :
    Module.finrank ℂ (algebraObj ⊗ connObj ⟶ connDual connObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_conn, count_connDual]
    decide +kernel))

/-- The flat field gives a non-zero morphism from `α ⊗ G` to `G`. -/
theorem hom_conn_G_G : Module.finrank ℂ (connObj ⊗ algebraObj ⟶ algebraObj) ≠ 0 := by
  obtain ⟨c, hc, h0⟩ := exists_mem_flat_ne_zero
  obtain ⟨f, hf⟩ : ∃ f : connObj ⊗ algebraObj ⟶ algebraObj, f ≠ 0 :=
    Connection.exists_hom_ne_zero_of_mem_flat (K := graph) isConnected_graph
    (conn.comp (conn.comp conn.dual)) (conn.comp conn.dual) hc h0
  have := Connection.finite_hom isConnected_graph (connObj ⊗ algebraObj) algebraObj
  exact (Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩).ne'

end SuThree

end SmallIndexSubfactors
