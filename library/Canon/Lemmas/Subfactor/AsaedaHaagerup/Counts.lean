/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Data
import Canon.Lemmas.Subfactor.Connection.Count

/-!
# Counting the vertical paths of the Asaeda–Haagerup connection

The dimension of the space of morphisms between two products of connections is at most the number
of pairs of parallel vertical paths out of one vertex. For the products of the algebra object
`G = α ᾱ` and of the flip `S` of the Asaeda–Haagerup connection this gives, at the vertex `∗`,
the seventeen bounds of `CategoryTheory.AsaedaHaagerupCount.Bounds`: the numbers of paths are
products of the `15 × 12` matrix of the vertical edges of `α` and of the permutation matrix of
the flip.

## Main definitions

* `Subfactor.AsaedaHaagerup.algebraObj`, `Subfactor.AsaedaHaagerup.flipObj`: the two objects of
  the category of connections of the first graph.
-/

open CategoryTheory MonoidalCategory

namespace Subfactor

namespace AsaedaHaagerup

/-- The algebra object `α ᾱ` of the category of connections of the first graph. -/
noncomputable abbrev algebraObj : ConnCat graph :=
  conn.comp conn.dual

/-- The object of the flip. -/
noncomputable abbrev flipObj : ConnCat graph :=
  flip

/-- The numbers of vertical edges of the connection between a vertex of the first graph and a
vertex of the second. -/
def countTable (a b : ℕ) : ℕ :=
  (([[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]] : List (List ℕ)).getD a []).getD b 0

/-- The multiplicities of the Asaeda–Haagerup connection are the entries of `countTable`. -/
theorem count_conn : ∀ (a : Fin 15) (b : Fin 12), conn.count a b = countTable a.1 b.1 := by
  decide +kernel

/-- The multiplicities of a tensor product of connections are the matrix product of those of the
factors. -/
theorem count_tensorObj (γ δ : ConnCat graph) (a c : graph.V) :
    Connection.count (K := graph) (L := graph) (γ ⊗ δ : ConnCat graph) a c =
      ∑ b, Connection.count (K := graph) (L := graph) γ a b *
        Connection.count (K := graph) (L := graph) δ b c :=
  Connection.count_comp _ _ _ _

/-- The multiplicities of the unit connection form the identity matrix. -/
theorem count_tensorUnit (a c : graph.V) :
    Connection.count (K := graph) (L := graph) (𝟙_ (ConnCat graph)) a c = if a = c then 1 else 0 :=
  Connection.count_ofAut (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl) a c

/-- The multiplicities of `algebraObj` are the entries of `countTable` times its transpose. -/
theorem count_algebraObj (a c : graph.V) :
    Connection.count (K := graph) (L := graph) algebraObj a c =
      ∑ b : Fin 12, countTable a.1 b.1 * countTable c.1 b.1 := by
  rw [Connection.count_comp]
  exact Finset.sum_congr rfl fun b _ => by rw [Connection.count_dual, count_conn, count_conn]

/-- The multiplicities of `flipObj` form the permutation matrix of `flipEquiv`. -/
theorem count_flipObj (a c : graph.V) :
    Connection.count (K := graph) (L := graph) flipObj a c = if flipEquiv a = c then 1 else 0 :=
  Connection.count_ofAut flipEquiv adj_flipEquiv start_flipEquiv μ_flipEquiv a c

/-- The bound of the dimension of a space of morphisms by the number of pairs of parallel
vertical paths out of `∗`. -/
theorem finrank_hom_le (X Y : ConnCat graph) (n : ℕ)
    (h : ∑ b, Connection.count (K := graph) (L := graph) Y (0 : Fin 15) b *
      Connection.count (K := graph) (L := graph) X (0 : Fin 15) b ≤ n) :
    Module.finrank ℂ (X ⟶ Y) ≤ n :=
  (Connection.finrank_hom_le_sum_count isConnected_graph X Y (0 : Fin 15)).trans h

/-- The space of morphisms from the unit to `algebraObj` has dimension at most one. -/
theorem hom_unit_G :
    Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ algebraObj) ≤ 1 :=
  finrank_hom_le _ _ 1 (by
    simp only [count_tensorUnit, count_algebraObj]
    decide +kernel)

/-- The endomorphism space of `algebraObj` has dimension at most two. -/
theorem hom_G_G :
    Module.finrank ℂ (algebraObj ⟶ algebraObj) ≤ 2 :=
  finrank_hom_le _ _ 2 (by
    simp only [count_algebraObj]
    decide +kernel)

/-- The endomorphism space of `algebraObj ⊗ algebraObj` has dimension at most 14. -/
theorem hom_GG_GG :
    Module.finrank ℂ (algebraObj ⊗ algebraObj ⟶ algebraObj ⊗ algebraObj) ≤ 14 :=
  finrank_hom_le _ _ 14 (by
    simp only [count_tensorObj, count_algebraObj]
    decide +kernel)

/-- The space of morphisms from the third to the second tensor power of `algebraObj` has dimension
at most 42. -/
theorem hom_GGG_GG :
    Module.finrank ℂ ((algebraObj ⊗ algebraObj) ⊗ algebraObj ⟶ algebraObj ⊗ algebraObj) ≤ 42 :=
  finrank_hom_le _ _ 42 (by
    simp only [count_tensorObj, count_algebraObj]
    decide +kernel)

/-- The endomorphism space of the third tensor power of `algebraObj` has dimension at most 133. -/
theorem hom_GGG_GGG :
    Module.finrank ℂ ((algebraObj ⊗ algebraObj) ⊗ algebraObj ⟶ (algebraObj ⊗ algebraObj) ⊗ algebraObj) ≤ 133 :=
  finrank_hom_le _ _ 133 (by
    simp only [count_tensorObj, count_algebraObj]
    decide +kernel)

/-- The space of morphisms from `algebraObj` to `flipObj ⊗ algebraObj` has dimension zero. -/
theorem hom_G_SG :
    Module.finrank ℂ (algebraObj ⟶ flipObj ⊗ algebraObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel))

/-- The space of morphisms from `algebraObj` to `algebraObj ⊗ flipObj` has dimension zero. -/
theorem hom_G_GS :
    Module.finrank ℂ (algebraObj ⟶ algebraObj ⊗ flipObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel))

/-- The space of morphisms from `algebraObj` to `flipObj ⊗ (algebraObj ⊗ flipObj)` has dimension at
most one. -/
theorem hom_G_SGS :
    Module.finrank ℂ (algebraObj ⟶ flipObj ⊗ (algebraObj ⊗ flipObj)) ≤ 1 :=
  finrank_hom_le _ _ 1 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel)

/-- The space of morphisms from `flipObj ⊗ algebraObj` to `algebraObj ⊗ flipObj` has dimension at
most one. -/
theorem hom_SG_GS :
    Module.finrank ℂ (flipObj ⊗ algebraObj ⟶ algebraObj ⊗ flipObj) ≤ 1 :=
  finrank_hom_le _ _ 1 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel)

/-- The space of morphisms from `algebraObj ⊗ algebraObj` to `flipObj ⊗ algebraObj` has dimension
zero. -/
theorem hom_GG_SG :
    Module.finrank ℂ (algebraObj ⊗ algebraObj ⟶ flipObj ⊗ algebraObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel))

/-- The space of morphisms from `algebraObj ⊗ algebraObj` to `algebraObj ⊗ flipObj` has dimension
zero. -/
theorem hom_GG_GS :
    Module.finrank ℂ (algebraObj ⊗ algebraObj ⟶ algebraObj ⊗ flipObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel))

/-- The space of morphisms from `algebraObj ⊗ algebraObj` to `flipObj ⊗ (algebraObj ⊗ flipObj)` has
dimension at most two. -/
theorem hom_GG_SGS :
    Module.finrank ℂ (algebraObj ⊗ algebraObj ⟶ flipObj ⊗ (algebraObj ⊗ flipObj)) ≤ 2 :=
  finrank_hom_le _ _ 2 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel)

/-- The space of morphisms from `algebraObj ⊗ algebraObj` to `flipObj ⊗ (algebraObj ⊗ algebraObj)`
has dimension zero. -/
theorem hom_GG_SGG :
    Module.finrank ℂ (algebraObj ⊗ algebraObj ⟶ flipObj ⊗ (algebraObj ⊗ algebraObj)) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel))

/-- The space of morphisms from `algebraObj ⊗ (flipObj ⊗ algebraObj)` to `algebraObj ⊗ flipObj` has
dimension at most two. -/
theorem hom_GSG_GS :
    Module.finrank ℂ (algebraObj ⊗ (flipObj ⊗ algebraObj) ⟶ algebraObj ⊗ flipObj) ≤ 2 :=
  finrank_hom_le _ _ 2 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel)

/-- The space of morphisms from `flipObj ⊗ (algebraObj ⊗ flipObj)` to `algebraObj ⊗ (flipObj ⊗
algebraObj)` has dimension at most one. -/
theorem hom_SGS_GSG :
    Module.finrank ℂ (flipObj ⊗ (algebraObj ⊗ flipObj) ⟶ algebraObj ⊗ (flipObj ⊗ algebraObj)) ≤ 1 :=
  finrank_hom_le _ _ 1 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel)

/-- The space of morphisms from `algebraObj ⊗ (flipObj ⊗ algebraObj)` to `algebraObj ⊗ algebraObj`
has dimension zero. -/
theorem hom_GSG_GG :
    Module.finrank ℂ (algebraObj ⊗ (flipObj ⊗ algebraObj) ⟶ algebraObj ⊗ algebraObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel))

/-- The space of morphisms from `algebraObj ⊗ (flipObj ⊗ algebraObj)` to `flipObj ⊗ (algebraObj ⊗
algebraObj)` has dimension at most five. -/
theorem hom_GSG_SGG :
    Module.finrank ℂ (algebraObj ⊗ (flipObj ⊗ algebraObj) ⟶ flipObj ⊗ (algebraObj ⊗ algebraObj)) ≤ 5 :=
  finrank_hom_le _ _ 5 (by
    simp only [count_tensorObj, count_algebraObj, count_flipObj]
    decide +kernel)

end AsaedaHaagerup

end Subfactor
