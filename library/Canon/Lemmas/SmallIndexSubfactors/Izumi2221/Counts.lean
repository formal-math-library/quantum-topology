/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.AutTensor
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Field
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Field
import Canon.Lemmas.Subfactor.Connection.Count

/-!
# The numbers of morphisms of the `2221` connection

For the connection `α` on the two `2221` graphs, `G = α ᾱ` and `S` the connection of the rotation
of the long arms, this file proves in the category of connections of the graph the bounds from
which the fusion rules and both principal graphs follow: they are numbers of vertical paths out
of the vertex `0`, except for the non-zero morphism `S ⊗ G ⟶ G`, which is the flat field, and
the isomorphism `(S ⊗ S) ⊗ S ≅ 𝟙`.

## Main definitions

* `SmallIndexSubfactors.Izumi2221.algebraObj`, `rotObj`: the two objects.
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The algebra object `α ᾱ` of the category of connections of the graph. -/
noncomputable abbrev algebraObj : ConnCat graph :=
  conn.comp conn.dual

/-- The object of the rotation. -/
noncomputable abbrev rotObj : ConnCat graph :=
  rot

/-- The numbers of vertical edges of the connection between two vertices. -/
def countTable (a b : Fin 8) : ℕ :=
  if (a, b) ∈ ([(0, 1), (2, 1), (2, 3), (2, 5), (2, 7), (4, 5), (6, 3), (1, 2), (3, 2), (5, 2),
    (7, 2), (1, 0), (3, 6), (5, 4)] : List (Fin 8 × Fin 8)) then 1 else 0

/-- The multiplicities of the connection are the entries of `countTable`. -/
theorem count_conn : ∀ a b : Fin 8, conn.count a b = countTable a b := by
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
      ∑ b : Fin 8, countTable a b * countTable c b := by
  rw [Connection.count_comp]
  exact Finset.sum_congr rfl fun b _ => by rw [Connection.count_dual, count_conn, count_conn]

/-- The multiplicities of `rotObj` form the permutation matrix of `rotEquiv`. -/
theorem count_rotObj (a c : graph.V) :
    Connection.count (K := graph) (L := graph) rotObj a c = if rotEquiv a = c then 1 else 0 :=
  Connection.count_ofAut rotEquiv adj_rotEquiv start_rotEquiv μ_rotEquiv a c

/-- The dimension of a space of morphisms is at most the number of pairs of parallel paths out of
the vertex `0`. -/
theorem finrank_hom_le (X Y : ConnCat graph) (n : ℕ)
    (h : ∑ b, Connection.count (K := graph) (L := graph) Y (0 : Fin 8) b *
      Connection.count (K := graph) (L := graph) X (0 : Fin 8) b ≤ n) :
    Module.finrank ℂ (X ⟶ Y) ≤ n :=
  (Connection.finrank_hom_le_sum_count isConnected_graph X Y (0 : Fin 8)).trans h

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

/-- `End (G ⊗ G)` has dimension at most `31`. -/
theorem hom_GG_GG :
    Module.finrank ℂ (algebraObj ⊗ algebraObj ⟶ algebraObj ⊗ algebraObj) ≤ 31 :=
  finrank_hom_le _ _ 31 (by
    simp only [count_tensorObj, count_algebraObj]
    decide +kernel)

/-- There is no non-zero morphism from `S` to `G`. -/
theorem hom_S_G : Module.finrank ℂ (rotObj ⟶ algebraObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_algebraObj, count_rotObj]
    decide +kernel))

/-- There is no non-zero morphism from `S ⊗ S` to `G`. -/
theorem hom_SS_G : Module.finrank ℂ (rotObj ⊗ rotObj ⟶ algebraObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorObj, count_algebraObj, count_rotObj]
    decide +kernel))

/-- There is no non-zero morphism from the unit to `S`. -/
theorem hom_unit_S : Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ rotObj) = 0 :=
  Nat.eq_zero_of_le_zero (finrank_hom_le _ _ 0 (by
    simp only [count_tensorUnit, count_rotObj]
    decide +kernel))

/-- The flat field gives a non-zero morphism from `S ⊗ G` to `G`. -/
theorem exists_hom_ne_zero : ∃ f : rotObj ⊗ algebraObj ⟶ algebraObj, f ≠ 0 := by
  obtain ⟨c, hc, h0⟩ := exists_mem_flat_ne_zero
  exact Connection.exists_hom_ne_zero_of_mem_flat (K := graph) isConnected_graph
    (rot.comp (conn.comp conn.dual)) (conn.comp conn.dual) hc h0

/-- The cube of the rotation is isomorphic to the unit. -/
theorem nonempty_rotObj_cube_iso :
    Nonempty ((rotObj ⊗ rotObj) ⊗ rotObj ≅ 𝟙_ (ConnCat graph)) := by
  have hadj : ∀ a b, graph.adj ((rotEquiv.trans rotEquiv) a) ((rotEquiv.trans rotEquiv) b) ↔
      graph.adj a b := fun a b => (adj_rotEquiv _ _).trans (adj_rotEquiv a b)
  have hstart : ∀ a, graph.start ((rotEquiv.trans rotEquiv) a) ↔ graph.start a :=
    fun a => (start_rotEquiv _).trans (start_rotEquiv a)
  have hμ : ∀ a, graph.μ ((rotEquiv.trans rotEquiv) a) = graph.μ a :=
    fun a => (μ_rotEquiv _).trans (μ_rotEquiv a)
  obtain ⟨e₁⟩ := nonempty_ofAut_tensor_ofAut_iso rotEquiv rotEquiv (rotEquiv.trans rotEquiv)
    adj_rotEquiv start_rotEquiv μ_rotEquiv adj_rotEquiv start_rotEquiv μ_rotEquiv hadj hstart hμ
    fun _ => rfl
  obtain ⟨e₂⟩ := nonempty_ofAut_tensor_ofAut_iso (rotEquiv.trans rotEquiv) rotEquiv (Equiv.refl _)
    hadj hstart hμ adj_rotEquiv start_rotEquiv μ_rotEquiv (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => rfl) (by decide : ∀ a : Fin 8, rotEquiv (rotEquiv (rotEquiv a)) = a)
  exact ⟨whiskerRightIso e₁ rotObj ≪≫ e₂⟩

end Izumi2221

end SmallIndexSubfactors
