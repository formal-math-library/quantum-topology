import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.FlatOneRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.FlatTwoRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupConnection
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.IndexValue
import Mathlib.Data.ZMod.Basic

/-!
# The bounds of the connection with the cyclic group of order four

The translations compose as the group, the numbers of edges of the connection and the flat
fields give the bounds of a near group.

## Main definitions

* `FarTopology.Subfactor.Cyclic.shift`: the translations.
* `FarTopology.Subfactor.Cyclic.countTable`: the numbers of vertical edges.

## Main results

* `FarTopology.Subfactor.Cyclic.groupBounds`
-/

open CategoryTheory MonoidalCategory Subfactor SmallIndexSubfactors

namespace FarTopology.Subfactor.Cyclic

/-- The translations of the upper graph. -/
noncomputable def shift (k : ZMod 4) : upper.Automorphism :=
  if k = 1 then shiftOne else if k = 2 then shiftTwo else if k = 3 then shiftThree
  else ⟨id, id⟩

/-- The translations pass their tests. -/
theorem shift_check : ∀ k, (shift k).check = true := by
  decide +kernel

/-- The numbers of vertical edges between two vertices. -/
noncomputable def countTable (a : Fin upper.n) (b : Fin lower.n) : ℕ :=
  ((List.range connTable.m).filter fun e => connTable.ends e == (a.1, b.1)).length

/-- The multiplicities of the connection are the entries of `countTable`. -/
theorem count_conn : ∀ a : Fin upper.n, ∀ b : Fin lower.n,
    Connection.count conn a b = countTable a b := by
  decide +kernel

/-- The base vertex. -/
noncomputable def base : Fin upper.n :=
  ⟨0, by decide +kernel⟩

/-- The tests on the numbers of edges. -/
theorem countBounds :
    CountBounds (ZMod 4) countTable
      (fun k => GraphTable.Automorphism.equiv (shift_check k)) base :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The translations compose as the group. -/
theorem shift_add : ∀ (a b : ZMod 4) (x : Fin upper.n),
    GraphTable.Automorphism.equiv (shift_check b)
      (GraphTable.Automorphism.equiv (shift_check a) x) =
      GraphTable.Automorphism.equiv (shift_check (a + b)) x := by
  decide +kernel

/-- The upper graph is connected. -/
theorem isConnected_graph : graph.IsConnected :=
  AsaedaHaagerup.isConnected_of_rank graph base
    (fun a => (⟨([0, 0, 1, 4, 5, 12, 7, 8, 12, 10, 11, 12, 2] : List ℕ).getD a.1 0 % upper.n,
      Nat.mod_lt _ (by decide +kernel)⟩ : Fin upper.n))
    (fun a => ([0, 1, 2, 6, 5, 4, 6, 5, 4, 6, 5, 4, 3] : List ℕ).getD a.1 0)
    (by decide +kernel)

/-- The eigenvalue is above one. -/
theorem one_lt_β : 1 < graph.β :=
  GraphTable.one_lt_root_golden upper_check rfl

/-- The square of the dimension of the connection is `3 + √5`. -/
theorem dim_mul_self : conn.dim * conn.dim = 3 + Real.sqrt 5 :=
  GraphTable.root_sq_golden upper_check rfl

/-- The unit meets `α ᾱ` at most once at the base. -/
theorem unit_count_le :
    ∑ x, Connection.count (K := graph) (L := graph) (conn.comp conn.dual) base x *
      Connection.count (K := graph) (L := graph) (Connection.one graph) base x ≤ 1 := by
  decide +kernel

/-- **The bounds of a near group.** -/
theorem groupBounds
    (h1 : Module.finrank ℂ (𝟙_ (ConnCat graph) ⟶ connSquare conn) = 1) :
    GroupBounds (ZMod 4) (connSquare conn)
      fun k => translation upper_check (shift_check k) := by
  refine groupBounds_of_counts upper_check shift_check conn (Equiv.refl _) countTable count_conn
    isConnected_graph shift_add (by decide +kernel) base countBounds (fun k hk => ?_) h1
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 :=
    (by decide : ∀ k : ZMod 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3) k hk
  exacts [⟨1, Or.inl rfl, exists_flat_shiftOne_right⟩,
    ⟨2, Or.inl rfl, exists_flat_shiftTwo_right⟩,
    ⟨1, Or.inr (by decide), exists_flat_shiftOne_right⟩]

end FarTopology.Subfactor.Cyclic
