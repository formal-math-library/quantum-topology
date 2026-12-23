import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupConnection
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.IndexValue
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.FlatBothRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.FlatFirstRight
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.FlatSecondRight
import Mathlib.Data.ZMod.Basic

/-!
# The bounds of the connection with the Klein group

The translations compose as the group, the numbers of edges of the connection and the flat
fields give the bounds of a near group.

## Main definitions

* `FarTopology.Subfactor.Klein.shift`: the translations.
* `FarTopology.Subfactor.Klein.countTable`: the numbers of vertical edges.

## Main results

* `FarTopology.Subfactor.Klein.groupBounds`
-/

open CategoryTheory MonoidalCategory Subfactor SmallIndexSubfactors

namespace FarTopology.Subfactor.Klein

/-- The translations of the upper graph. -/
noncomputable def shift (k : ZMod 2 × ZMod 2) : upper.Automorphism :=
  if k = (1, 0) then shiftFirst else if k = (0, 1) then shiftSecond
  else if k = (1, 1) then shiftBoth else ⟨id, id⟩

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
    CountBounds (ZMod 2 × ZMod 2) countTable
      (fun k => GraphTable.Automorphism.equiv (shift_check k)) base :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The translations compose as the group. -/
theorem shift_add : ∀ (a b : ZMod 2 × ZMod 2) (x : Fin upper.n),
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
    GroupBounds (ZMod 2 × ZMod 2) (connSquare conn)
      fun k => translation upper_check (shift_check k) := by
  refine groupBounds_of_counts upper_check shift_check conn (Equiv.refl _) countTable count_conn
    isConnected_graph shift_add (by decide +kernel) base countBounds (fun k hk => ?_) h1
  obtain rfl | rfl | rfl : k = (1, 0) ∨ k = (0, 1) ∨ k = (1, 1) :=
    (by decide : ∀ k : ZMod 2 × ZMod 2, k ≠ 0 → k = (1, 0) ∨ k = (0, 1) ∨ k = (1, 1)) k hk
  exacts [⟨(1, 0), Or.inl rfl, exists_flat_shiftFirst_right⟩,
    ⟨(0, 1), Or.inl rfl, exists_flat_shiftSecond_right⟩,
    ⟨(1, 1), Or.inl rfl, exists_flat_shiftBoth_right⟩]

end FarTopology.Subfactor.Klein
