import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Derive
import Mathlib.Algebra.Ring.Periodic

/-!
# Searches and switches of periodic labels

When a knot graph repeats its labels around a vertex, the sets of labels and the types in use are
invariant under a translation, and then so are searches and switch sets.

## Main results

* `Canon.LabelledGraph.firstPoint_add`: a search in an invariant set commutes with translation.
* `Canon.LabelledGraph.switches_add`: a periodic type switches periodically.
* `Canon.LabelledGraph.periodic_derive`: a type derived from periodic data is periodic.
-/

open Function

namespace Canon

namespace LabelledGraph

variable {m : ℕ} {P Q : Finset (ZMod m)} {a : ZMod m} {τ : ZMod m → Bool} {s : ℤˣ}

/-- A search in an invariant set commutes with translation. -/
theorem firstPoint_add (hP : ∀ i, i + a ∈ P ↔ i ∈ P) (s : ℤˣ) (c : ZMod m) :
    firstPoint P s (c + a) = firstPoint P s c + a := by
  classical
  have hiff : ∀ n : ℕ, c + a + n * ((s : ℤ) : ZMod m) ∈ P ↔ c + n * ((s : ℤ) : ZMod m) ∈ P :=
    fun n => by rw [add_right_comm, hP]
  by_cases h : ∃ n : ℕ, c + n * ((s : ℤ) : ZMod m) ∈ P
  · have e : firstPoint P s c = c + Nat.find h * ((s : ℤ) : ZMod m) := dif_pos h
    rw [e, add_right_comm c _ a]
    exact firstPoint_eq_of_forall ((hiff _).2 (Nat.find_spec h))
      fun k hk hk' => Nat.find_min h hk ((hiff k).1 hk')
  · rw [firstPoint, firstPoint, dif_neg h, dif_neg fun ⟨n, hn⟩ => h ⟨n, (hiff n).1 hn⟩]

/-- The neighbour in an invariant set commutes with translation. -/
theorem neighbour_add (hP : ∀ i, i + a ∈ P ↔ i ∈ P) (s : ℤˣ) (i : ZMod m) :
    neighbour P s (i + a) = neighbour P s i + a := by
  rw [neighbour, neighbour, add_right_comm, firstPoint_add hP]

/-- The corner beside a label commutes with translation. -/
theorem side_add (s : ℤˣ) (i a : ZMod m) : side s (i + a) = side s i + a := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [add_sub_right_comm]

/-- A periodic type switches periodically. -/
theorem switches_add (hτ : Periodic τ a) (i : ZMod m) :
    Switches τ (i + a) ↔ Switches τ i := by
  unfold Switches
  rw [add_sub_right_comm, hτ, hτ]

variable [NeZero m]

/-- The up switches of a periodic type are invariant. -/
theorem add_mem_upSet (hτ : Periodic τ a) (i : ZMod m) : i + a ∈ upSet τ ↔ i ∈ upSet τ := by
  simp [switches_add hτ, hτ i]

/-- The switches of a periodic type are invariant. -/
theorem add_mem_switchSet (hτ : Periodic τ a) (i : ZMod m) :
    i + a ∈ switchSet τ ↔ i ∈ switchSet τ := by
  simp [switches_add hτ]

/-- A type derived from periodic data is periodic. -/
theorem periodic_derive {V : Type*} {Γ : LabelledGraph V m} (hpar : Periodic Γ.parity a)
    (hτ : Periodic τ a) {S : Finset (ZMod m)} (hS : ∀ i, i + a ∈ S ↔ i ∈ S) (b : Bool) :
    Periodic (Γ.derive τ S b) a := fun c => by
  have hP : ∀ i, i + a ∈ S ∪ switchSet τ ↔ i ∈ S ∪ switchSet τ := fun i => by
    rw [Finset.mem_union, Finset.mem_union, hS, add_mem_switchSet hτ]
  have h1 := neighbour_add hP 1 c
  have h2 : neighbour (S ∪ switchSet τ) (-1) (c + a + 1) =
      neighbour (S ∪ switchSet τ) (-1) (c + 1) + a := by
    rw [add_right_comm, neighbour_add hP]
  cases hc : τ c <;> simp only [derive, hτ c, hc, h1, h2, hS, hpar _, Bool.false_eq_true,
    if_true, if_false]

end LabelledGraph

end Canon
