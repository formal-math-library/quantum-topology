import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.FirstPoint
import Mathlib.Data.Fintype.Basic

/-!
# Types which follow the up switches of another type

Off a set of kept labels, a type follows another when it rises at the up switches of the other,
falls only at its down switches, and rises elsewhere only at the first or the last switch of a
stretch free of kept labels.

## Main definitions

* `Canon.LabelledGraph.upSet`, `Canon.LabelledGraph.downSet`: the switches of a type by direction.
* `Canon.LabelledGraph.side`: the corner next to a label on one side.
* `Canon.LabelledGraph.neighbour`: the next point of a set on one side of a label.
* `Canon.LabelledGraph.Follows`: the relation above.
-/

open Finset

namespace Canon

namespace LabelledGraph

variable {m : ℕ} [NeZero m] {τ : ZMod m → Bool} {P : Finset (ZMod m)} {i j : ZMod m} {s : ℤˣ}

/-- The labels at which a type switches from false to true. -/
def upSet (τ : ZMod m → Bool) : Finset (ZMod m) := {i | Switches τ i ∧ τ i = true}

/-- The labels at which a type switches from true to false. -/
def downSet (τ : ZMod m → Bool) : Finset (ZMod m) := {i | Switches τ i ∧ τ i = false}

/-- The labels at which a type switches. -/
def switchSet (τ : ZMod m → Bool) : Finset (ZMod m) := {i | Switches τ i}

@[simp] theorem mem_upSet : i ∈ upSet τ ↔ Switches τ i ∧ τ i = true := by simp [upSet]

@[simp] theorem mem_downSet : i ∈ downSet τ ↔ Switches τ i ∧ τ i = false := by simp [downSet]

@[simp] theorem mem_switchSet : i ∈ switchSet τ ↔ Switches τ i := by simp [switchSet]

/-- The corner next to a label above it, for `s = 1`, or below it. -/
def side (s : ℤˣ) (i : ZMod m) : ZMod m := if s = 1 then i else i - 1

/-- The next point of a set on one side of a label. -/
noncomputable def neighbour (P : Finset (ZMod m)) (s : ℤˣ) (i : ZMod m) : ZMod m :=
  firstPoint P s (i + ((s : ℤ) : ZMod m))

omit [NeZero m] in
@[simp] theorem side_one (i : ZMod m) : side 1 i = i := if_pos rfl

omit [NeZero m] in
@[simp] theorem side_neg_one (i : ZMod m) : side (-1) i = i - 1 := if_neg (by decide)

/-- The neighbour lies in the set. -/
theorem neighbour_mem (hP : P.Nonempty) (s : ℤˣ) (i : ZMod m) : neighbour P s i ∈ P :=
  firstPoint_mem hP s _

/-- A point is the neighbour on the other side of its neighbour. -/
theorem neighbour_neighbour (hi : i ∈ P) (h : neighbour P s i = j) : neighbour P (-s) j = i :=
  firstPoint_reverse ⟨i, hi⟩ hi h

/-- A type without switches is constant. -/
theorem eq_of_forall_not_switches (h : ∀ i, ¬ Switches τ i) (i j : ZMod m) : τ i = τ j := by
  have key : ∀ k : ℕ, τ (i + k) = τ i := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← not_not.1 (h (i + (k + 1 : ℕ))), Nat.cast_succ, ← add_assoc, add_sub_cancel_right, ih]
  simpa using (key (j - i).val).symm

omit [NeZero m] in
/-- Below a switch a type has the opposite value. -/
theorem eq_not_of_switches (h : Switches τ i) : τ (i - 1) = !τ i := by
  unfold Switches at h
  revert h
  cases τ (i - 1) <;> cases τ i <;> simp

omit [NeZero m] in
/-- On its two sides a switch has the two values. -/
theorem side_eq_of_switches (h : Switches τ i) (s : ℤˣ) :
    τ (side s i) = if s = 1 then τ i else !τ i := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [eq_not_of_switches h]

/-- A type is constant between a label and its neighbour in a set holding all switches. -/
theorem side_eq_side_neighbour (hP : switchSet τ ⊆ P) (hne : P.Nonempty) (s : ℤˣ) (i : ZMod m) :
    τ (side s i) = τ (side (-s) (neighbour P s i)) := by
  obtain ⟨n, hn, -, hlt⟩ := exists_firstPoint_eq hne s (i + ((s : ℤ) : ZMod m))
  have hnot : ∀ k < n, ¬ Switches τ (i + ((s : ℤ) : ZMod m) + k * ((s : ℤ) : ZMod m)) :=
    fun k hk hsw => hlt k hk (hP (mem_switchSet.2 hsw))
  rw [neighbour, hn]
  clear hn hlt
  induction n with
  | zero => rcases Int.units_eq_one_or s with rfl | rfl <;> simp [← sub_eq_add_neg]
  | succ n ih =>
    rw [ih fun k hk => hnot k (by omega)]
    have h := not_not.1 (hnot n (by omega))
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [side_neg_one, Nat.cast_succ] at h ⊢
      convert h using 2
      all_goals push_cast; ring
    · simp only [neg_neg, side_one, Nat.cast_succ] at h ⊢
      convert h.symm using 2
      all_goals push_cast; ring

/-- The type `σ` follows the type `τ` off the labels `M`: it rises at the up switches of `τ`,
falls only at its down switches, and each other up switch is the first or the last switch of a
stretch free of `M`. -/
structure Follows (τ σ : ZMod m → Bool) (M : Finset (ZMod m)) : Prop where
  mem_upSet_of_mem : ∀ i ∉ M, i ∈ upSet τ → i ∈ upSet σ
  mem_downSet_of_mem : ∀ i ∉ M, i ∈ downSet σ → i ∈ downSet τ
  extremal : ∀ i ∉ M, i ∈ upSet σ → i ∉ upSet τ →
    ∃ s : ℤˣ, neighbour (M ∪ switchSet σ) s i ∈ M

/-- Every type follows itself. -/
theorem Follows.refl (τ : ZMod m → Bool) (M : Finset (ZMod m)) : Follows τ τ M :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h hn => (hn h).elim⟩

end LabelledGraph

end Canon
