/-
Cycles of a permutation of a finite set: a base point, the position in the cycle, a label.
-/
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Positions in the cycles of a permutation

The corners of a family of ideal triangles glued along their sides are permuted by the map that
sends a corner to the next corner around its vertex, and the cycles of this permutation are the
vertices of the glued surface: its cusps.  To write a chart around a cusp one needs to number
the corners around it.  This file does the bookkeeping for an arbitrary permutation `σ` of a
finite type `C`.

## Main definitions

* `Surface.CuspCycle.per σ c`: the length of the cycle of `c`.
* `Surface.CuspCycle.base σ c`: a base point of the cycle of `c`, the same for all points of the
  cycle.
* `Surface.CuspCycle.idx σ c`: the position of `c` in its cycle: the least `n` with
  `σ^[n] (base σ c) = c`.
* `Surface.CuspCycle.label σ c`: a natural number naming the cycle of `c`.

## Main statements

* `Surface.CuspCycle.idx_lt`, `Surface.CuspCycle.idx_apply_modEq`: the position is less than the
  length, and it increases by one, modulo the length, along `σ`.
* `Surface.CuspCycle.eq_of_idx_modEq`: two points of a cycle at the same position are equal.
* `Surface.CuspCycle.idx_iterate_base`: the point `σ^[n] (base σ c)`, `n` less than the length,
  is at the position `n`.
* `Surface.CuspCycle.label_eq_iff`: two points have the same label exactly when they are in the
  same cycle.
-/

open Function

namespace Surface

namespace CuspCycle

variable {C : Type*} [Finite C] (σ : Equiv.Perm C)

/-- Every point is a periodic point of a permutation of a finite type. -/
theorem mem_periodicPts (c : C) : c ∈ periodicPts σ := by
  refine mk_mem_periodicPts (orderOf_pos σ) ?_
  change σ^[orderOf σ] c = c
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- The length of the cycle of `c`. -/
noncomputable def per (c : C) : ℕ := minimalPeriod σ c

/-- The length of a cycle is positive. -/
theorem per_pos (c : C) : 0 < per σ c :=
  minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts σ c)

/-- The points `c` and `σ c` have cycles of the same length. -/
theorem per_apply (c : C) : per σ (σ c) = per σ c :=
  minimalPeriod_apply (mem_periodicPts σ c)

/-- The points `c` and `σ^[n] c` have cycles of the same length. -/
theorem per_iterate (c : C) (n : ℕ) : per σ (σ^[n] c) = per σ c :=
  minimalPeriod_apply_iterate (mem_periodicPts σ c) n

omit [Finite C] in
/-- Going once around the cycle of `c` gives `c` back. -/
theorem iterate_per (c : C) : σ^[per σ c] c = c :=
  iterate_minimalPeriod

/-- Two iterates of `σ` that agree at `c` have exponents congruent modulo the length of the
cycle of `c`. -/
theorem modEq_of_iterate_eq {c : C} {a b : ℕ} (h : σ^[a] c = σ^[b] c) :
    a ≡ b [MOD per σ c] := by
  have hp := per_pos σ c
  have h1 : σ^[a % per σ c] c = σ^[b % per σ c] c := by
    rw [per, iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq, h]
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)).1 h1

omit [Finite C] in
/-- Iterates of `σ` with exponents congruent modulo the length of the cycle of `c` agree at
`c`. -/
theorem iterate_eq_of_modEq {c : C} {a b : ℕ} (h : a ≡ b [MOD per σ c]) :
    σ^[a] c = σ^[b] c := by
  have h1 : σ^[a % per σ c] c = σ^[a] c := iterate_mod_minimalPeriod_eq
  have h2 : σ^[b % per σ c] c = σ^[b] c := iterate_mod_minimalPeriod_eq
  rw [← h1, ← h2, h]

/-- A base point of the cycle of `c`: a representative of the class of `c` for the relation of
lying in the same cycle. -/
noncomputable def base (c : C) : C :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c).out

omit [Finite C] in
/-- A point lies in the cycle of its base point. -/
theorem sameCycle_base (c : C) : σ.SameCycle (base σ c) c :=
  Quotient.exact (s := Equiv.Perm.SameCycle.setoid σ) (Quotient.out_eq _)

omit [Finite C] in
/-- Two points have the same base point exactly when they lie in the same cycle. -/
theorem base_eq_iff {c c' : C} : base σ c = base σ c' ↔ σ.SameCycle c c' := by
  constructor
  · intro h
    exact ((sameCycle_base σ c).symm.trans (h ▸ Equiv.Perm.SameCycle.refl σ _)).trans
      (sameCycle_base σ c')
  · intro h
    unfold base
    rw [Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) h]

omit [Finite C] in
/-- The points `c` and `σ c` have the same base point. -/
theorem base_apply (c : C) : base σ (σ c) = base σ c :=
  (base_eq_iff σ).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ c))

omit [Finite C] in
/-- The points `c` and `σ^[n] c` have the same base point. -/
theorem base_iterate (c : C) (n : ℕ) : base σ (σ^[n] c) = base σ c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', base_apply, ih]

omit [Finite C] in
/-- The base point of a cycle is its own base point. -/
theorem base_base (c : C) : base σ (base σ c) = base σ c :=
  (base_eq_iff σ).2 (sameCycle_base σ c)

/-- Every point is reached from its base point by iterating `σ`. -/
theorem exists_iterate_base (c : C) : ∃ n : ℕ, σ^[n] (base σ c) = c := by
  obtain ⟨n, hn⟩ := (sameCycle_base σ c).exists_nat_pow_eq
  exact ⟨n, by rw [Equiv.Perm.iterate_eq_pow, hn]⟩

open Classical in
/-- The position of `c` in its cycle: the least number of steps from the base point to `c`. -/
noncomputable def idx (c : C) : ℕ := Nat.find (exists_iterate_base σ c)

/-- A point is reached from its base point in as many steps as its position says. -/
theorem iterate_idx (c : C) : σ^[idx σ c] (base σ c) = c := by
  classical
  exact Nat.find_spec (exists_iterate_base σ c)

/-- A point and its base point have cycles of the same length. -/
theorem per_base (c : C) : per σ (base σ c) = per σ c := by
  have h := per_iterate σ (base σ c) (idx σ c)
  rw [iterate_idx] at h
  exact h.symm

/-- Two points with the same base point have cycles of the same length. -/
theorem per_eq_of_base_eq {c c' : C} (h : base σ c = base σ c') : per σ c = per σ c' := by
  rw [← per_base σ c, ← per_base σ c', h]

/-- The position of a point in its cycle is less than the length of the cycle. -/
theorem idx_lt (c : C) : idx σ c < per σ c := by
  classical
  have hp := per_pos σ (base σ c)
  have h1 : σ^[idx σ c % per σ (base σ c)] (base σ c) = c := by
    rw [per, iterate_mod_minimalPeriod_eq, iterate_idx]
  have h2 : idx σ c ≤ idx σ c % per σ (base σ c) := Nat.find_min' (exists_iterate_base σ c) h1
  rw [← per_base σ c]
  exact lt_of_le_of_lt h2 (Nat.mod_lt _ hp)

/-- Along `σ` the position increases by one, modulo the length of the cycle. -/
theorem idx_apply_modEq (c : C) : idx σ (σ c) ≡ idx σ c + 1 [MOD per σ c] := by
  have h1 : σ^[idx σ (σ c)] (base σ c) = σ^[idx σ c + 1] (base σ c) := by
    have h := iterate_idx σ (σ c)
    rw [base_apply] at h
    rw [h, iterate_succ_apply', iterate_idx]
  have h2 := modEq_of_iterate_eq σ h1
  rwa [per_base] at h2

/-- Two points with the same base point whose positions are congruent modulo the length of the
cycle are equal. -/
theorem eq_of_idx_modEq {c c' : C} (hb : base σ c = base σ c')
    (h : idx σ c ≡ idx σ c' [MOD per σ c]) : c = c' := by
  have h1 : σ^[idx σ c] (base σ c) = σ^[idx σ c'] (base σ c) :=
    iterate_eq_of_modEq σ (by rwa [per_base])
  rw [iterate_idx] at h1
  rw [h1, hb, iterate_idx]

/-- The point reached from a base point in `n` steps, `n` less than the length of the cycle, is
at the position `n`. -/
theorem idx_iterate_base (c : C) {n : ℕ} (hn : n < per σ c) :
    idx σ (σ^[n] (base σ c)) = n := by
  have hb : base σ (σ^[n] (base σ c)) = base σ c := by rw [base_iterate, base_base]
  have h1 : σ^[idx σ (σ^[n] (base σ c))] (base σ c) = σ^[n] (base σ c) := by
    have h := iterate_idx σ (σ^[n] (base σ c))
    rwa [hb] at h
  have h2 := modEq_of_iterate_eq σ h1
  rw [per_base] at h2
  have h3 : idx σ (σ^[n] (base σ c)) < per σ c := by
    have h := idx_lt σ (σ^[n] (base σ c))
    rwa [per_iterate, per_base] at h
  exact Nat.ModEq.eq_of_lt_of_lt h2 h3 hn

/-- A natural number naming the cycle of `c`. -/
noncomputable def label (c : C) : ℕ :=
  (exists_injective_nat (Quotient (Equiv.Perm.SameCycle.setoid σ))).choose
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c)

/-- Two points have the same label exactly when they lie in the same cycle. -/
theorem label_eq_iff {c c' : C} : label σ c = label σ c' ↔ σ.SameCycle c c' := by
  unfold label
  rw [(exists_injective_nat (Quotient (Equiv.Perm.SameCycle.setoid σ))).choose_spec.eq_iff]
  exact Quotient.eq (r := Equiv.Perm.SameCycle.setoid σ)

/-- Two points have the same label exactly when they have the same base point. -/
theorem label_eq_iff_base_eq {c c' : C} : label σ c = label σ c' ↔ base σ c = base σ c' :=
  (label_eq_iff σ).trans (base_eq_iff σ).symm

/-- The points `c` and `σ c` have the same label. -/
theorem label_apply (c : C) : label σ (σ c) = label σ c :=
  (label_eq_iff_base_eq σ).2 (base_apply σ c)

end CuspCycle

end Surface
