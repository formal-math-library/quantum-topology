import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The first point of a set along the cyclic labels

Searching the cyclically ordered labels from a label, upwards or downwards, the first point of a
set that is met.

## Main definitions

* `Canon.LabelledGraph.firstPoint`: the first point of a set among `c`, `c + s`, `c + 2 s`, and
  so on, for a step `s` which is `1` or `-1`.

## Main results

* `Canon.LabelledGraph.firstPoint_reverse`: searching back from the point found finds the start.
* `Canon.LabelledGraph.firstPoint_subset`: a search for a smaller set passes through the first
  point of a larger one.
-/

namespace Canon

namespace LabelledGraph

variable {m : ℕ} [NeZero m] {P Q : Finset (ZMod m)} {s : ℤˣ} {c i j : ZMod m}

open scoped Classical in
/-- The first point of a set among `c`, `c + s`, `c + 2 s`, and so on; `c` if there is none. -/
noncomputable def firstPoint (P : Finset (ZMod m)) (s : ℤˣ) (c : ZMod m) : ZMod m :=
  if h : ∃ n : ℕ, c + n * ((s : ℤ) : ZMod m) ∈ P then
    c + Nat.find h * ((s : ℤ) : ZMod m)
  else c

/-- The labels in a search reach every label. -/
theorem exists_steps (s : ℤˣ) (c i : ZMod m) : ∃ n : ℕ, c + n * ((s : ℤ) : ZMod m) = i := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨(i - c).val, by simp⟩
  · exact ⟨(c - i).val, by simp⟩

open scoped Classical in
/-- The first point of a nonempty set is at some number of steps, before which there is none. -/
theorem exists_firstPoint_eq (hP : P.Nonempty) (s : ℤˣ) (c : ZMod m) :
    ∃ n : ℕ, firstPoint P s c = c + n * ((s : ℤ) : ZMod m) ∧
      c + n * ((s : ℤ) : ZMod m) ∈ P ∧ ∀ k < n, c + k * ((s : ℤ) : ZMod m) ∉ P := by
  obtain ⟨i, hi⟩ := hP
  obtain ⟨n, hn⟩ := exists_steps s c i
  have h : ∃ n : ℕ, c + n * ((s : ℤ) : ZMod m) ∈ P := ⟨n, hn ▸ hi⟩
  exact ⟨Nat.find h, dif_pos h, Nat.find_spec h, fun k hk => Nat.find_min h hk⟩

omit [NeZero m] in
open scoped Classical in
/-- The first point is the one before which there is none. -/
theorem firstPoint_eq_of_forall {n : ℕ} (hn : c + n * ((s : ℤ) : ZMod m) ∈ P)
    (hlt : ∀ k < n, c + k * ((s : ℤ) : ZMod m) ∉ P) :
    firstPoint P s c = c + n * ((s : ℤ) : ZMod m) := by
  have h : ∃ n : ℕ, c + n * ((s : ℤ) : ZMod m) ∈ P := ⟨n, hn⟩
  rw [firstPoint, dif_pos h, (Nat.find_eq_iff h).2 ⟨hn, hlt⟩]

/-- The first point of a nonempty set lies in it. -/
theorem firstPoint_mem (hP : P.Nonempty) (s : ℤˣ) (c : ZMod m) : firstPoint P s c ∈ P := by
  obtain ⟨n, hn, hmem, -⟩ := exists_firstPoint_eq hP s c
  exact hn ▸ hmem

omit [NeZero m] in
/-- A search which starts in the set stops at once. -/
theorem firstPoint_of_mem (hc : c ∈ P) : firstPoint P s c = c := by
  simpa using firstPoint_eq_of_forall (n := 0) (s := s) (c := c) (by simpa using hc) (by simp)

/-- A search which starts off the set goes on from the next label. -/
theorem firstPoint_of_notMem (hP : P.Nonempty) (hc : c ∉ P) :
    firstPoint P s c = firstPoint P s (c + ((s : ℤ) : ZMod m)) := by
  obtain ⟨n, hn, hmem, hlt⟩ := exists_firstPoint_eq hP s (c + ((s : ℤ) : ZMod m))
  have hshift : ∀ k : ℕ, c + (k + 1 : ℕ) * ((s : ℤ) : ZMod m) =
      c + ((s : ℤ) : ZMod m) + k * ((s : ℤ) : ZMod m) := fun k => by push_cast; ring
  rw [hn, ← hshift]
  refine firstPoint_eq_of_forall (by rwa [hshift]) fun k hk => ?_
  rcases k with _ | k
  · simpa using hc
  · rw [hshift]
    exact hlt k (by omega)

/-- Searching back from the point found finds the start. -/
theorem firstPoint_reverse (hP : P.Nonempty) (hi : i ∈ P)
    (h : firstPoint P s (i + ((s : ℤ) : ZMod m)) = j) :
    firstPoint P (-s) (j + (((-s : ℤˣ) : ℤ) : ZMod m)) = i := by
  obtain ⟨n, hn, -, hlt⟩ := exists_firstPoint_eq hP s (i + ((s : ℤ) : ZMod m))
  have hneg : (((-s : ℤˣ) : ℤ) : ZMod m) = -((s : ℤ) : ZMod m) := by simp
  have hstart : j + (((-s : ℤˣ) : ℤ) : ZMod m) + n * (((-s : ℤˣ) : ℤ) : ZMod m) = i := by
    rw [hneg, ← h, hn]; ring
  refine (firstPoint_eq_of_forall (n := n) (by rwa [hstart]) fun k hk hmem => ?_).trans hstart
  refine hlt (n - (k + 1)) (by omega) ?_
  convert hmem using 1
  rw [hneg, ← h, hn, Nat.cast_sub (by omega : k + 1 ≤ n)]
  push_cast
  ring

/-- A search for a smaller set passes through the first point of a larger one. -/
theorem firstPoint_subset (hQ : Q.Nonempty) (hQP : Q ⊆ P) (s : ℤˣ) (c : ZMod m) :
    firstPoint Q s (firstPoint P s c) = firstPoint Q s c := by
  obtain ⟨n, hn, -, hlt⟩ := exists_firstPoint_eq (hQ.mono hQP) s c
  rw [hn]
  clear hn
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have h0 : c ∉ Q := fun h => hlt 0 (by omega) (hQP (by simpa using h))
    rw [firstPoint_of_notMem hQ h0, ← ih (c + ((s : ℤ) : ZMod m)) fun k hk => ?_]
    · congr 1
      push_cast
      ring
    · have := hlt (k + 1) (by omega)
      push_cast at this
      convert this using 2
      ring

/-- Up to the first point of a larger set there is none of a smaller one, and there the searches
agree. -/
theorem firstPoint_eq_of_subset (hQ : Q.Nonempty) (hQP : Q ⊆ P) (hmem : firstPoint P s c ∈ Q) :
    firstPoint Q s c = firstPoint P s c := by
  rw [← firstPoint_subset hQ hQP s c, firstPoint_of_mem hmem]

end LabelledGraph

end Canon
