import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList
import Canon.Other.Proofs.Lemmas.Complexity.Program.UnaryInt

/-!
# Square tables and the remainder on programs

A matrix is handled by programs as a list of rows. Building such a table from a computed entry
function, reading an entry and the remainder of numbers in unary are polynomial-time.

## Main definitions

* `Canon.Complexity.table`, `Canon.Complexity.entry`: tables and their entries.

## Main results

* `Canon.Complexity.IsPolyTimeFun.table`, `entry`, `mod`.
-/

namespace Canon.Complexity

variable {α β : Type}

/-- The square table of a function of two indices. -/
def table (n : ℕ) (f : ℕ → ℕ → β) : List (List β) :=
  (List.range n).map fun i => (List.range n).map (f i)

/-- An entry of a table, with a default outside it. -/
def entry (L : List (List β)) (d : β) (i j : ℕ) : β :=
  (((L[i]?).getD [])[j]?).getD d

/-- An entry inside a table is the value of the function. -/
theorem entry_table {n : ℕ} {f : ℕ → ℕ → β} {d : β} {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry (table n f) d i j = f i j := by
  simp [entry, table, hi, hj]

variable [BitCoded α] [BitCoded β]

/-- A table with short entries has a short code. -/
theorem length_code_table_le {n C : ℕ} {f : ℕ → ℕ → β}
    (h : ∀ i < n, ∀ j < n, (code (f i j)).length ≤ C) :
    (code (table n f)).length ≤ n * (2 * (n * (2 * C + 1)) + 1) := by
  refine (length_code_list_le (C := n * (2 * C + 1)) fun row hrow => ?_).trans_eq (by simp [table])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hrow
  refine (length_code_list_le (C := C) fun b hb => ?_).trans_eq (by simp)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  exact h i (List.mem_range.1 hi) j (List.mem_range.1 hj)

namespace IsPolyTimeFun

/-- A table of computed entries. -/
theorem table {n : α → ℕ} {F : α → ℕ → ℕ → β} (hn : IsPolyTimeFun n)
    (hF : IsPolyTimeFun fun p : (α × ℕ) × ℕ => F p.1.1 p.1.2 p.2) :
    IsPolyTimeFun fun a => table (n a) (F a) :=
  hn.listRange.map (g := fun a i => (List.range (n a)).map (F a i))
    ((hn.comp IsPolyTimeFun.id.fst).listRange.map (g := fun (q : α × ℕ) j => F q.1 q.2 j) hF)

/-- An entry at computed indices. -/
theorem entry {L : α → List (List β)} {d : α → β} {i j : α → ℕ} (hL : IsPolyTimeFun L)
    (hd : IsPolyTimeFun d) (hi : IsPolyTimeFun i) (hj : IsPolyTimeFun j) :
    IsPolyTimeFun fun a => entry (L a) (d a) (i a) (j a) :=
  (((hL.getElem? hi).getD (const [])).getElem? hj).getD hd

/-- A remainder. -/
theorem mod {f g : α → ℕ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a % g a :=
  (hf.tsub (hg.mul (ProgramComputableOn.unaryDiv hf hg))).congr fun a => by
    rw [Nat.mod_eq_sub]

end IsPolyTimeFun

end Canon.Complexity
