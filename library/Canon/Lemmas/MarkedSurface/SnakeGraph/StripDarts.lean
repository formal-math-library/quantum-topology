/-
The strip of darts of a path of triangles.
-/
import Canon.Lemmas.Cluster.SnakeGraph.Strip
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The strip of a path of triangles

A path of triangles with at least one crossing is a strip: its first dart is the side left first,
and each further triangle is left either by the side after the one it was entered by or by the
side before it.

## Main definitions

* `MarkedSurface.CrossingPath.exitDart`, `entryDart`, `turnBits`: the sides and the two choices.

## Main results

* `MarkedSurface.CrossingPath.stripDarts_turnBits`: the darts of the strip are the entry sides.
-/

open Cluster.Farey

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The side by which the triangle `face j` is left, as a dart. -/
def exitDart (j : Fin d) : F × Fin 3 :=
  (c.face j.castSucc, c.exit j)

/-- The side by which the triangle `face (j + 1)` is entered, as a dart. -/
def entryDart (j : Fin d) : F × Fin 3 :=
  (c.face j.succ, c.entry j)

/-- For each triangle between two crossings, whether it is left by the side before the one by
which it was entered. -/
def turnBits : List Bool :=
  List.ofFn fun j : Fin (d - 1) =>
    decide (c.exit ⟨j + 1, by omega⟩ ≠ c.entry ⟨j, by omega⟩ + 1)

/-- The side left by, from the side entered by and the choice. -/
theorem exit_succ_eq (j : ℕ) (hj : j + 1 < d) :
    c.exit ⟨j + 1, hj⟩ = c.entry ⟨j, by omega⟩ +
      (bif decide (c.exit ⟨j + 1, hj⟩ ≠ c.entry ⟨j, by omega⟩ + 1) then 2 else 1) := by
  have h := c.entry_ne_exit ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
  generalize c.exit ⟨j + 1, hj⟩ = a at h ⊢
  generalize c.entry ⟨j, by omega⟩ = b at h ⊢
  revert a b
  decide

/-- The list of turns from a crossing on. -/
theorem turnBits_drop (j : ℕ) (hj : j + 1 < d) :
    c.turnBits.drop j =
      decide (c.exit ⟨j + 1, hj⟩ ≠ c.entry ⟨j, by omega⟩ + 1) :: c.turnBits.drop (j + 1) := by
  rw [turnBits, List.drop_eq_getElem_cons (by simpa using (by omega : j < d - 1)),
    List.getElem_ofFn]

/-- The next dart of the strip after an entry side is the next entry side. -/
theorem stripNext_entryDart {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (j : ℕ) (hj : j + 1 < d) :
    stripNext (fun a => (a.1, a.2 + 1)) glue (c.entryDart ⟨j, by omega⟩)
        (decide (c.exit ⟨j + 1, hj⟩ ≠ c.entry ⟨j, by omega⟩ + 1)) =
      c.entryDart ⟨j + 1, hj⟩ := by
  conv_rhs => rw [← hglue]
  rw [stripNext]
  congr 1
  have hf : (⟨j, by omega⟩ : Fin d).succ = (⟨j + 1, hj⟩ : Fin d).castSucc := Fin.ext rfl
  have hexit := c.exit_succ_eq j hj
  simp only [exitDart, entryDart, hf]
  cases hb : decide (c.exit ⟨j + 1, hj⟩ ≠ c.entry ⟨j, by omega⟩ + 1) <;>
    simp only [hb, cond_true, cond_false] at hexit ⊢ <;>
    simp only [hexit, add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]

/-- **The darts of the strip of a path are its entry sides.** -/
theorem stripDarts_turnBits {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (hd : 0 < d) :
    stripDarts (fun a => (a.1, a.2 + 1)) glue (glue (c.exitDart ⟨0, hd⟩)) c.turnBits =
      List.ofFn c.entryDart := by
  suffices key : ∀ i j (hj : j < d), i + j + 1 = d →
      stripDarts (fun a => (a.1, a.2 + 1)) glue (c.entryDart ⟨j, hj⟩) (c.turnBits.drop j) =
        (List.ofFn c.entryDart).drop j by
    simpa [hglue] using key (d - 1) 0 hd (by omega)
  intro i
  induction i with
  | zero =>
    intro j hj h
    rw [List.drop_eq_getElem_cons (l := List.ofFn c.entryDart) (by simpa using hj),
      List.getElem_ofFn, List.drop_eq_nil_of_le (as := c.turnBits) (by simp [turnBits]; omega),
      List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ i ih =>
    intro j hj h
    rw [c.turnBits_drop j (by omega), stripDarts, c.stripNext_entryDart hglue j (by omega),
      ih (j + 1) (by omega) (by omega),
      List.drop_eq_getElem_cons (l := List.ofFn c.entryDart) (i := j) (by simpa using hj),
      List.getElem_ofFn]

end MarkedSurface.CrossingPath
