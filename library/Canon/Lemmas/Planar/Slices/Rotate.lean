/-
Lists of slices whose discs are turned.
-/
import Canon.Lemmas.Planar.Slices.Tight

/-!
# Turned discs

The marked points of a disc in a slice are numbered from the left to the right. Each disc of a list
of slices is turned, so that the numbering begins at another marked point.

## Main definitions

* `PlanarSlices.rotate`: the list of slices with turned discs.
* `PlanarSlices.rotated`: the colours at turned discs.

## Main results

* `PlanarSlices.col_rotate`: the colourings of a list with turned discs.
* `PlanarSlices.Tight.rotate`: turning discs creates no closed string.
-/

open ShadedPlanar

namespace PlanarSlices

variable {ι : Type} {ν ρ : ι → ℕ} {C : Type*} {ε : ℕ}

/-- The colours `d` of the intervals, or of the marked points, of the discs, when the numbering of
the disc `i` begins at the number `ρ i`. -/
def rotated (ν ρ : ι → ℕ) (d : ι → ℕ → C) (i : ι) (m : ℕ) : C :=
  d i ((ρ i + m) % ν i)

/-- The slice with its disc `i` turned: the first `ρ i` marked points are led to the right side. -/
def rotateSlice (ρ : ι → ℕ) : Slice ι → List (Slice ι)
  | .disc p i => sh p (turned (ρ i) i)
  | g => [g]

/-- The list of slices with its discs turned. -/
def rotate (ρ : ι → ℕ) (w : List (Slice ι)) : List (Slice ι) :=
  w.flatMap (rotateSlice ρ)

/-- Discs are turned slice by slice. -/
theorem rotate_cons (ρ : ι → ℕ) (g : Slice ι) (w : List (Slice ι)) :
    rotate ρ (g :: w) = rotateSlice ρ g ++ rotate ρ w :=
  List.flatMap_cons

/-- Nothing changes if no marked point is led to the right side. -/
@[simp]
theorem rotate_zero (w : List (Slice ι)) : rotate (fun _ => 0) w = w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [rotate_cons, ih]
    cases g with
    | disc p i =>
      change sh p (turned 0 i) ++ w = _
      rw [sh_turned, mins_zero, maxes_zero]
      rfl
    | _ => rfl

/-- A slice with a turned disc has as many strands above it as before. -/
theorem runs_rotateSlice {a b : ℕ} {g : Slice ι} (h : Runs ν a [g] b) :
    Runs ν a (rotateSlice ρ g) b := by
  cases g with
  | disc p i => exact (h.2 : _ = b) ▸ (runs_turned (ρ i) i).insert h.1
  | _ => exact h

/-- A list with turned discs fits where the list does. -/
theorem Runs.rotate {a b : ℕ} {w : List (Slice ι)} (h : Runs ν a w b) :
    Runs ν a (rotate ρ w) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    rw [rotate_cons]
    exact (runs_rotateSlice ⟨h.1, rfl⟩).append (ih h.2)

/-- A list with turned discs has the same discs. -/
@[simp]
theorem discs_rotate (w : List (Slice ι)) : discs (rotate ρ w) = discs w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [rotate_cons, discs_append, ih]
    cases g with
    | disc p i =>
      change discs (sh p (turned (ρ i) i)) ++ _ = _
      rw [discs_sh, discs_turned]
      rfl
    | _ => rfl

/-- The colours at a slice with a turned disc. -/
theorem col_rotateSlice (hε : ε ≤ 1) (hρ : ∀ i, ρ i ≤ ν i) {d : ι → ℕ → C} {g : Slice ι}
    {c c' : ℕ → C} : Col ε ν d (rotateSlice ρ g) c c' ↔ SliceCol ε ν (rotated ν ρ d) g c c' := by
  cases g with
  | disc p i =>
    refine (col_turned hε (hρ i)).trans ?_
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k =>
      imp_congr_right fun _ => ?_
    simp only [rotated, Nat.add_mod_mod]
    rfl
  | _ => exact col_singleton

/-- The colourings of a list with turned discs are those of the list, with the colours at the discs
read from the new first marked points. -/
theorem col_rotate (hε : ε ≤ 1) (hρ : ∀ i, ρ i ≤ ν i) {d : ι → ℕ → C} {w : List (Slice ι)}
    {c c' : ℕ → C} : Col ε ν d (rotate ρ w) c c' ↔ Col ε ν (rotated ν ρ d) w c c' := by
  induction w generalizing c with
  | nil => exact Iff.rfl
  | cons g w ih =>
    rw [rotate_cons, col_append]
    exact exists_congr fun c₁ => and_congr (col_rotateSlice hε hρ) ih

/-- Turning discs creates no closed string. -/
theorem Tight.rotate (hρ : ∀ i, ρ i ≤ ν i) {w : List (Slice ι)} (h : Tight ν w) :
    Tight ν (rotate ρ w) := by
  suffices key : ∀ u, Tight ν (u ++ w) → Tight ν (u ++ PlanarSlices.rotate ρ w) from key [] h
  clear h
  induction w with
  | nil => exact fun u h => h
  | cons g w ih =>
    intro u h
    rw [rotate_cons, ← List.append_assoc]
    refine ih _ ((List.append_cons u g w ▸ h).replace ?_ fun c c' => Iff.symm
      ((col_rotateSlice le_rfl hρ (d := fun _ _ => False)).trans col_singleton.symm))
    cases g with
    | disc p i => exact tight_turned (hρ i) p
    | _ => exact tight_singleton ν _

end PlanarSlices
