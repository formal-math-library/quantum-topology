/-
Surfaces that are glued from polygons with numbered sides.
-/
import Canon.Lemmas.Links3.Surface.FlagCells
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card

/-!
# Surfaces glued from polygons with numbered sides

* `Published3.FlagSurface.ofSides`: the surface that is glued from polygons.
* `Published3.FlagSurface.cellOf_eq_iff_of_turn`: when two flags are in one cell, from a name for
  the cell of every flag.
* `Published3.FlagSurface.ncard_cell_of_name`: the number of cells with a property, from the names.
* `Published3.FlagSurface.ncard_image_pair`: the number of pairs in a set of pairs of flags.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.FlagSurface

section Sides

variable {ι : Type*} [DecidableEq ι]

/-- The switches between the ends of the sides of polygons: see `Published3.FlagSurface.ofSides`. -/
def sideSwitch (next mate : Equiv.Perm ι) : Fin 3 → ι × Bool → ι × Bool
  | 0, (s, b) => (s, !b)
  | 1, (s, true) => (next s, false)
  | 1, (s, false) => (next.symm s, true)
  | 2, (s, b) => (mate s, if mate s = s then b else !b)

theorem sideSwitch_involutive (next : Equiv.Perm ι) {mate : Equiv.Perm ι}
    (h : ∀ s, mate (mate s) = s) : ∀ k, Function.Involutive (sideSwitch next mate k)
  | 0, (s, b) => by simp [sideSwitch]
  | 1, (s, true) => by simp [sideSwitch]
  | 1, (s, false) => by simp [sideSwitch]
  | 2, (s, b) => by
    by_cases hs : mate s = s
    · simp [sideSwitch, hs]
    · simp [sideSwitch, hs, h, Ne.symm hs]

/-- The surface that is glued from polygons with sides in `ι`, where `next` passes to the next side
of a polygon and `mate` to the side to which a side is glued in the opposite direction.  The sides
that `mate` fixes are on the boundary.  The flag `(s, false)` is the side `s` with its start and the
flag `(s, true)` the side with its end. -/
def ofSides (next mate : Equiv.Perm ι) (h : ∀ s, mate (mate s) = s) :
    FlagSurface (ι × Bool) where
  switch k := (sideSwitch_involutive next h k).toPerm
  switch_switch := sideSwitch_involutive next h
  switch_comm := fun (s, b) => by by_cases hs : mate s = s <;> simp [sideSwitch, hs]
  switch_zero_ne := fun (s, b) => by simp [sideSwitch]
  switch_one_ne := fun (s, b) => by cases b <;> simp [sideSwitch]
  switch_two_ne := fun (s, b) => by by_cases hs : mate s = s <;> simp [sideSwitch, hs]

end Sides

variable {Φ V : Type*} {S : FlagSurface Φ} {k : Fin 3}

/-- When two flags are in one cell, from a name `f` for the cell of every flag, and a flag `r` for
every name that is reached by turning round the cell. -/
theorem cellOf_eq_iff_of_turn {s : Fin 3 → Φ → Φ} (hs : ∀ k x, S.switch k x = s k x)
    (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) (f : Φ → V) (r : V → Φ)
    (hf : ∀ x, f (s i x) = f x ∧ f (s j x) = f x) (n : ℕ)
    (h : ∀ x, ∃ m ∈ Finset.range n,
      (s i ∘ s j)^[m] x = r (f x) ∨ s j ((s i ∘ s j)^[m] x) = r (f x)) {x y : Φ} :
    S.cellOf k x = S.cellOf k y ↔ f x = f y := by
  have hi' : ∀ x, S.cellOf k (s i x) = S.cellOf k x := fun x => hs i x ▸ cellOf_switch hi x
  have hj' : ∀ x, S.cellOf k (s j x) = S.cellOf k x := fun x => hs j x ▸ cellOf_switch hj x
  have hit : ∀ m x, S.cellOf k ((s i ∘ s j)^[m] x) = S.cellOf k x := fun m x => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.comp_apply, hi', hj', ih]
  have hrep : ∀ x, S.cellOf k x = S.cellOf k (r (f x)) := fun x => by
    obtain ⟨m, -, h | h⟩ := h x
    · rw [← h, hit]
    · rw [← h, hj', hit]
  refine ⟨fun hxy => eq_of_cellOf_eq (fun l hl x => ?_) hxy, fun hxy => by
    rw [hrep x, hrep y, hxy]⟩
  obtain rfl | rfl : l = i ∨ l = j := by omega
  · exact hs l x ▸ (hf x).1
  · exact hs l x ▸ (hf x).2

/-- The number of cells with a property is the number of their names. -/
theorem ncard_cell_of_name {f : Φ → V} (hf : Function.Surjective f)
    (h : ∀ x y, S.cellOf k x = S.cellOf k y ↔ f x = f y) {p : S.Cell k → Prop} {q : V → Prop}
    (hpq : ∀ x, p (S.cellOf k x) ↔ q (f x)) : {c | p c}.ncard = {v | q v}.ncard := by
  let g : S.Cell k → V := Quotient.lift f fun x y hxy => (h x y).1 (Quotient.sound hxy)
  have hg : ∀ x, g (S.cellOf k x) = f x := fun _ => rfl
  have hinj : Function.Injective g := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    exact (h x y).2 hxy
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨x, rfl⟩ := S.cellOf_surjective k c
    exact (hpq x).1 hc
  · intro hv
    obtain ⟨x, rfl⟩ := hf v
    exact ⟨S.cellOf k x, (hpq x).2 hv, hg x⟩

/-- The number of pairs that a function makes with the elements of a set. -/
theorem ncard_image_pair [Fintype Φ] [DecidableEq Φ] (f : Φ → Φ) (p : Φ → Prop) [DecidablePred p] :
    ((fun x => ({x, f x} : Set Φ)) '' {x | p x}).ncard =
      ((Finset.univ.filter p).image fun x => ({x, f x} : Finset Φ)).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext s
  simp

end Published3.FlagSurface
