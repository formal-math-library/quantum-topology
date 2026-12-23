import Canon.Other.Proofs.Lemmas.Algebra.DoubleCrossing
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Crossings round a fixed strand

For a loop `l` of the first moving strand round a fixed one and exchanges `P` of neighbouring
moving strands, the loop of the strand `m` is `P (m - 1) ⋯ P 0 * l * P 0 ⋯ P (m - 1)`. If the
fixed strand is the first one of a sequence of exchanges `B`, so that `l = B 0 * B 0` and
`P i = B (i + 1)`, these are the double crossings of `B`.

## Main definitions

* `Canon.loopCrossing`: the loop of one strand.
* `Canon.fullLoop`: the product of the loops of the first strands.

## Main results

* `Canon.prod_doubleCrossing_eq_fullLoop`
-/

namespace Canon

variable {M : Type*} [Monoid M] (l : M) (P : ℕ → M)

/-- The loop of the strand `m` round the fixed strand and the strands before it. -/
def loopCrossing : ℕ → M
  | 0 => l
  | m + 1 => P m * loopCrossing m * P m

/-- The product of the loops of the first `m` strands. -/
def fullLoop (m : ℕ) : M :=
  ((List.range m).map (loopCrossing l P)).prod

@[simp]
theorem loopCrossing_zero : loopCrossing l P 0 = l :=
  rfl

theorem loopCrossing_succ (m : ℕ) : loopCrossing l P (m + 1) = P m * loopCrossing l P m * P m :=
  rfl

/-- A monoid map carries loops to loops. -/
theorem map_loopCrossing {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (φ : F)
    (m : ℕ) : φ (loopCrossing l P m) = loopCrossing (φ l) (fun i => φ (P i)) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [loopCrossing_succ, ih]

/-- A monoid map carries products of loops to those of the images. -/
theorem map_fullLoop {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N] (φ : F)
    (m : ℕ) : φ (fullLoop l P m) = fullLoop (φ l) (fun i => φ (P i)) m := by
  simp [fullLoop, map_list_prod, Function.comp_def, map_loopCrossing]

variable (B : ℕ → M)

/-- A double crossing is a loop round the first strand. -/
theorem doubleCrossing_succ_eq_loopCrossing (m : ℕ) :
    doubleCrossing B (m + 1) = loopCrossing (B 0 * B 0) (fun i => B (i + 1)) m := by
  induction m with
  | zero => simp [doubleCrossing_succ]
  | succ m ih => rw [doubleCrossing_succ, ih, loopCrossing_succ]

/-- The full twist of the first strands is the product of loops round the first one. -/
theorem prod_doubleCrossing_eq_fullLoop (m : ℕ) :
    ((List.range (m + 1)).map (doubleCrossing B)).prod =
      fullLoop (B 0 * B 0) (fun i => B (i + 1)) m := by
  simp [List.range_succ_eq_map, fullLoop, Function.comp_def, doubleCrossing_succ_eq_loopCrossing]

end Canon
