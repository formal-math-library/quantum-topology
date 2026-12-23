/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.Wall.CapPiece
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# The pieces of the surgery at the cap

In the picture of an exchange of states the third tangle is the first one with the two standard
strands replaced by the standard cap.  A parametrisation of the third tangle is obtained from a
parametrisation `(c, a)` with standard strands of the first (`Skein.KRel.IsStrandParam`) by
surgery: the rectangles of the two strands are cut where the strands pass `x₀ = 19/8`, and the
two loose ends are joined by the cap.  This file defines the pieces of this surgery, as a system
of pieces in the sense of `Skein.RibbonSurgery.IsPieceSystem`, indexed by
`Option (Fin n ⊕ Fin m)`:

* `some (Sum.inl i)`: the closed band `c i`, of length `1`, its two ends mated to each other;
* `some (Sum.inr j)`: the rectangle `a j` without the parts of the standard strands as far as
  `x₀ = 19/8`, read at unit speed from its first remaining parameter; a cut end is mated with an
  end of the cap, the other ends have no mates;
* `none`: the cap from the point over `x₀ = 19/8` of the upper strand to the point over
  `x₀ = 19/8` of the lower strand, read at the speed `μu + μl`, so that the strands are run
  through at the speeds `μu` and `μl` of the two rectangles.

Whether the two strands lie on two rectangles or on one does not matter here.

## Main definitions

* `Skein.KRel.capTrim ju jl eu el μu μl j e`: the length cut off at the end `e` of the
  rectangle `j`.
* `Skein.KRel.capPieceMap ju jl eu el μu μl ψ f q c a`, `Skein.KRel.capPieceLen ju jl eu el μu μl`,
  `Skein.KRel.capPieceMate ju jl eu el`: the pieces, their lengths and the mating of their ends.
-/

open Set

noncomputable section

namespace Skein.KRel

variable {n m : ℕ} (ju jl : Fin m) (eu el : Bool) (μu μl : ℝ)

/-- The length which the surgery at the cap cuts off at the end `e` of the rectangle `j`: the
part of a standard strand as far as `x₀ = 19/8`, for the two ends of the strands, and nothing
for the other ends. -/
def capTrim (j : Fin m) (e : Bool) : ℝ :=
  if (j, e) = (ju, eu) then 19 / 8 / μu else if (j, e) = (jl, el) then 19 / 8 / μl else 0

/-- The first lengthwise parameter of the piece of a band: `0` for a closed band, the length
cut off at its first end for a rectangle. -/
def capPieceStart : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 0) fun j => capTrim ju jl eu el μu μl j false

/-- The lengths of the pieces of the surgery at the cap. -/
def capPieceLen : Option (Fin n ⊕ Fin m) → ℝ
  | some (Sum.inl _) => 1
  | some (Sum.inr j) => 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true
  | none => 1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl)

/-- The mating of the ends of the pieces of the surgery at the cap: the two ends of a closed
band are mated; the first end of the cap is mated with the cut end of the upper strand, its
second end with the cut end of the lower strand; the other ends of the rectangles have no
mates. -/
def capPieceMate :
    Option (Fin n ⊕ Fin m) × Bool → Option (Option (Fin n ⊕ Fin m) × Bool)
  | (some (Sum.inl i), e) => some (some (Sum.inl i), !e)
  | (some (Sum.inr j), e) =>
    if (j, e) = (ju, eu) then some (none, false)
    else if (j, e) = (jl, el) then some (none, true) else none
  | (none, false) => some (some (Sum.inr ju), eu)
  | (none, true) => some (some (Sum.inr jl), el)

variable {S : Type*} (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (q : ℝ → ℝ)
  (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)

/-- The pieces of the surgery at the cap: the bands of the parametrisation, the rectangles of
the two strands without the strands as far as `x₀ = 19/8`, and the cap `capPiece ψ f q` between
its two points over `x₀ = 19/8`, run through at the speed `μu + μl`. -/
def capPieceMap : Option (Fin n ⊕ Fin m) → ℝ × ℝ → S × ℝ
  | some k => fun p => Sum.elim c a k (capPieceStart ju jl eu el μu μl k + p.1, p.2)
  | none => fun p => capPiece ψ f q ((μu + μl) * (p.1 - 1 / (8 * μu)), p.2)

@[simp]
theorem capPieceMap_some (k : Fin n ⊕ Fin m) (p : ℝ × ℝ) :
    capPieceMap ju jl eu el μu μl ψ f q c a (some k) p =
      Sum.elim c a k (capPieceStart ju jl eu el μu μl k + p.1, p.2) :=
  rfl

@[simp]
theorem capPieceMap_none (p : ℝ × ℝ) :
    capPieceMap ju jl eu el μu μl ψ f q c a none p =
      capPiece ψ f q ((μu + μl) * (p.1 - 1 / (8 * μu)), p.2) :=
  rfl

/-! ### The lengths cut off -/

section Trim

variable {m : ℕ} {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- The length cut off at the end of the upper strand. -/
theorem capTrim_upper : capTrim ju jl eu el μu μl ju eu = 19 / 8 / μu :=
  if_pos rfl

/-- The length cut off at the end of the lower strand. -/
theorem capTrim_lower (hne : (ju, eu) ≠ (jl, el)) :
    capTrim ju jl eu el μu μl jl el = 19 / 8 / μl := by
  rw [capTrim, if_neg hne.symm, if_pos rfl]

/-- Nothing is cut off at an end which is not the end of a strand. -/
theorem capTrim_of_ne {j : Fin m} {e : Bool} (h1 : (j, e) ≠ (ju, eu)) (h2 : (j, e) ≠ (jl, el)) :
    capTrim ju jl eu el μu μl j e = 0 := by
  rw [capTrim, if_neg h1, if_neg h2]

/-- The lengths cut off are not negative. -/
theorem capTrim_nonneg (hμu : 0 ≤ μu) (hμl : 0 ≤ μl) (j : Fin m) (e : Bool) :
    0 ≤ capTrim ju jl eu el μu μl j e := by
  unfold capTrim
  split_ifs <;> positivity

end Trim

end Skein.KRel
