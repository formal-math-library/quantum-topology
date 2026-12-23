/-
The signs of the three closings of a cut crossing: the table of the ports.
-/
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The table of the ports of a cut crossing

A crossing is cut out along a box with four ports, numbered counterclockwise by `Fin 4`.  The
rest of the link meets the box in two strips, the first from the port `a` to the port `b` and
the second from the port `c` to the port `d`.  A closing of the cut joins the ports in pairs
inside the box, by strips that make no turn (the crossing) or a quarter turn to the right or to
the left (the smoothings).

This file contains the bookkeeping of the signs of the three closings.  The sign of a strip
inside the box is the product of the values of a potential `g` at its two ends, where `g d k`
stands for the value at the port `d` and at the direction that makes `k` quarter turns with the
first axis, and `g d (k + 4) = -g d k`.

## Main definitions and results

* `Skein.FrameSign.Flip.quarterTurn d d'`: the number of quarter turns to the left of a strip
  that enters the box at the port `d` and leaves it at the port `d'`.
* `Skein.FrameSign.Flip.closeVal g d d'`: the sign of such a strip.
* `Skein.FrameSign.Flip.sigma ι a b c d`: the sign of the closing along the pairing `ι`,
  relative to the common factor of all closings.
* `Skein.FrameSign.Flip.sigma_eq_neg`: each smoothing has the sign opposite to that of the
  crossing.
-/

namespace Skein

namespace FrameSign

namespace Flip

/-- The number of quarter turns to the left made by a strip that enters the box at the port `d`
and leaves it at the port `d'`: none if the ports are opposite, one to the right (`-1`) if `d'`
is the port after `d`, one to the left if `d'` is the port before `d`. -/
def quarterTurn (d d' : Fin 4) : ℤ :=
  if d' = d + 1 then -1 else if d' = d + 3 then 1 else 0

/-- The direction in which a strip leaves the box at the port `d'`, after entering at the port
`d` in the direction `d + 2` and making its quarter turns, is the direction `d'` up to full
turns; the sign records the parity of the number of these full turns. -/
def closeSign (d d' : Fin 4) : ℤˣ :=
  if (d.val : ℤ) + 2 + quarterTurn d d' = d'.val then 1 else -1

/-- The sign of a strip inside the box that enters at the port `d` and leaves at the port `d'`,
for a potential `g`: the product of the values of `g` at the two ends. -/
def closeVal (g : Fin 4 → ℤ → ℤˣ) (d d' : Fin 4) : ℤˣ :=
  g d (d.val + 2) * g d' (d.val + 2 + quarterTurn d d')

/-- The sign of a strip inside the box in terms of the values of the potential at the standard
directions of its two ports. -/
theorem closeVal_eq {g : Fin 4 → ℤ → ℤˣ} (hg : ∀ d k, g d (k + 4) = -g d k) {d d' : Fin 4}
    (h : d ≠ d') :
    closeVal g d d' = g d (d.val + 2) * g d' d'.val * closeSign d d' := by
  have h0 := hg 0 0
  have h1 := hg 1 1
  have h2 := hg 2 2
  norm_num at h0 h1 h2
  fin_cases d <;> fin_cases d' <;>
    simp [closeVal, closeSign, quarterTurn, h0, h1, h2] at h ⊢

/-- The product of a unit of the integers with itself and a third unit. -/
theorem units_mul_self_mul (x y : ℤˣ) : x * (x * y) = y := by
  rw [← mul_assoc, Int.units_mul_self, one_mul]

/-- The common factor of the signs of all closings: the values of the potential at the ends of
the two strips outside the box. -/
def common (g : Fin 4 → ℤ → ℤˣ) (a b c d : Fin 4) : ℤˣ :=
  g b (b.val + 2) * g d (d.val + 2) * g a a.val * g c c.val

/-- The closing that joins the end of each strip to its own beginning: two closed curves.  Here
`z` stands for the sign of the rest of the link and `l₀`, `l₁` for the signs of the two strips
outside the box. -/
theorem closing_two {g : Fin 4 → ℤ → ℤˣ} (hg : ∀ d k, g d (k + 4) = -g d k) {a b c d : Fin 4}
    (hab : b ≠ a) (hcd : d ≠ c) (z l₀ l₁ : ℤˣ) :
    z * (l₀ * l₁) * (closeVal g b a * closeVal g d c) =
      z * l₀ * l₁ * common g a b c d * (closeSign b a * closeSign d c) := by
  rw [closeVal_eq hg hab, closeVal_eq hg hcd, common]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- The closing that joins the end of each strip to the beginning of the other: one closed
curve, whence the sign `-1` in front. -/
theorem closing_one {g : Fin 4 → ℤ → ℤˣ} (hg : ∀ d k, g d (k + 4) = -g d k) {a b c d : Fin 4}
    (hbc : b ≠ c) (hda : d ≠ a) (z l₀ l₁ : ℤˣ) :
    -1 * z * (l₀ * l₁) * (closeVal g b c * closeVal g d a) =
      z * l₀ * l₁ * common g a b c d * -(closeSign b c * closeSign d a) := by
  rw [closeVal_eq hg hbc, closeVal_eq hg hda, common]
  simp only [mul_assoc, mul_comm, mul_left_comm, mul_neg, neg_mul, one_mul]

/-- The closing that joins the two ends to each other and the two beginnings to each other,
after the second strip has been reversed: one closed curve.  The sign of the reversed strip is
the sign `l₁` of the strip times the signs of the half turns of its first and last frames. -/
theorem closing_reversed {g : Fin 4 → ℤ → ℤˣ} (hg : ∀ d k, g d (k + 4) = -g d k)
    {a b c d : Fin 4} (hbd : b ≠ d) (hca : c ≠ a) (z l₀ l₁ : ℤˣ) :
    -1 * z * (l₀ * (l₁ * (g c c.val * g c (c.val + 2)) * (g d (d.val + 2) * g d (d.val + 4)))) *
        (closeVal g b d * closeVal g c a) =
      z * l₀ * l₁ * common g a b c d * (closeSign b d * closeSign c a) := by
  rw [closeVal_eq hg hbd, closeVal_eq hg hca, common, hg d d.val]
  simp only [mul_assoc, mul_comm, mul_left_comm, mul_neg, neg_mul, one_mul, neg_neg,
    units_mul_self_mul]

/-- The sign of the closing along the pairing `ι` of the ports, relative to the common factor:
the strips outside the box run from `a` to `b` and from `c` to `d`. -/
def sigma (ι : Fin 4 → Fin 4) (a b c d : Fin 4) : ℤˣ :=
  if ι b = a then closeSign b a * closeSign d c
  else if ι b = c then -(closeSign b c * closeSign d a)
  else closeSign b d * closeSign c a

/-- The pairing of the ports of the crossing: opposite ports. -/
def crossPairing (d : Fin 4) : Fin 4 := d + 2

/-- **The table.**  A smoothing of a cut crossing joins every port to a neighbouring port; its
closing has the sign opposite to that of the crossing, for every position of the ends of the two
strips outside the box. -/
theorem sigma_eq_neg {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sigma μ a b c d = -sigma crossPairing a b c d := by
  have key : ∀ x a b c d : Fin 4, x = b + 1 ∨ x = b + 3 → a ≠ b → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → c ≠ d →
      (if x = a then closeSign b a * closeSign d c
        else if x = c then -(closeSign b c * closeSign d a)
        else closeSign b d * closeSign c a) = -sigma crossPairing a b c d := by
    decide
  exact key (μ b) a b c d (hμ b) hab hac had hbc hbd hcd

end Flip

end FrameSign

end Skein
