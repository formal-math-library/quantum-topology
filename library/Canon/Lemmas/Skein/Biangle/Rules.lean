/-
The rules of the stated skein module for the biangle invariant of a picture.
-/
import Canon.Lemmas.Skein.Biangle.Calculus
import Canon.Lemmas.Skein.Biangle.Relations

/-!
# The skein rules for the biangle invariant

The biangle invariant `Skein.Biangle.eval w W s t` of a picture satisfies the exchange rules of
the stated skein module, with `A = w⁻²`:

* `Skein.Biangle.eval_exchange_right`, `Skein.Biangle.eval_exchange_left`: the exchange of the
  states `1` and `-1` of two consecutive ends of the right edge, or of the left edge, against
  the picture in which an arc joins the two ends.

The values of an arc returning to an edge beside that edge are
`Skein.Biangle.eval_concat_returnRight` and `Skein.Biangle.eval_cons_returnLeft`.

Beside the left edge, a returning arc whose two legs cross has the value of
`Skein.Biangle.eval_cons_cross_returnLeft`, and the states of two consecutive ends of the left
edge whose strands cross are exchanged by `Skein.Biangle.eval_exchange_left_cross`.
-/

open Skein.IsQuantumTrace (unitPow unitPow_mul unitPow_zero unitPow_natCast)

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-- **The exchange of two states at the right edge.**  For two consecutive ends of the right
edge, the invariant with the state `1` at the lower end and `-1` at the higher end is `w⁻⁴`
times the invariant with the two states exchanged, plus `w` times the invariant of the picture
in which an arc joins the two ends. -/
theorem eval_exchange_right (w : Rˣ) (W : List Slice) (s a b : List ℤˣ) :
    eval (R := R) w W s (a ++ 1 :: -1 :: b) =
      ((w⁻¹ ^ 4 : Rˣ) : R) * eval w W s (a ++ -1 :: 1 :: b) +
        (w : R) * eval w (W ++ [⟨a.length, .returnLeft⟩]) s (a ++ b) := by
  have hs : ∀ f : ℤˣ → R, ∑ ε : ℤˣ, f ε = f 1 + f (-1) := fun f => Finset.sum_pair (by decide)
  have h1 : (w : R) * unitPow w (-5) = unitPow w (-4) := by
    have := unitPow_mul (R := R) w 1 (-5)
    rwa [show unitPow (R := R) w 1 = (w : R) by simp [unitPow]] at this
  have h2 : (w : R) * unitPow w (-1) = 1 := by
    have := unitPow_mul (R := R) w 1 (-1)
    rwa [show unitPow (R := R) w 1 = (w : R) by simp [unitPow], show (1 : ℤ) + -1 = 0 by norm_num,
      unitPow_zero] at this
  have h3 : ((w⁻¹ ^ 4 : Rˣ) : R) = unitPow w (-4) := by
    rw [← unitPow_natCast, unitPow_inv]
    rfl
  rw [eval_concat_returnLeft, hs, hs, hs]
  simp only [returnValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false, mul_zero,
    zero_add, add_zero]
  rw [h3]
  linear_combination (eval w W s (a ++ -1 :: 1 :: b)) * h1 -
    (eval w W s (a ++ 1 :: -1 :: b)) * h2

/-- **The exchange of two states at the left edge.**  For two consecutive ends of the left
edge, the invariant with the state `-1` at the lower end and `1` at the higher end is `w⁴`
times the invariant with the two states exchanged, plus `w⁻¹` times the invariant of the
picture in which an arc joins the two ends. -/
theorem eval_exchange_left (w : Rˣ) (W : List Slice) (a b t : List ℤˣ) :
    eval (R := R) w W (a ++ -1 :: 1 :: b) t =
      ((w ^ 4 : Rˣ) : R) * eval w W (a ++ 1 :: -1 :: b) t +
        ((w⁻¹ : Rˣ) : R) * eval w (⟨a.length, .returnRight⟩ :: W) (a ++ b) t := by
  have hs : ∀ f : ℤˣ → R, ∑ ε : ℤˣ, f ε = f 1 + f (-1) := fun f => Finset.sum_pair (by decide)
  have h1 : unitPow (R := R) w (-1) * unitPow w 5 = unitPow w 4 := unitPow_mul w (-1) 5
  have h2 : unitPow (R := R) w (-1) * unitPow w 1 = 1 := by
    rw [unitPow_mul, show (-1 : ℤ) + 1 = 0 by norm_num, unitPow_zero]
  have h3 : ((w ^ 4 : Rˣ) : R) = unitPow w 4 := by
    rw [← unitPow_natCast]
    rfl
  rw [eval_cons_returnRight, hs, hs, hs, val_inv_eq_unitPow, h3]
  simp only [returnRightValue_eq_unitPow, one_ne_neg_one, neg_one_ne_one, if_true, if_false,
    zero_mul, zero_add, add_zero]
  linear_combination (eval w W (a ++ 1 :: -1 :: b) t) * h1 -
    (eval w W (a ++ -1 :: 1 :: b) t) * h2

/-! ### Kinks on returning arcs -/

/-- **A returning arc with crossed legs beside the left edge.**  Two consecutive ends of the
left edge, with the state `ε₂` at the lower end and `ε₁` at the higher, whose strands cross by
`Skein.Biangle.Piece.cross` and are then joined by an arc: the value is that of an arc
returning to the RIGHT edge with these states, times the invariant of the rest. -/
theorem eval_cons_cross_returnLeft (w : Rˣ) (W : List Slice) (a b t : List ℤˣ) (ε₁ ε₂ : ℤˣ) :
    eval (R := R) w (⟨a.length, .cross⟩ :: ⟨a.length, .returnLeft⟩ :: W) (a ++ ε₂ :: ε₁ :: b) t =
      returnRightValue w ε₁ ε₂ * eval w W (a ++ b) t := by
  rw [eval_cross_returnLeft, eval_cons_returnLeft, returnRightValue, mul_assoc]

/-- **The exchange of two states at the left edge, below a crossing.**  For two consecutive
ends of the left edge whose strands cross by `Skein.Biangle.Piece.cross`, the invariant with
the state `1` at the lower end and `-1` at the higher end is `w⁻⁴` times the invariant with the
two states exchanged, plus `w` times the invariant of the picture in which an arc joins the two
strands instead: the rule of the right edge (`Skein.Biangle.eval_exchange_right`). -/
theorem eval_exchange_left_cross (w : Rˣ) (W : List Slice) (a b t : List ℤˣ) :
    eval (R := R) w (⟨a.length, .cross⟩ :: W) (a ++ 1 :: -1 :: b) t =
      ((w⁻¹ ^ 4 : Rˣ) : R) * eval w (⟨a.length, .cross⟩ :: W) (a ++ -1 :: 1 :: b) t +
        (w : R) * eval w (⟨a.length, .returnRight⟩ :: W) (a ++ b) t := by
  have hw : ((w⁻¹ : Rˣ) : R) * (w : R) = 1 := Units.inv_mul w
  have h := eval_exchange_left w (⟨a.length, .cross⟩ :: W) a b t
  rw [eval_returnRight_cross] at h
  simp only [Units.val_pow_eq_pow_val] at h ⊢
  linear_combination (-((w⁻¹ : Rˣ) : R) ^ 4) * h +
    (eval w (⟨a.length, .cross⟩ :: W) (a ++ 1 :: -1 :: b) t *
        (-(((w⁻¹ : Rˣ) : R) ^ 3 * (w : R) ^ 3 + ((w⁻¹ : Rˣ) : R) ^ 2 * (w : R) ^ 2 +
          ((w⁻¹ : Rˣ) : R) * (w : R) + 1)) +
      eval w (⟨a.length, .returnRight⟩ :: W) (a ++ b) t * (w : R) *
        (((w⁻¹ : Rˣ) : R) ^ 4 * (w : R) ^ 4 + ((w⁻¹ : Rˣ) : R) ^ 3 * (w : R) ^ 3 +
          ((w⁻¹ : Rˣ) : R) ^ 2 * (w : R) ^ 2 + ((w⁻¹ : Rˣ) : R) * (w : R) + 1)) * hw

end Biangle

end Skein
