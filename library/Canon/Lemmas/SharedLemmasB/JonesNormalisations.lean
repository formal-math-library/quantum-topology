import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.ScaledBracket
import Canon.LinkPoly.BracketPolynomial
import Canon.LinkPoly.Jones
import Canon.LinkPoly.UnnormalizedJones

/-!
# Normalisations of the Jones polynomial

The Jones polynomial of a diagram is a state sum in one of several variables, with or without the
factor of a circle, with or without the correction by the writhe.

## Main results

* `SharedLemmasB.JonesNormalisations.coloredJones_two_eq`: the coloured Jones polynomial of colour two
  is the unnormalized Jones polynomial at `q = -A⁻²`, up to a sign given by the number of
  components.
* `SharedLemmasB.JonesNormalisations.mul_jones_eq_bracketPolynomial`: the Jones polynomial at
  `t ^ (1 / 2) = A⁻²` times the value of a circle is the bracket polynomial, corrected by the
  writhe.
-/

namespace SharedLemmasB.JonesNormalisations

open Diagram LaurentPolynomial LinkPoly

/-- The coloured Jones expression of colour two at a unit `A` is the unnormalized one at
`q = -A⁻²`, up to the sign of the number of components. -/
theorem coloredJonesAt_two_eq {R : Type*} [CommRing R] (A q : Rˣ) (hq : q = -A⁻¹ ^ 2) (D : PD)
    (o : D.Orientation) : coloredJonesAt A D o 2 =
      (-1) ^ Fintype.card D.Component * unnormalizedJonesAt q D o := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 D.cable_one_iso
  have h1 := coloredJonesSum_two A D o
  rw [bracketAt_eq_of_isIsoVia _ h, ← pow_mul_qSum A q hq D] at h1
  have h2 : -A⁻¹ ^ 3 * A = q := by
    rw [hq, neg_mul, pow_succ, inv_mul_cancel_right]
  have h3 : (-A⁻¹ ^ 3)⁻¹ * A = -q⁻¹ ^ 2 := by
    rw [inv_mul_eq_iff_eq_mul, neg_mul_neg, hq, inv_pow (-A⁻¹ ^ 2), neg_sq]
    group
  have h4 : (-A⁻¹ ^ 3) ^ D.writhe o * A ^ D.numCrossings =
      (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card *
        q ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        q⁻¹ ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) := by
    rw [writhe_eq_sub, ← congrArg (A ^ ·) (card_pos_add_card_neg D o), zpow_sub, zpow_natCast,
      zpow_natCast, pow_add, mul_mul_mul_comm, ← mul_pow, ← inv_pow, ← mul_pow, h2, h3, neg_pow,
      ← pow_mul]
    exact mul_left_comm .. |>.trans (mul_assoc ..).symm
  have h5 := congrArg (Units.val (α := R)) h4
  push_cast at h5
  refine h1.trans ?_
  rw [unnormalizedJonesAt, ← h5, qBracketAt]
  ring

/-- **The coloured Jones polynomial of colour two.**  It is the unnormalized Jones polynomial with
`-A⁻²` substituted for its variable `q`, up to the sign of the number of components. -/
theorem coloredJones_two_eq (D : PD) (o : D.Orientation) (u : ℤ[T;T⁻¹]ˣ)
    (hu : (u : ℤ[T;T⁻¹]) = -T (-2)) : coloredJones D o 2 =
      (-1) ^ Fintype.card D.Component * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u
        (unnormalizedJones D o) := by
  have h1 (φ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) (q : ℤ[T;T⁻¹]ˣ) : φ (unnormalizedJonesAt q D o) =
      unnormalizedJonesAt (Units.map (φ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q) D o := by
    simp [unnormalizedJonesAt, qBracketAt]
  have h2 : u = -(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 := by
    ext1
    rw [hu, unit_T_inv, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
    rfl
  rw [unnormalizedJones, h1, map_eval₂_unit_T, coloredJones, coloredJonesAt_two_eq _ u h2]

/-- **The Jones polynomial and the bracket polynomial.**  On an oriented diagram with a crossing or
a loop, the Jones polynomial with `A⁻²` substituted for `t ^ (1 / 2)`, times the value of a circle,
is the bracket polynomial times `(-A ^ 3) ^ (-w)`, where `w` is the writhe. -/
theorem mul_jones_eq_bracketPolynomial (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * bracketPolynomial D :=
  delta_mul_eval₂_jonesSum_eq_bracketSum D o h

end SharedLemmasB.JonesNormalisations
