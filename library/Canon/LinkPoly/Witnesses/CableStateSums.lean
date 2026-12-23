/-
Kauffman state sums of cables of standard diagrams.
-/
import Canon.Lemmas.Diagram.StateTable
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Cable
import Canon.Braid.ClosureDiagram

/-!
# Kauffman state sums of cables of standard diagrams

The exact values of the Kauffman state sum `∑ A ^ (a - b) * (-A ^ 2 - A ^ (-2)) ^ c`, in the
Laurent polynomials in `A = T 1` with integer coefficients, for cables of standard diagrams: two
and three copies of the two trefoils, one, two and three copies of the figure-eight knot, three
copies of the two diagrams of the unknot with one curl, two copies of both components of the
Hopf link, and two copies of a closed braid diagram of the right-handed trefoil.  The largest of
these diagrams has `36` crossings.  These are the Kauffman brackets from which the coloured Jones
polynomials of these knots and links are built, for the colours `3` and `4`.

The values are computed by the kernel from `Diagram.PD.bracketCoeffs`
(`Canon.Lemmas.Diagram.StateTable`).  The state sums are written out, so that the tests
of the bracket and of the notions built on it can quote them.
-/

namespace LinkPoly

open Diagram LaurentPolynomial Diagram.StateTable

set_option maxRecDepth 100000

/-- The Kauffman state sum of the 2-cable of the right-handed trefoil, a diagram with 12
crossings. -/
theorem bracketSum_trefoilRight_cable_two :
    ∑ s : (Example.trefoilRight.cable fun _ => 2).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.trefoilRight.cable fun _ => 2).numCircles s =
      T (-24) - T (-16) - T (-12) - T (-8) + 1 + T 4 + T 8 + T 12 + T 16 + T 20 := by
  have hl : (Example.trefoilRight.cable fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0,
        0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -60) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 3-cable of the right-handed trefoil, a diagram with 27
crossings. -/
theorem bracketSum_trefoilRight_cable_three :
    ∑ s : (Example.trefoilRight.cable fun _ => 3).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.trefoilRight.cable fun _ => 3).numCircles s =
      -T (-45) + T (-37) + T (-33) + T (-29) - T (-17) - T (-13) - 3 * T (-9) - T (-5) + T (-1) +
        2 * T 3 + 2 * T 7 + T 15 + T 19 + T 23 + T 27 + T 31 + T 35 + T 39 := by
  have hl : (Example.trefoilRight.cable fun _ => 3).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0,
        0, 0, -1, 0, -1, 0, -3, 0, -1, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
        0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -135) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 2-cable of the left-handed trefoil, a diagram with 12
crossings. -/
theorem bracketSum_trefoilLeft_cable_two :
    ∑ s : (Example.trefoilLeft.cable fun _ => 2).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.trefoilLeft.cable fun _ => 2).numCircles s =
      T (-20) + T (-16) + T (-12) + T (-8) + T (-4) + 1 - T 8 - T 12 - T 16 + T 24 := by
  have hl : (Example.trefoilLeft.cable fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
        0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -60) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 3-cable of the left-handed trefoil, a diagram with 27
crossings. -/
theorem bracketSum_trefoilLeft_cable_three :
    ∑ s : (Example.trefoilLeft.cable fun _ => 3).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.trefoilLeft.cable fun _ => 3).numCircles s =
      T (-39) + T (-35) + T (-31) + T (-27) + T (-23) + T (-19) + T (-15) + 2 * T (-7) +
        2 * T (-3) + T 1 - T 5 - 3 * T 9 - T 13 - T 17 + T 29 + T 33 + T 37 - T 45 := by
  have hl : (Example.trefoilLeft.cable fun _ => 3).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
        1, 0, 1, 0, 0, 0, 2, 0, 2, 0, 1, 0, -1, 0, -3, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1,
        0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -135) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the figure-eight knot with every strand drawn once. -/
theorem bracketSum_figureEight_cable_one :
    ∑ s : (Example.figureEight.cable fun _ => 1).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.figureEight.cable fun _ => 1).numCircles s =
      -T (-10) - T 10 := by
  have hl : (Example.figureEight.cable fun _ => 1).bracketCoeffs =
      [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -20) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 2-cable of the figure-eight knot, a diagram with 16 crossings. -/
theorem bracketSum_figureEight_cable_two :
    ∑ s : (Example.figureEight.cable fun _ => 2).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.figureEight.cable fun _ => 2).numCircles s =
      T (-28) - T (-20) + T (-4) + 2 + T 4 - T 20 + T 28 := by
  have hl : (Example.figureEight.cable fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
        0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -80) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 3-cable of the figure-eight knot, a diagram with 36 crossings. -/
theorem bracketSum_figureEight_cable_three :
    ∑ s : (Example.figureEight.cable fun _ => 3).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.figureEight.cable fun _ => 3).numCircles s =
      -T (-54) + T (-46) + T (-42) - T (-34) - T (-22) - T (-18) - 2 * T (-10) - 2 * T 10 -
        T 18 - T 22 - T 34 + T 42 + T 46 - T 54 := by
  have hl : (Example.figureEight.cable fun _ => 3).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0,
        -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1,
        0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -180) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 3-cable of the unknot diagram with one curl. -/
theorem bracketSum_kink_cable_three :
    ∑ s : (Example.kink.cable fun _ => 3).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.kink.cable fun _ => 3).numCircles s =
      2 * T 1 + 2 * T 5 + T 9 + T 13 + T 17 + T 21 := by
  have hl : (Example.kink.cable fun _ => 3).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0,
        1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -45) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 3-cable of the unknot diagram with one curl of the other sign. -/
theorem bracketSum_kinkNeg_cable_three :
    ∑ s : (Example.kinkNeg.cable fun _ => 3).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.kinkNeg.cable fun _ => 3).numCircles s =
      T (-21) + T (-17) + T (-13) + T (-9) + 2 * T (-5) + 2 * T (-1) := by
  have hl : (Example.kinkNeg.cable fun _ => 3).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -45) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the Hopf link with both components doubled, a diagram with 8
crossings. -/
theorem bracketSum_hopf_cable_two :
    ∑ s : (Example.hopf.cable fun _ => 2).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          (Example.hopf.cable fun _ => 2).numCircles s =
      T (-16) + T (-12) + T (-8) + 3 * T (-4) + 4 + 3 * T 4 + T 8 + T 12 + T 16 := by
  have hl : (Example.hopf.cable fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 0, 4, 0, 3, 0, 1, 0, 1, 0, 1,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -40) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

/-- The Kauffman state sum of the 2-cable of the closure of the cube of the generator of the
braid group on two strands, a diagram of the right-handed trefoil with 12 crossings. -/
theorem bracketSum_closureDiagram_cube_cable_two :
    ∑ s : ((Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]).cable
          fun _ => 2).State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^
          ((Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]).cable
            fun _ => 2).numCircles s =
      T (-24) - T (-16) - T (-12) - T (-8) + 1 + T 4 + T 8 + T 12 + T 16 + T 20 := by
  have hl : ((Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]).cable
      fun _ => 2).bracketCoeffs =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0,
        0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0] := by
    decide +kernel
  rw [PD.sum_bracket_laurent _ (by decide +kernel) (m := -60) (by decide +kernel) hl]
  simp only [laurentOfList]
  norm_num
  try ring

end LinkPoly
