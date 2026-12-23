/-
The winding characters and the linking functional on the loops of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.TwicePuncturedDisc.WindingSign
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace

/-!
# Invariants of the loops of the twice-punctured disc

The classes in the skein algebra of the loops `x₁`, `x₂`, `y` and of the figure-eight knot `γ`
of the thickened twice-punctured disc are told apart by two kinds of linear forms.  For
`A + A⁻¹ = 1` the winding characters of the two holes take the values `(-1, 1)` on `x₁`,
`(1, -1)` on `x₂` and `(-1, -1)` on `y`.  For `A ^ 12 = 1` the linking functional of `ℝ³` takes
the value `(-A² - A⁻²) (-A³)` on `γ`, an unknot with framing `1`.  The classes are those of the
framed knots swept out by the bands.

## Main results

* `Skein.TwicePuncturedDisc.coe_firstLoop`, `coe_secondLoop`, `coe_outerLoop`: the circles under
  the three round loops.
* `Skein.TwicePuncturedDisc.windingChar_firstLoop`, `windingChar_secondLoop`,
  `windingChar_outerLoop`: the winding characters of the two holes on the three round loops.
* `Skein.TwicePuncturedDisc.mk_firstLoop_ne_mk_secondLoop`: the loops around the two holes have
  different classes when `A + A⁻¹ = 1` and `2 ≠ 0`.
* `Skein.TwicePuncturedDisc.linkingFunctional_eightLoop`: the linking functional on `γ`.
-/

open Set Real TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The band `firstLoop` lies over the circle of radius `5 / 4` about `(-2, 0)`. -/
theorem coe_firstLoop (t s : ℝ) :
    ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
  coe_toDisc (circle_neg_two_mem_interior_twicePuncturedDisc _)

/-- The band `secondLoop` lies over the circle of radius `5 / 4` about `(2, 0)`. -/
theorem coe_secondLoop (t s : ℝ) :
    ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
  coe_toDisc (circle_two_mem_interior_twicePuncturedDisc _)

/-- The band `outerLoop` lies over the circle of radius `15 / 4` about the centre of the disc. -/
theorem coe_outerLoop (t s : ℝ) :
    ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[0 + 15 / 4 * cos (2 * π * t), 15 / 4 * sin (2 * π * t)] := by
  rw [zero_add]
  exact coe_toDisc (circle_zero_mem_interior_twicePuncturedDisc _)

section Winding

variable (R : Type*) [CommRing R] (A : Rˣ) (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
  {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}

/-- The winding characters on the class of the loop around the first hole: `-1` for the first
hole and `1` for the second. -/
theorem windingChar_firstLoop
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet fun _ : Fin 1 => firstLoop) :
    windingChar R A (a := -2) (Or.inr rfl) hA
        (SkeinModule.mk (thickenedOrientation orientation) R A L) = -1 ∧
      windingChar R A (a := 2) (Or.inl rfl) hA
        (SkeinModule.mk (thickenedOrientation orientation) R A L) = 1 :=
  ⟨(windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_firstLoop coe_firstLoop L
      hL).1 (by norm_num),
    (windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_firstLoop coe_firstLoop L
      hL).2 (by norm_num)⟩

/-- The winding characters on the class of the loop around the second hole: `1` for the first
hole and `-1` for the second. -/
theorem windingChar_secondLoop
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => secondLoop) :
    windingChar R A (a := -2) (Or.inr rfl) hA
        (SkeinModule.mk (thickenedOrientation orientation) R A L) = 1 ∧
      windingChar R A (a := 2) (Or.inl rfl) hA
        (SkeinModule.mk (thickenedOrientation orientation) R A L) = -1 :=
  ⟨(windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_secondLoop coe_secondLoop L
      hL).2 (by norm_num),
    (windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_secondLoop coe_secondLoop L
      hL).1 (by norm_num)⟩

/-- The winding characters on the class of the loop around both holes: `-1` for each hole. -/
theorem windingChar_outerLoop
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet fun _ : Fin 1 => outerLoop) :
    windingChar R A (a := -2) (Or.inr rfl) hA
        (SkeinModule.mk (thickenedOrientation orientation) R A L) = -1 ∧
      windingChar R A (a := 2) (Or.inl rfl) hA
        (SkeinModule.mk (thickenedOrientation orientation) R A L) = -1 :=
  ⟨(windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_outerLoop coe_outerLoop L
      hL).1 (by norm_num),
    (windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_outerLoop coe_outerLoop L
      hL).1 (by norm_num)⟩

include hA in
/-- When `A + A⁻¹ = 1` and `2 ≠ 0`, the loops around the two holes have different classes in the
skein algebra. -/
theorem mk_firstLoop_ne_mk_secondLoop (h2 : (2 : R) ≠ 0)
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet fun _ : Fin 1 => firstLoop)
    (hL' : (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => secondLoop) :
    SkeinModule.mk (thickenedOrientation orientation) R A L ≠
      SkeinModule.mk (thickenedOrientation orientation) R A L' := by
  intro h
  have h1 := (windingChar_firstLoop R A hA hL).1
  rw [h, (windingChar_secondLoop R A hA hL').1] at h1
  exact h2 (by linear_combination h1)

end Winding

section Linking

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) (-A³)` of an
unknot with framing `1` on the class of the figure-eight knot `γ`. -/
theorem linkingFunctional_eightLoop (hA : A ^ 12 = 1)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet fun _ : Fin 1 => eightLoop) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (SkeinModule.mk (thickenedOrientation orientation) R A L)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * -(A : R) ^ 3 := by
  have hz : totalLinkingIntegral (fun _ : Fin 1 => fun p => toSpace (eightLoop p)) =
      4 * π * ((1 : ℤ) : ℝ) := by
    have h := framingIntegral_eight (ε := 1) (Or.inl rfl) (b := fun p => toSpace (eightLoop p))
      fun t s => by
        rw [coords3_toSpace]
        simp only [eightLoop, verticalBand, eightCurve, angle,
          coe_toDisc (eight_mem_interior_twicePuncturedDisc _)]
        simp
        ring
    rw [totalLinkingIntegral_fin_one, h, Int.cast_one]
  have hv : ((1 : ℤ) : ZMod 4).val = 1 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [linkingFunctional_map_toSpace_mk R A hA isBandFamily_eightLoop hL hz, hv, hκ, pow_one,
    pow_one]

end Linking

end Skein.TwicePuncturedDisc
