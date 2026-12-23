import Canon.Other.Proofs.KnotPolynomial.ColoredJonesExpansion
import Canon.Other.Proofs.KnotPolynomial.MelvinMorton
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesDerivative
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.DoubleSeries
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge

/-!
# The linear term of the coloured Jones series of a knot

In colour two the linear term is the derivative of the Jones polynomial at `1`, which vanishes for
a knot. So the diagonal of a Melvin–Morton expansion of the reduced series has no linear term.
-/

noncomputable section

open scoped PowerSeries

namespace Canon.MelvinMorton

open LaurentPolynomial KnotPolynomial

variable {D : LinkDiagram}

/-- In colour one the reduced series is one. -/
theorem reducedColoredJonesSeries_one : D.reducedColoredJonesSeries 1 = 1 := by
  have hq : bracketQInt 1 = 1 := by
    show qInt _ ((1 : ℕ) : ℤ) = 1
    rw [qInt_natCast, qNat_one]
  have h : D.coloredJones 1 = 1 := QHolonomicity.intLaurentToRatFunc_injective <| by
    simpa [LinkDiagram.reducedColoredJones, hq] using LinkDiagram.reducedColoredJones_one D
  simp [LinkDiagram.reducedColoredJonesSeries, LinkDiagram.coloredJonesSeries, hq, h]

/-- At the crossings of a knot both strands are on one component. -/
theorem sum_mixedSign_eq_zero {K : Knot} (hD : D.Represents K.1) : ∑ c, D.mixedSign c = 0 := by
  obtain ⟨L, hiso, hL⟩ := hD
  obtain ⟨comp, hcomp, -⟩ := hL.exists_framingNumber_blackboard
  have h1 : L.numComponents = 1 := (Link.IsIsotopic.numComponents_eq hiso).symm.trans K.2
  refine Finset.sum_eq_zero fun c _ => if_pos ((hcomp c).2 (Fin.ext ?_))
  omega

/-- The linear coefficient of `exp (c * h)` to a power. -/
theorem coeff_one_expSubst_T (c : ℚ) (n : ℤ) :
    PowerSeries.coeff 1 (expSubst c (T n)) = c * n := by
  simp [expSubst_T, coeff_expUnit]

/-- In colour two the reduced series of a knot has no linear term. -/
theorem coeff_one_reducedColoredJonesSeries_two {K : Knot} (hD : D.Represents K.1) :
    PowerSeries.coeff 1 (D.reducedColoredJonesSeries 2) = 0 := by
  have hT0 : ∀ n : ℤ, PowerSeries.coeff 0 (expSubst (1 / 4) (T n)) = 1 := fun n => by
    simp [expSubst_T, coeff_expUnit, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hc0 : PowerSeries.coeff 0 (expSubst (1 / 4) circleValue) = -2 := by
    rw [circleValue, map_sub, map_neg, map_sub, map_neg, hT0, hT0]
    norm_num
  have hc1 : PowerSeries.coeff 1 (expSubst (1 / 4) circleValue) = 0 := by
    rw [circleValue, map_sub, map_neg, map_sub, map_neg, coeff_one_expSubst_T,
      coeff_one_expSubst_T]
    push_cast
    ring
  have hmul : ∀ f g : ℚ⟦X⟧, PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := fun f g => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hpow : ∀ m : ℕ, PowerSeries.coeff 0 (expSubst (1 / 4) (circleValue ^ m)) = (-2) ^ m ∧
      PowerSeries.coeff 1 (expSubst (1 / 4) (circleValue ^ m)) = 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, map_mul, hmul, ih.1, ih.2, hc1, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih.1, hc0, pow_succ]
      simp
  -- the numerator
  have hJ : PowerSeries.coeff 1 (D.coloredJonesSeries 2) = 0 := by
    have hsum := D.two_mul_sum_exponent_mul_neg_two_pow
    rw [sum_mixedSign_eq_zero hD, mul_zero, mul_zero, mul_eq_zero] at hsum
    replace hsum := hsum.resolve_left two_ne_zero
    rw [LinkDiagram.coloredJonesSeries, LinkDiagram.coloredJones,
      show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, D.coloredBracket_one_eq_kauffmanBracket,
      UnorientedDiagram.kauffmanBracket, mul_assoc, Finset.mul_sum, map_mul, map_sum, hmul,
      map_sum]
    simp only [← mul_assoc, ← T_add, map_mul, hmul, hpow, mul_zero, zero_add,
      coeff_one_expSubst_T]
    have hC : ∀ a : ℤ, PowerSeries.coeff 1 (expSubst (1 / 4) (C a)) = 0 := fun a => by
      rw [show (C a : ℤ[T;T⁻¹]) = (a : ℤ[T;T⁻¹]) by simp, map_intCast,
        ← map_intCast (PowerSeries.C : ℚ →+* ℚ⟦X⟧), PowerSeries.coeff_C, if_neg one_ne_zero]
    rw [hC, zero_mul, add_zero]
    refine mul_eq_zero_of_right _ ?_
    have hs : ∀ B : Finset (Fin D.numCrossings),
        (1 / 4 : ℚ) * ((-(((2 : ℕ) : ℤ) ^ 2 - 1) * D.writhe +
          ((D.numCrossings : ℤ) - 2 * B.card) : ℤ) : ℚ) * (-2) ^ D.stateCircles B =
        ((((D.numPositive : ℤ) - 2 * D.numNegative + B.card) * (-2) ^ D.stateCircles B : ℤ) : ℚ) *
          (-1 / 2) := fun B => by
      have hn : (D.numPositive : ℚ) + D.numNegative = D.numCrossings := by
        exact_mod_cast D.numPositive_add_numNegative
      push_cast [D.writhe_eq_sub]
      linear_combination (-(1 / 4 : ℚ) * (-2) ^ D.stateCircles B) * hn
    simp only [neg_mul] at hs
    rw [Finset.sum_congr rfl fun B _ => hs B, ← Finset.sum_mul, ← Int.cast_sum, hsum]
    simp
  -- the denominator
  have hq : bracketQInt (2 : ℕ) = -circleValue := by
    rw [bracketQInt, qInt_natCast, qNat_two, IsUnit.unit_spec, circleValue]
    rw [show (((isUnit_T (R := ℤ) 2).unit)⁻¹ : ℤ[T;T⁻¹]ˣ).val = T (-2) by
      rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, ← T_add]; simp]
    ring
  set q := expSubst (1 / 4) (bracketQInt (2 : ℕ)) with hqdef
  have hq0 : PowerSeries.coeff 0 q = 2 := by rw [hqdef, hq, map_neg, map_neg, hc0, neg_neg]
  have hq1 : PowerSeries.coeff 1 q = 0 := by rw [hqdef, hq, map_neg, map_neg, hc1, neg_zero]
  have h := hmul (D.reducedColoredJonesSeries 2) q
  rw [LinkDiagram.reducedColoredJonesSeries, mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0]
                                     norm_num),
    mul_one, hJ, hq0, hq1, mul_zero, zero_add] at h
  simpa [LinkDiagram.reducedColoredJonesSeries] using h.symm

/-- The diagonal of a Melvin–Morton expansion of the reduced series of a knot has no linear
term. -/
theorem coeff_one_highestOrderPart {K : Knot} (hD : D.Represents K.1) {b : ℕ → ℕ → ℚ}
    (hb : IsMelvinMortonExpansion D.reducedColoredJonesSeries b) :
    PowerSeries.coeff 1 (highestOrderPart b) = 0 := by
  have h1 := hb.2 1 le_rfl 1
  have h2 := hb.2 2 one_le_two 1
  rw [reducedColoredJonesSeries_one, PowerSeries.coeff_one, if_neg one_ne_zero] at h1
  rw [coeff_one_reducedColoredJonesSeries_two hD] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  simp [highestOrderPart]
  linarith

end Canon.MelvinMorton
