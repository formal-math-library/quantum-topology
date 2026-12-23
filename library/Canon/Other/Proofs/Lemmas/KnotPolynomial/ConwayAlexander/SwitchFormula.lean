import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Normalized
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.SecondCoefficient
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Normalization

/-!
# The second derivative of the Alexander polynomial of a knot under a switch

The normalised Alexander polynomial of a knot is the Conway skein value of any diagram of it at
`t = T²`, so its second derivative at one changes under a switch by the sign of the crossing times
twice the linking number of the two parts of the smoothing.

## Main results

* `Canon.coeff_two_qSubOneExpansion_sqVar`
* `Canon.IsNormalizedAlexanderPolynomial.secondDerivAtOne_sub_switchCrossing`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open PowerSeries (coeff constantCoeff)
open Canon.KnotPolynomial (qSubOneExpansion)

namespace Canon

/-- The second coefficient at one after `t = T²`. -/
theorem coeff_two_qSubOneExpansion_sqVar (p : ℤ[T;T⁻¹]) :
    coeff 2 (qSubOneExpansion (sqVar p)) =
      4 * coeff 2 (qSubOneExpansion p) + coeff 1 (qSubOneExpansion p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | C_mul_T n a =>
    obtain ⟨-, h1, h2⟩ := coeff_qSubOneExpansion_T n
    obtain ⟨-, -, h2'⟩ := coeff_qSubOneExpansion_T (2 * n)
    rw [eq_intCast (LaurentPolynomial.C) a, map_mul, map_intCast, sqVar_T]
    simp only [← zsmul_eq_mul, map_zsmul, smul_eq_mul, h1]
    refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
    linear_combination (a : ℤ) * h2' - 4 * a * h2

variable {D : LinkDiagram} {x : Fin D.numCrossings} {K K' : Knot} {Δ Δ' : ℤ[T;T⁻¹]}
  {ι : Type*} [DecidableEq ι] {cl : Fin D.numCrossings × Bool → ι}

/-- A switch changes the second derivative at one of the normalised Alexander polynomial of a knot
by the sign of the crossing times twice the linking number of the two parts of the smoothing. -/
theorem IsNormalizedAlexanderPolynomial.secondDerivAtOne_sub_switchCrossing
    (hΔ : IsNormalizedAlexanderPolynomial K Δ) (hΔ' : IsNormalizedAlexanderPolynomial K' Δ')
    (hD : D.Represents K.1) (hD' : (D.switchCrossing x).Represents K'.1)
    (hcl : ∀ v w, cl v = cl w ↔ (SkeinState.smoothPerm D.visitPerm x).SameCycle v w) :
    secondDerivAtOne Δ - secondDerivAtOne Δ' =
      D.sign x * SkeinState.pairWrithe cl (Finset.univ.erase x) D.upperVisit (cl (x, false))
        (cl (x, true)) := by
  classical
  obtain ⟨C, hC⟩ := exists_isConwayInvariant
  have hK : ∀ J : Knot, J.1.numComponents ≠ 0 := fun J => by
    rw [show J.1.numComponents = 1 from J.2]; exact one_ne_zero
  obtain ⟨h1, h0⟩ :=
    LinkDiagram.numCycles_visitPerm_eq_one (hD.isKnotDiagram_iff.2 K.2) (x, false)
  have hF := (LinkDiagram.isSkeinFunction_skeinFunction conwayTrivialValue_rule D.numCrossings
    D.numFreeCircles).map qSubOneExpansion
  rw [show Units.map qSubOneExpansion.toMonoidHom (1 : ℤ[T;T⁻¹]ˣ) = 1 from map_one _] at hF
  obtain ⟨a0, a1, -⟩ := coeff_qSubOneExpansion_T 1
  obtain ⟨b0, b1, -⟩ := coeff_qSubOneExpansion_T (-1)
  have h := hF.two_mul_coeff_two_sub_switchAt (S := Finset.univ) (x := x)
    (by rw [conwayToAlexander_X, map_sub, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, a0, b0, sub_self])
    (by simp [conwayTrivialValue, h0]) (fun c hc => by simp [conwayTrivialValue, h0]; omega)
    (D.isFlat_visitPerm hD.isPlanar) (by simp) h1 (Finset.mem_univ x) hcl D.upperVisit
  have hz : coeff 1 (qSubOneExpansion (conwayToAlexander Polynomial.X)) = 2 := by
    rw [conwayToAlexander_X, map_sub, map_sub, a1, b1]
    norm_num
  rw [hz] at h
  change 2 * coeff 2 (qSubOneExpansion (D.skeinValue conwayTrivialValue_rule) -
    qSubOneExpansion _) = _ at h
  rw [← LinkDiagram.skeinValue_switchCrossing conwayTrivialValue_rule D x,
    ← hC.conwayToAlexander_eq_skeinValue (hK K) hD, ← hΔ.sqVar_eq hC (hK K),
    ← hC.conwayToAlexander_eq_skeinValue (hK K') hD', ← hΔ'.sqVar_eq hC (hK K'), map_sub,
    coeff_two_qSubOneExpansion_sqVar, coeff_two_qSubOneExpansion_sqVar,
    coeff_one_of_invert_eq hΔ.2.1, coeff_one_of_invert_eq hΔ'.2.1,
    show SkeinState.crossingSign D.upperVisit x = D.sign x by
      cases hp : D.isPositive x <;>
        simp [SkeinState.crossingSign, LinkDiagram.upperVisit, LinkDiagram.sign, hp],
    Int.cast_id, Int.cast_id] at h
  rw [secondDerivAtOne_eq_two_mul_coeff, secondDerivAtOne_eq_two_mul_coeff]
  linarith

end Canon

end
