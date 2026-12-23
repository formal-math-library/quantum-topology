import Canon.LinkPoly.JonesValues.Statements
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesCubeRoot
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.Complex.CubeRootSquare

/-!
# Special values of the Jones polynomial: proofs
-/

open scoped Manifold

namespace LinkPoly

/-- The value at `t = 1` of the Jones polynomial of a link with `n ≥ 1` components is
`(-2) ^ (n - 1)`, and its value at `t = exp (2 π i / 3)`, with `t ^ (1 / 2) = exp (4 π i / 3)`,
is `1`.

Route: Ohtsuki's list derives both values from the skein relation of the Jones polynomial.
Departure: the Jones polynomial of a diagram is here the Kauffman state sum, and both values are
read off that sum. A diagram of a link with `n` components has `n` components
(`Diagram.PD.IsDiagramOf.numComponents_eq`), and the value of the polynomial at a unit is the
state sum at that unit (`LinkPoly.eval₂_jones`). At `t ^ (1 / 2) = 1` every circle of a state
counts `-2`, and the sum of `(-2) ^ (circles)` over all states collapses to
`(-1) ^ (crossings) * (-2) ^ n` by the three-term relation between the two smoothings of a
crossing and the crossing itself (`LinkPoly.jonesAt_one`, on
`StateCircles.sum_states_neg_two_pow` and `StateCircles.three_transitions`). At
`t ^ (1 / 2) = exp (4 π i / 3)` every circle counts `1`, so the sum over the states is a binomial
sum, and the writhe factor cancels it (`LinkPoly.jonesAt_eq_one_of_cube_root`). -/
theorem eval_jones_one_and_cubeRoot_proved {n : ℕ} (hn : 1 ≤ n)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOf o L) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 (jones P o) = (-2) ^ (n - 1) ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (4 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _))
        (jones P o) = 1 := by
  have hN : P.numComponentsB = n := hP.numComponents_eq
  constructor
  · rw [eval₂_jones, jonesAt_one P o (by omega), hN]
  · rw [eval₂_jones]
    refine jonesAt_eq_one_of_cube_root _ ?_ P o
    rw [Units.val_mk0]
    exact Complex.exp_four_pi_I_div_three_sq_add

/-- The derivative at `t = 1` of the Jones polynomial of a link with `n ≥ 1` components is
`-3 * (-2) ^ (n - 2)` times its total linking number; in particular it vanishes for a knot.

Route: Murakami differentiates the skein relation of the Jones polynomial at `t = 1`, uses Jones'
value `(-2) ^ (n - 1)` at `1`, and argues by induction along crossing changes, each of which
changes one linking number by one or none.
Departure: neither the skein relation nor an induction along crossing changes is used. The Jones
polynomial of a diagram is here the Kauffman state sum (`LinkPoly.eval₂_jones`), and its value
and its derivative at `1` are read off together by evaluating the state sum at the dual number
`1 + ε` (`LinkPoly.jonesAt_dualUnit`, `LinkPoly.snd_eval₂_dualUnit`,
`LinkPoly.deriv_sum_rpow_half`). The value is Jones' value, the sum of `(-2) ^ (circles - 1)`
over the states (`Diagram.PD.sum_neg_two_pow_numCircles_sub_one`). The derivative needs the same
sum weighted by the number of `B`-smoothings of the state; the three-term relation between the
two smoothings of a crossing and the crossing itself reduces it to the diagrams with one
smoothed crossing (`StateCircles.sum_states_card_mul_neg_two_pow`), and smoothing one crossing
merges two components if its strands lie on different components, and otherwise splits one
component or keeps the number, according to the sign of the crossing
(`StateCircles.numCircles_smoothOne_mixed`, `StateCircles.numCircles_smoothOne_self`,
`Diagram.PD.two_mul_sum_card_mul_neg_two_pow`). With the writhe factor the contributions of the
crossings of a component with itself cancel, and twice the derivative is `-3 * (-2) ^ (n - 1)`
times the sum of the signs of the crossings between different components
(`LinkPoly.two_mul_sum_coeff_jones`). A diagram of a link with `n` components has `n` components
(`Diagram.PD.IsDiagramOf.numComponents_eq`), and that sum of signs is twice the total linking
number (`Diagram.PD.IsDiagramOf.sum_sign_mixed_eq`): the linking number is defined by the Gauss
integral, which is an integer multiple of `4π` (`GaussLinking.exists_int_gaussLinking`), does not
change under isotopy (`Knot.Link.IsotopicB.totalLinkingNumber_eq`), and for the projection of a
link is `2π` times the signed number of crossings of the two components
(`GaussLinking.gaussLinking_eq_sum_crossings`,
`Diagram.PlaneDiagram.IsProjectionOf.two_mul_linkingNumber_eq`). -/
theorem deriv_jones_one_proved {n : ℕ} (hn : 1 ≤ n)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOf o L) :
    deriv (fun t : ℝ => ∑ k ∈ (jones P o).coeff.support,
        ((jones P o).coeff k : ℝ) * t ^ ((k : ℝ) / 2)) 1 =
        -3 * (-2 : ℝ) ^ ((n : ℤ) - 2) * L.totalLinkingNumber ∧
      (n = 1 → deriv (fun t : ℝ => ∑ k ∈ (jones P o).coeff.support,
        ((jones P o).coeff k : ℝ) * t ^ ((k : ℝ) / 2)) 1 = 0) := by
  classical
  have hN : P.numComponentsB = n := hP.numComponents_eq
  have h2 := two_mul_sum_coeff_jones P o (by omega)
  rw [hP.sum_sign_mixed_eq, hN] at h2
  have h3 : ∑ k ∈ (jones P o).coeff.support, k * (jones P o).coeff k =
      3 * (-2) ^ (n - 1) * L.totalLinkingNumber := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    rw [h2]; ring
  have hpow : (-2 : ℝ) ^ ((n : ℤ) - 2) = (-2 : ℝ) ^ (n - 1) / (-2) := by
    have hn' : ((n : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) - 1 := by omega
    rw [hn', zpow_sub₀ (by norm_num : (-2 : ℝ) ≠ 0), zpow_natCast, zpow_one]
  have key : deriv (fun t : ℝ => ∑ k ∈ (jones P o).coeff.support,
        ((jones P o).coeff k : ℝ) * t ^ ((k : ℝ) / 2)) 1 =
        -3 * (-2 : ℝ) ^ ((n : ℤ) - 2) * L.totalLinkingNumber := by
    rw [deriv_sum_rpow_half, h3, hpow]
    push_cast
    ring
  refine ⟨key, ?_⟩
  rintro rfl
  rw [key]
  have : L.totalLinkingNumber = 0 := by
    unfold Knot.Link.totalLinkingNumber
    simp
  rw [this]
  simp

end LinkPoly
