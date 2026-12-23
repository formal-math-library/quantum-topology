import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FigureEight.ColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Limit

/-!
# Values of the coloured Jones polynomials of the figure eight

At `q = exp (2πi a / N)` Habiro's sum becomes a real one: the reduced value in colour `N` is the
sum over `k < N` of the products over `1 ≤ j ≤ k` of `2 cos (2πa) - 2 cos (2πa j / N)`. This holds
for every diagram of a figure eight knot.
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.FigureEight

open Trefoil (qSub)

/-- Every diagram of a figure eight knot has the coloured Jones polynomials of the standard one. -/
theorem coloredJones_eq_of_represents {K : Knot} (hK : K.1.IsFigureEight) {D : LinkDiagram}
    (hD : D.Represents K.1) (n : ℤ) :
    D.coloredJones n = LinkDiagram.figureEight.coloredJones n := by
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  have h : LinkDiagram.figureEight.Represents K.1 ∨
      LinkDiagram.figureEight.Represents K.1.reverse :=
    hK.represents_or_represents_reverse K.2 (UnorientedDiagram.isIso_refl _)
  rcases h with h | h
  · exact LinkDiagram.coloredJones_eq_of_isIsotopic hD h (Link.isIsotopic_refl _) hk n
  · rw [← LinkDiagram.coloredJones_reverse D]
    exact LinkDiagram.coloredJones_eq_of_isIsotopic hD.reverse h (Link.isIsotopic_refl _)
      (hD.reverse.isKnotDiagram_iff.2 K.2) n

/-- Habiro's sum without the overall quantum integer. -/
def reducedSum (n : ℕ) : ℤ[T;T⁻¹] :=
  ∑ k ∈ range n, ∏ j ∈ range k, qSub ((n : ℤ) - (j + 1)) * qSub ((n : ℤ) + (j + 1))

theorem qSub_mul_prod (n : ℤ) (k : ℕ) :
    qSub n * ∏ j ∈ range k, qSub (n - (j + 1)) * qSub (n + (j + 1)) =
      qProd (n - k) (2 * k + 1) := by
  induction k with
  | zero => simp [qProd]
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
      qProd_succ (n - (k + 1 : ℕ)), qProd_succ' (n - (k + 1 : ℕ))]
    push_cast
    rw [show n - (k + 1) + 1 = n - k by ring, show n - (k + 1) + (2 * k + 2) = n + (k + 1) by ring]
    ring

theorem qSub_mul_reducedSum (n : ℕ) : qSub n * reducedSum n = figureEightSum n := by
  rw [reducedSum, mul_sum, figureEightSum]
  exact sum_congr rfl fun k _ => qSub_mul_prod _ k

theorem coloredJones_eq (n : ℕ) :
    LinkDiagram.figureEight.coloredJones n = bracketQInt n * reducedSum n := by
  refine mul_left_cancel₀ ?_ ((qSub_one_mul_coloredJones n).trans
    ((qSub_mul_reducedSum n).symm.trans (by rw [← bracketQInt_mul, mul_assoc])))
  intro h
  have h' := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T, WithBot.coe_inj] at h'
  omega

/-- The real form of Habiro's sum at `q = exp (2πi a / N)`. -/
def cosineSum (a : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, ∏ j ∈ range k,
    (2 * Real.cos (2 * Real.pi * a) - 2 * Real.cos (2 * Real.pi * (a / N * (j + 1))))

/-- The reduced coloured Jones value of every diagram of a figure eight knot at
`q = exp (2πi a / N)`. -/
theorem reducedColoredJonesValue_eq {K : Knot} (hK : K.1.IsFigureEight) {D : LinkDiagram}
    (hD : D.Represents K.1) (a : ℝ) {N : ℕ} (hN : 0 < N) :
    D.reducedColoredJonesValue N (2 * Real.pi * Complex.I * a / N) = (cosineSum a N : ℂ) := by
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  have hB : intLaurentToRatFunc (bracketQInt (N : ℤ)) ≠ 0 := by
    refine (map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2 fun h => ?_
    have h' := bracketQInt_mul N
    rw [h, mul_zero, eq_comm, qSub, sub_eq_zero] at h'
    have := congrArg LaurentPolynomial.degree h'
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T, WithBot.coe_inj] at this
    omega
  set θ : ℂ := 2 * Real.pi * Complex.I * a / N / 4 with hθ
  set A : ℂˣ := Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero _)
  have hz : ∀ z : ℤ, eval₂ (Int.castRingHom ℂ) A (T z) = Complex.exp (z * θ) := fun z => by
    rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Complex.exp_int_mul]
  rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones,
    coloredJones_eq_of_represents hK hD, coloredJones_eq, map_mul, mul_div_cancel_left₀ _ hB,
    show D.numComponents = 1 from hk, show Complex.exp θ = (A : ℂ) from rfl,
    MelvinMorton.eval_intLaurentToRatFunc]
  simp only [Nat.cast_one, sub_self, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_mul, reducedSum, cosineSum, map_sum, map_prod, Complex.ofReal_sum, Complex.ofReal_prod]
  refine sum_congr rfl fun k _ => prod_congr rfl fun j _ => ?_
  simp only [qSub, map_mul, map_sub, hz, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [mul_sub, sub_mul, sub_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero, hθ]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (a : ℂ) = c * N := ⟨a / N, by field_simp⟩
  push_cast
  rw [hc, ← mul_assoc (2 * (Real.pi : ℂ) * Complex.I), mul_div_cancel_right₀ _ hN',
    mul_div_cancel_right₀ c hN']
  ring_nf

end Canon.FigureEight

end
