import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateLinkDegrees
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QuasiPolynomial

/-!
# The extreme degrees of an adequate diagram as quadratic polynomials

For a `B`-adequate knot diagram twice the highest degree of the coloured Jones polynomial is
`c₊ n² + (s_B - c) n + c₋ - s_B`, and for an `A`-adequate one twice the lowest degree is
`-c₋ n² + (c - s_A) n + s_A - c₊`.
-/

namespace Canon

open Filter Topology LaurentPolynomial Finset

/-- A function on the naturals that is a constant is periodic of period one. -/
theorem periodic_const_one (q : ℚ) : Function.Periodic (fun _ : ℕ ↦ q) 1 := fun _ ↦ rfl

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The highest degree of a `B`-adequate knot diagram is a quadratic polynomial in the colour. -/
theorem isEventuallyQuadraticQuasiPolynomial_maxQDegree (_hD : D.IsKnotDiagram)
    (hB : D.IsBAdequate) :
    IsEventuallyQuadraticQuasiPolynomial (fun n ↦ maxQDegree (D.coloredJones n))
      (fun _ ↦ (D.numPositive : ℚ) / 2)
      (fun _ ↦ ((D.stateCircles univ : ℚ) - D.numCrossings) / 2)
      (fun _ ↦ ((D.numNegative : ℚ) - D.stateCircles univ) / 2) :=
  ⟨⟨1, one_pos, periodic_const_one _, periodic_const_one _, periodic_const_one _⟩,
    (eventually_ge_atTop 1).mono fun _ hn ↦ maxQDegree_coloredJones_of_isBAdequate hB hn⟩

/-- The lowest degree of an `A`-adequate knot diagram is a quadratic polynomial in the colour. -/
theorem isEventuallyQuadraticQuasiPolynomial_minQDegree (_hD : D.IsKnotDiagram)
    (hA : D.IsAAdequate) :
    IsEventuallyQuadraticQuasiPolynomial (fun n ↦ minQDegree (D.coloredJones n))
      (fun _ ↦ -(D.numNegative : ℚ) / 2)
      (fun _ ↦ ((D.numCrossings : ℚ) - D.stateCircles ∅) / 2)
      (fun _ ↦ ((D.stateCircles ∅ : ℚ) - D.numPositive) / 2) :=
  ⟨⟨1, one_pos, periodic_const_one _, periodic_const_one _, periodic_const_one _⟩,
    (eventually_ge_atTop 1).mono fun _ hn ↦ minQDegree_coloredJones_of_isAAdequate hA hn⟩

/-- The reduced highest degree differs from the unreduced one by a linear function. -/
theorem reducedColoredJonesMaxDegree_eq (D : LinkDiagram) {n : ℕ} (hn : 1 ≤ n) :
    D.reducedColoredJonesMaxDegree n = maxQDegree (D.coloredJones n) - ((n : ℚ) - 1) / 2 := by
  rw [reducedColoredJonesMaxDegree]
  congr 1
  rw [maxQDegree, invert_bracketQInt, (hasTopTerm_bracketQInt hn).degree_eq one_ne_zero,
    WithBot.unbotD_coe]
  push_cast [Nat.cast_sub hn]
  ring

/-- The reduced lowest degree differs from the unreduced one by a linear function. -/
theorem reducedColoredJonesMinDegree_eq (D : LinkDiagram) {n : ℕ} (hn : 1 ≤ n) :
    D.reducedColoredJonesMinDegree n = minQDegree (D.coloredJones n) + ((n : ℚ) - 1) / 2 := by
  rw [reducedColoredJonesMinDegree, sub_eq_add_neg]
  congr 1
  rw [minQDegree, (hasTopTerm_bracketQInt hn).degree_eq one_ne_zero, WithBot.unbotD_coe]
  push_cast [Nat.cast_sub hn]
  ring

/-- Reduced and unreduced highest degrees have the same slopes. -/
theorem degreeSlopes_reducedMax (D : LinkDiagram) :
    degreeSlopes D.reducedColoredJonesMaxDegree =
      degreeSlopes fun n ↦ maxQDegree (D.coloredJones n) := by
  refine degreeSlopes_congr (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rw [D.reducedColoredJonesMaxDegree_eq hn, abs_le]
  constructor <;> linarith

/-- Reduced and unreduced lowest degrees have the same slopes. -/
theorem degreeSlopes_reducedMin (D : LinkDiagram) :
    degreeSlopes D.reducedColoredJonesMinDegree =
      degreeSlopes fun n ↦ minQDegree (D.coloredJones n) := by
  refine degreeSlopes_congr (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rw [D.reducedColoredJonesMinDegree_eq hn, abs_le]
  constructor <;> linarith

end LinkDiagram

end Canon
