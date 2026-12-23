import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.DegreeTwo
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwistedInterpolation

/-!
# Recurrence polynomials of knots with a semi-adequate diagram

A recurrence of first order makes the breadth of the coloured Jones function eventually affine in
the colour. The reduced function, squared, then has quadratic extreme exponents with a common
leading coefficient, so its congruences bound the linear coefficient below. An adequate side of a
diagram with no more state circles than crossings violates that bound.

## Main results

* `Canon.two_le_of_exponentBreadth_add_eq`
* `Canon.two_le_natDegree_of_semiAdequate`
-/

noncomputable section

open Polynomial LaurentPolynomial

namespace Canon

/-- If the colours of `J n = [n] g n` are congruent, the breadth of `J` grows by a constant and its
highest exponent is `2Qn² + un + w`, then `2 ≤ u`. -/
theorem two_le_of_exponentBreadth_add_eq {J g : ℕ → ℤ[T;T⁻¹]}
    (hJ : ∀ n : ℕ, 1 ≤ n → J n = bracketQInt n * g n) (hne : ∀ n : ℕ, 1 ≤ n → J n ≠ 0)
    (hcongr : ∀ i n : ℕ, 1 ≤ i → 1 ≤ n → colourVariable n - colourVariable i ∣ g n - g i)
    {Q u w : ℤ}
    (htop : ∀ n : ℕ, 1 ≤ n → (J n).degree.unbotD 0 = 2 * Q * (n : ℤ) ^ 2 + u * n + w)
    {N : ℕ} {c : ℤ}
    (hbr : ∀ n : ℕ, N ≤ n → exponentBreadth (J (n + 1)) = exponentBreadth (J n) + c) :
    2 ≤ u := by
  have hlin : ∀ n : ℕ, N ≤ n →
      exponentBreadth (J n) = exponentBreadth (J N) + c * ((n : ℤ) - N) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [hbr n hn, ih]; push_cast; ring
  have hg : ∀ n : ℕ, 1 ≤ n → g n ≠ 0 := fun n hn h => hne n hn (by rw [hJ n hn, h, mul_zero])
  have hI : ∀ n : ℕ, 1 ≤ n → (bracketQInt (n : ℤ)).degree.unbotD 0 = 2 * (n : ℤ) - 2 :=
    fun n hn => by
      rw [(hasTopTerm_bracketQInt hn).degree_eq one_ne_zero, WithBot.unbotD_coe]
      omega
  have hd : ∀ n : ℕ, 1 ≤ n → (J n).degree.unbotD 0 = 2 * (n : ℤ) - 2 + (g n).degree.unbotD 0 ∧
      (invert (J n)).degree.unbotD 0 = 2 * (n : ℤ) - 2 + (invert (g n)).degree.unbotD 0 :=
    fun n hn => by
      rw [hJ n hn, map_mul, invert_bracketQInt,
        unbotD_degree_mul (bracketQInt_ne_zero hn) (hg n hn),
        unbotD_degree_mul (bracketQInt_ne_zero hn) (by simpa using hg n hn), hI n hn]
      exact ⟨rfl, rfl⟩
  have h := slope_nonneg_of_congr (f := fun n => g n * g n)
    (fun i n hi hn => by
      rw [show g n * g n - g i * g i = (g n - g i) * (g n + g i) by ring]
      exact (hcongr i n hi hn).mul_right _)
    (Q := Q) (β := 2 * (u - 2)) (γ := 2 * (w + 2)) (β' := 2 * (c - u - 2))
    (γ' := 2 * (exponentBreadth (J N) - c * N - w + 2)) (N := N + 1)
    (fun n hn => mul_ne_zero (hg n (by omega)) (hg n (by omega)))
    (fun n hn => by
      have h1 := (hd n (by omega)).1
      rw [htop n (by omega)] at h1
      rw [unbotD_degree_mul (hg n (by omega)) (hg n (by omega))]
      linarith)
    fun n hn => by
      have h1 := hlin n (by omega)
      rw [exponentBreadth, htop n (by omega), (hd n (by omega)).2] at h1
      rw [map_mul, unbotD_degree_mul (by simpa using hg n (by omega))
        (by simpa using hg n (by omega))]
      linarith
  omega

/-- A recurrence polynomial of the coloured Jones function of a knot has degree at least two if a
diagram of the knot is `A`- or `B`-adequate with no more state circles on that side than
crossings. -/
theorem two_le_natDegree_of_semiAdequate {K : Knot} {D D₀ : LinkDiagram} (hD : D.Represents K.1)
    (hD₀ : D₀.Represents K.1)
    (had : (D₀.IsAAdequate ∧ D₀.stateCircles ∅ ≤ D₀.numCrossings) ∨
      (D₀.IsBAdequate ∧ D₀.stateCircles Finset.univ ≤ D₀.numCrossings))
    {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α) :
    2 ≤ α.natDegree := by
  by_contra! hlt
  have hk := hD.isKnotDiagram_iff.2 K.2
  have heq : ∀ n : ℤ, D.coloredJones n = D₀.coloredJones n :=
    LinkDiagram.coloredJones_eq_of_isIsotopic hD hD₀ (Link.isIsotopic_refl _) hk
  have hne : ∀ n : ℕ, 1 ≤ n → D.coloredJones n ≠ 0 := fun n hn =>
    LinkDiagram.coloredJones_ne_zero hk hn
  obtain ⟨N, c, hc⟩ := exists_exponentBreadth_add_eq hα (LinkDiagram.coloredJones_neg hk) hne
    (by omega)
  obtain ⟨P, hP, hcongr⟩ := LinkDiagram.exists_coloredJones_eq_mul_congr hD
  rcases had with ⟨hA, hle⟩ | ⟨hB, hle⟩
  · have := two_le_of_exponentBreadth_add_eq (J := fun n : ℕ => D.coloredJones n) hP hne hcongr
      (Q := D₀.numNegative) (u := 2 * ((D₀.stateCircles ∅ : ℤ) - D₀.numCrossings))
      (w := 2 * ((D₀.numPositive : ℤ) - D₀.stateCircles ∅)) (fun n hn => ?_) hc
    · omega
    · have h := LinkDiagram.minQDegree_coloredJones_of_isAAdequate hA hn
      rw [minQDegree, ← heq] at h
      qify
      linarith
  · have := two_le_of_exponentBreadth_add_eq (J := fun n : ℕ => invert (D.coloredJones n))
      (g := fun n => invert (P n))
      (fun n hn => by rw [hP n hn, map_mul, invert_bracketQInt])
      (fun n hn => by simpa using hne n hn)
      (fun i n hi hn => by
        have h := map_dvd (invert (R := ℤ)) (hcongr i n hi hn)
        simp only [map_sub] at h
        simpa [colourVariable, add_comm] using h)
      (Q := D₀.numPositive) (u := 2 * ((D₀.stateCircles Finset.univ : ℤ) - D₀.numCrossings))
      (w := 2 * ((D₀.numNegative : ℤ) - D₀.stateCircles Finset.univ)) (fun n hn => ?_)
      (c := c) (N := N) fun n hn => ?_
    · omega
    · have h := LinkDiagram.maxQDegree_coloredJones_of_isBAdequate hB hn
      rw [maxQDegree, ← heq] at h
      qify
      linarith
    · have hinv : ∀ f : ℤ[T;T⁻¹], exponentBreadth (invert f) = exponentBreadth f := fun f => by
        rw [exponentBreadth, exponentBreadth, involutive_invert f, add_comm]
      simp only [hinv]
      exact hc n hn

end Canon

end
