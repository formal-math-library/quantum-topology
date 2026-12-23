/-
Conway mutation preserves the HOMFLY-PT and Kauffman polynomials: proof.
-/
import Canon.LinkPoly.Mutation.Statements
import Canon.Lemmas.LinkPoly.Mutation.Kauffman
import Canon.Lemmas.LinkPoly.Mutation.Mutant
import Canon.Lemmas.LinkPoly.Mutation.Polynomials

/-!
# Proof that mutation preserves the HOMFLY-PT and Kauffman polynomials

A knot and a mutant of it have codes that differ by a turn of a disc, and the values of both
polynomials computed by switching crossings agree on such codes.
-/

open scoped Manifold
open LaurentPolynomial

namespace LinkPoly

/-- **Mutation preserves the HOMFLY-PT and Kauffman polynomials**, proved.

Route: the diagrams of the mutant come from `Knot.Link.IsMutant.exists_discMutation`.  Conway's
skein-theoretic argument, that a tangle reduces to tangles which the half turns leave unchanged,
is an induction on codes: the relations reduce both codes to stacked strands, whose values are
explicit (`LinkPoly.Descent.homflyValue_eq_of_discMutation`,
`LinkPoly.KauffmanDescent.value_eq_of_discMutation`).  The two functions on codes are the
polynomials (`Homfly.polynomial_eq_homflyValue`, `Knot.Link.kauffmanPolynomial_eq_value`).
Departure: no linear skein space of tangles is formed. -/
theorem homfly_kauffman_eq_of_isMutant_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K') :
    Homfly.polynomial K' = Homfly.polynomial K ∧
      ∀ K₀ K₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K₀.toSphere.IsotopicB K → K₀'.toSphere.IsotopicB K' →
          K₀'.kauffmanPolynomial = K₀.kauffmanPolynomial := by
  obtain ⟨M, M', P, o, P', o', μ, hM, hM', hP, hP', hcurl, hcar⟩ := h.exists_discMutation
  refine ⟨?_, fun K₀ K₀' h₀ h₀' => ?_⟩
  · let a := Homfly.laurentV⁻¹
    let δ : ℤ[T;T⁻¹][T;T⁻¹] :=
      ((a : ℤ[T;T⁻¹][T;T⁻¹]) - ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) * T (-1)
    have hδ : T 1 * δ =
        (a : ℤ[T;T⁻¹][T;T⁻¹]) - ((a⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) := by
      simp only [δ]
      rw [mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [Homfly.polynomial_eq_homflyValue hδ K' ⟨M', hM', hP'⟩,
      Homfly.polynomial_eq_homflyValue hδ K ⟨M, hM, hP⟩]
    exact (Descent.homflyValue_eq_of_discMutation hδ μ o o' hP.isPlanar hP'.isPlanar hcurl
      hcar).symm
  · let δ : ℤ[T;T⁻¹][T;T⁻¹] :=
      ((kauffmanA : ℤ[T;T⁻¹][T;T⁻¹]) +
        ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹])) * T (-1) - 1
    have hδ : T 1 * (δ + 1) = (kauffmanA : ℤ[T;T⁻¹][T;T⁻¹]) +
        ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) := by
      simp only [δ]
      rw [sub_add_cancel, mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [Knot.Link.kauffmanPolynomial_eq_value hδ one_ne_zero (h₀'.trans hM') hP',
      Knot.Link.kauffmanPolynomial_eq_value hδ one_ne_zero (h₀.trans hM) hP, μ.writhe_eq hcar,
      KauffmanDescent.value_eq_of_discMutation (by ring) (by linear_combination hδ) μ
        hP.isPlanar hP'.isPlanar hcurl]

end LinkPoly
