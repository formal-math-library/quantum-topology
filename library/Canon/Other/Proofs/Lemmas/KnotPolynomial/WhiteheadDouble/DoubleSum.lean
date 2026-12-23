import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.UntwistedDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.CableAbsorb
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.DoubleColouredJones

/-!
# The coloured Jones polynomials of an untwisted Whitehead double

An untwisted Whitehead double has a diagram whose coloured Jones polynomials are combinations of
those of the odd colours of a diagram of its companion, with the colour coefficients.

## Main results

* `Canon.Knot.IsUntwistedWhiteheadDouble.exists_coloredJones_eq_sum`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

open WhiteheadDouble

/-- An untwisted Whitehead double has a diagram with the coloured Jones polynomials
`∑ c < N, colourCoeff N c * J (2 * c + 1)`, the coefficients inverted for the negative clasp,
`J` those of a diagram of the companion. -/
theorem Knot.IsUntwistedWhiteheadDouble.exists_coloredJones_eq_sum {C K : Knot}
    (hK : C.IsUntwistedWhiteheadDouble K) :
    ∃ (D D' : LinkDiagram) (σ : Bool),
      (∃ M, C.1.IsIsotopicUnoriented M ∧ D.IsProjectionOf M) ∧
      (∃ M, K.1.IsIsotopicUnoriented M ∧ D'.IsProjectionOf M) ∧
      ∀ N : ℕ, N ≠ 0 → D'.coloredJones N = ∑ c ∈ range N,
        (if σ then invert (colourCoeff N c) else colourCoeff N c) *
          D.coloredJones ((2 * c + 1 : ℕ) : ℤ) := by
  obtain ⟨D, Kc, ψ, σ, D', hDC, hw, hψ, hDK, hiso, hw'⟩ := hK.exists_diagram
  refine ⟨D, D', σ, hDC, hDK, fun N hN => ?_⟩
  have hknot : ∀ {L : Knot} {E : LinkDiagram},
      (∃ M, L.1.IsIsotopicUnoriented M ∧ E.IsProjectionOf M) → E.IsKnotDiagram :=
    fun {L E} ⟨M, hM, hE⟩ => hE.numComponents_eq.trans (hM.numComponents_eq.symm.trans L.2)
  let φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  let A : (FractionRing ℤ[T;T⁻¹])ˣ := Units.map φ.toMonoidHom (isUnit_T (R := ℤ) 1).unit
  have ha : φ (T 1) = A := by simp [A, φ]
  have hb : φ (T (-1)) = ((A⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) := by
    refine (eq_inv_of_mul_eq_one_left ?_).trans (Units.val_inv_eq_inv_val A).symm
    rw [← ha, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  have hd : φ circleValue = modelLoop A := by
    rw [show circleValue = -(T 1 ^ 2) - T (-1) ^ 2 by rw [circleValue, T_pow, T_pow]; rfl,
      map_sub, map_neg, map_pow, map_pow, ha, hb, modelLoop, loopValue_forms]
  have hd0 : modelLoop A ≠ 0 := by
    rw [← hd, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    simpa using chebyshevS_eval_circleValue_ne_zero 1
  exact coloredJones_eq_sum_colourCoeff φ (IsFractionRing.injective _ _) A ha (hknot hDC)
    (hknot hDK) Kc ψ hψ σ (fun j => kauffmanBracket_cable_whiteheadDouble Kc σ hiso φ ha hb hd
      hd0 j) hw hw' hN

end Canon
