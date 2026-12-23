import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.ClassicalLimit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.KnotExterior

/-!
# The degree of the recurrence polynomial of a knot

The coloured Jones function of a knot whose localised skein module is spanned by `d` elements has
a nonzero annihilator in the `L`-degrees `0, …, d`, so its recurrence polynomial has degree at most
`d` in `L`.

## Main results

* `Canon.Knot.exists_annihilator_coloredJones`
* `Canon.Knot.natDegree_recurrencePolynomial_le`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.KnotPolynomial Canon.QuantumTorus

namespace Canon.Knot

open Skein.SpaceBracket (evalAt)

/-- Evaluation at the variable `t` is the inclusion of integral into complex coefficients. -/
lemma evalAt_tUnit : evalAt tUnit = laurentComplexification := by
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k r =>
    have hk : ((tUnit ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = T k := by
      induction k using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
      | pred i ih =>
        rw [zpow_sub_one, Units.val_mul, ih, Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec,
          ← T_add, sub_add_cancel]
    rw [laurentComplexification, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.single_eq_C_mul_T, evalAt, LaurentPolynomial.eval₂_C_mul_T, hk, eq_intCast,
      eq_intCast, map_intCast]

/-- If `d` elements span the localised skein module of a knot, its coloured Jones function has a
nonzero annihilator in the `L`-degrees `0, …, d`. -/
theorem exists_annihilator_coloredJones {K : Knot} {D : LinkDiagram} (hD : D.Represents K.1)
    {d : ℕ} (g : Fin d → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤) :
    ∃ P : Canon.QuantumTorus ℂ[T;T⁻¹] variableSquare, P ≠ 0 ∧
      InWindow variableSquare (d + 1) P ∧
      P ∈ recurrenceIdeal variableSquare fun n => laurentComplexification (D.coloredJones n) := by
  obtain ⟨Φ, θ, Ψ, hΦ, hθΨ, hmer, hJ⟩ := K.exists_exteriorPairing tUnit
  obtain ⟨P, hP, hwin, hact⟩ :=
    exists_annihilator_of_span_eq_top Ψ hmer g hg hΦ fun x => ⟨θ x, hθΨ x⟩
  have hf : (fun n => laurentComplexification (D.coloredJones n)) = Φ 1 :=
    funext fun n => by rw [← evalAt_tUnit, ← hJ D hD n]
  rw [← tUnit_sq, hf]
  exact ⟨P, hP, hwin, hact⟩

/-- If `d` elements span the localised skein module of a knot, a recurrence polynomial of its
coloured Jones function has degree at most `d` in `L`. -/
theorem natDegree_recurrencePolynomial_le {K : Knot} {D : LinkDiagram} (hD : D.Represents K.1)
    {d : ℕ} (g : Fin d → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤)
    {α : (ℤ[T;T⁻¹])[X][X]} (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α) :
    α.natDegree ≤ d := by
  obtain ⟨P, hP, hwin, hann⟩ := exists_annihilator_coloredJones hD g hg
  have h := natDegree_lt_of_annihilator hα hP hwin hann
  rw [Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ fun a b hab => by
    ext i
    simpa [laurentComplexification] using congrArg (fun p : ℂ[T;T⁻¹] => p.coeff i) hab)] at h
  omega

end Canon.Knot

end
