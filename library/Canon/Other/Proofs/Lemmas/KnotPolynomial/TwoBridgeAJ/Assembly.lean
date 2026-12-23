import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Reduced
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.NotUnknot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.DegreeBound
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Existence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.TwoBridge
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.KnotConclusion
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction
import Canon.Other.Proofs.Lemmas.Skein.Localized.TwoBridgeFibre

/-!
# The recurrence polynomial of a two-bridge knot

Where the skein module of the exterior of `b(p, m)` is finite over the polynomials in the
meridian, `(p + 1) / 2` elements span the localised module: so the coloured Jones function has a
recurrence polynomial, of degree at most `(p + 1) / 2` in `L`, and at least two as the knot is
knotted.

## Main results

* `Canon.Knot.exists_span_localizedSkeinModule_twoBridge`
* `Canon.Knot.exists_isRecurrencePolynomial_twoBridge`
* `Canon.Knot.natDegree_recurrencePolynomial_le_twoBridge`
* `Canon.Knot.two_le_natDegree_twoBridge`
* `Canon.Knot.hasAJProperty_twoBridge`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.CharacterVariety

namespace Canon.Knot

variable {K : Knot} {p : ℕ} {m : ℤ}
  {X : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit →ₗ[ℂ[T;T⁻¹]]
    SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit}
  (hX : ∀ L U, K.IsMeridianExtension L U →
    X (SkeinModule.mk _ _ _ L) = SkeinModule.mk _ _ _ U)
  [Module.Finite (ℂ[T;T⁻¹])[X] (Module.AEval' X)]
  (hp : 1 < p) (hodd : Odd p) (h : K.1.IsTwoBridgeOfType p m)

include hX hp hodd h in
/-- Where the skein module is finite over the polynomials in the meridian, `(p + 1) / 2` elements
span the localised one. -/
theorem exists_span_localizedSkeinModule_twoBridge :
    ∃ g : Fin ((p + 1) / 2) → K.LocalizedSkeinModule,
      Submodule.span LocalizedMeridianRing (Set.range g) = ⊤ := by
  obtain ⟨u, -, hu⟩ := K.exists_span_twoBridge hp hodd h
  exact ⟨u, hu (localizedSkeinModule_finite X hX)⟩

variable {D : LinkDiagram} (hD : D.Represents K.1)

include hX hp hodd h hD in
/-- The coloured Jones function of `b(p, m)` has a recurrence polynomial. -/
theorem exists_isRecurrencePolynomial_twoBridge :
    ∃ α : (ℤ[T;T⁻¹])[X][X], IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α := by
  obtain ⟨g, hg⟩ := exists_span_localizedSkeinModule_twoBridge hX hp hodd h
  obtain ⟨P, hP, -, hann⟩ := exists_annihilator_coloredJones hD g hg
  exact exists_isRecurrencePolynomial hP hann

variable {α : (ℤ[T;T⁻¹])[X][X]}
  (hα : IsRecurrencePolynomial laurentComplexification variableSquare
    (fun n => laurentComplexification (D.coloredJones n)) α)

include hX hp hodd h hD hα in
/-- The recurrence polynomial of `b(p, m)` has degree at most `(p + 1) / 2` in `L`. -/
theorem natDegree_recurrencePolynomial_le_twoBridge : α.natDegree ≤ (p + 1) / 2 := by
  obtain ⟨g, hg⟩ := exists_span_localizedSkeinModule_twoBridge hX hp hodd h
  exact natDegree_recurrencePolynomial_le hD g hg hα

omit [Module.Finite (ℂ[T;T⁻¹])[X] (Module.AEval' X)] in
include hp hodd h hD hα in
/-- The recurrence polynomial of `b(p, m)` has degree at least two in `L`. -/
theorem two_le_natDegree_twoBridge : 2 ≤ α.natDegree :=
  two_le_natDegree_of_isTwoBridgeOfType (not_isUnknot_of_isTwoBridgeOfType hp hodd h) h
    (by omega) hD hα

omit hD in
include hX hp hodd h in
/-- A two-bridge knot `b(p, m)` has the AJ property if its A-polynomial without `L - 1` is
irreducible over `ℤ` of degree `(p - 1) / 2` in `L`. -/
theorem hasAJProperty_twoBridge {A : ℂ[X][X]} (hA : IsReducedKnotAPolynomial K.1.sphereImage A)
    (hirr : ∃ B : ℤ[X][X], Irreducible B ∧
      B.map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = A)
    (hdeg : A.natDegree = (p - 1) / 2) : K.HasAJProperty := by
  obtain ⟨D, hD, -⟩ := exists_isAdequate_of_isTwoBridgeOfType h (by omega)
  obtain ⟨α, hα⟩ := exists_isRecurrencePolynomial_twoBridge hX hp hodd h hD
  obtain ⟨g, hg⟩ := exists_span_localizedSkeinModule_twoBridge hX hp hodd h
  obtain ⟨B, hB, hBA⟩ := hirr
  have hA0 : A ≠ 0 := by
    rw [← hBA]
    exact (Polynomial.map_ne_zero_iff
      (Polynomial.map_injective _ Int.cast_injective)).2 hB.ne_zero
  have hd : (p + 1) / 2 = ((Polynomial.X - 1) * A).natDegree := by
    rw [← Polynomial.C_1, Polynomial.natDegree_mul (X_sub_C_ne_zero 1) hA0,
      Polynomial.natDegree_X_sub_C, hdeg]
    obtain ⟨k, rfl⟩ := hodd
    omega
  exact ⟨_, hA, D, hD, α, hα, mEssentiallyEqual_reduceAtNegOne_of_span hD hA
    (g ∘ finCongr hd.symm) (by rwa [(finCongr hd.symm).surjective.range_comp g])
    ⟨B, hB, hBA⟩ hα fun _ => two_le_natDegree_twoBridge hp hodd h hD hα⟩

end Canon.Knot

end
