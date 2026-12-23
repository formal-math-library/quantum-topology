import Canon.Lemmas.Links3.Proofs.QuantumGroup.StarStructure
import Canon.Lemmas.Links3.QuantumGroup.SpecialisedPolarAdjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylPolarisation

/-!
# The antiautomorphism that is adjoint for the polarisation

The proofs have a linear antiautomorphism of the quantum group over `ℚ(q)` for which an element and
its image are adjoint under the polarisation, its restriction to the Lusztig form over `ℚ[q, q⁻¹]`
and the one of the specialisation at a complex number.  They are the official ones.

## Main results

* `genericEquiv_polarAdjoint`: the quantum group over `ℚ(q)`.
* `contra_smul_ofIntegral`: the Lusztig form. The official one is over `ℤ[q, q⁻¹]`, and it spans the
  one of the proofs (`QuantumGroupStar.span_range_ofIntegral`).
* `otherEquiv_specialisedPolarAdjoint`: the specialisation.
-/

namespace Published3.Links.PolarAdjoint

open _root_.QuantumGroup QuantumGroup Published3.PolarAdjoint QuantumGroupStar

variable {I : Type*} (C : CartanDatum I)

/-- **The quantum group over `ℚ(q)`.** The isomorphism carries the official antiinvolution to the
antiautomorphism of the proofs. -/
theorem genericEquiv_polarAdjoint
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    Uq.genericEquiv C (polarAdjoint _ _ _ x) =
      (Canon.QuantumGroup.contravariantHom C.toOther.rootLattice (Uq.genericEquiv C x)).unop := by
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, polarAdjoint_one, map_smul, map_one, map_smul,
      map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
  | E i =>
    rw [polarAdjoint_E', map_smul, map_mul, Uq.genericEquiv_E, Uq.genericEquiv_F,
      Uq.genericEquiv_K, Canon.QuantumGroup.contravariantHom, Canon.QuantumGroup.lift_E,
      MulOpposite.unop_op]
    rfl
  | F i =>
    rw [polarAdjoint_F', map_smul, map_mul, Uq.genericEquiv_E, Uq.genericEquiv_F,
      Uq.genericEquiv_K, Canon.QuantumGroup.contravariantHom, Canon.QuantumGroup.lift_F,
      MulOpposite.unop_op]
    rfl
  | K μ =>
    rw [polarAdjoint_K, Uq.genericEquiv_K, Canon.QuantumGroup.contravariantHom,
      Canon.QuantumGroup.lift_K, MulOpposite.unop_op]
  | add x y hx hy => simp only [map_add, hx, hy, MulOpposite.unop_add]
  | mul x y hx hy => simp only [map_mul, polarAdjoint_mul, hx, hy, MulOpposite.unop_mul]

/-- **The Lusztig form.** The antiautomorphism of the proofs on the form over `ℚ[q, q⁻¹]` is the
linear extension of the official one on the form over `ℤ[q, q⁻¹]`. -/
theorem contra_smul_ofIntegral (c : LaurentPolynomial ℚ)
    (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    Canon.lusztigForm.contra C.toOther (c • ofIntegral C x) =
      c • ofIntegral C (lusztigPolarAdjoint (RootDatum.rootLattice C) x) := by
  rw [Canon.lusztigForm.contra_smul]
  exact congrArg _ (Subtype.ext (genericEquiv_polarAdjoint C x.1).symm)

/-- **The specialisation.** The isomorphism of the specialisations at a complex number carries the
official antiinvolution to the antiautomorphism of the proofs. -/
theorem otherEquiv_specialisedPolarAdjoint {I : Type} (C : CartanDatum I) (ζ : ℂˣ)
    (x : RestrictedUq (RootDatum.rootLattice C) ℂ ζ) :
    RestrictedUq.otherEquiv C ℂ ζ (specialisedPolarAdjoint (RootDatum.rootLattice C) ℂ ζ x) =
      Canon.LusztigSpecialisation.contra C.toOther ζ (RestrictedUq.otherEquiv C ℂ ζ x) := by
  induction x using StarStructure.induction_smul with
  | hs b u =>
    have h := contra_smul_ofIntegral C 1 u
    rw [one_smul, one_smul] at h
    rw [map_smul, map_smul, map_smul, map_smul, specialisedPolarAdjoint_of,
      RestrictedUq.otherEquiv_ofLusztigForm, RestrictedUq.otherEquiv_ofLusztigForm,
      Canon.LusztigSpecialisation.contra_ofForm]
    exact congrArg (b • Canon.LusztigSpecialisation.ofForm C.toOther ζ ·) h.symm
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Published3.Links.PolarAdjoint
