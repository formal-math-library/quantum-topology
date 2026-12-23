/-
The isomorphism of the quantum groups at inverse parameters and the bar operator.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixOpFormula
import Canon.Published3.QuantumGroup.InverseParameter

/-!
# The quantum group at the inverse parameter

The homomorphism between the quantum groups at inverse parameters that is used for the universal
R-matrix is the change of the scalars `h ↦ -h` followed by the bar operator.
-/

open PowerSeries QuantumGroup UhComp.ofSeries

namespace Published3.Links.InverseParameter

/-- **Inverse parameters.** The homomorphism of the proofs that keeps the generators is the linear
part of the bar operator: it is the bar operator after the homomorphism that keeps the generators
and sends `h` to `-h` in the coefficients. -/
theorem exists_negHomSymm_eq (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
    (t : C.Component → k⟦X⟧) :
    ∃ β : UhComp.ofSeries k C (-t) →+* UhComp.ofSeries k C fun j => evalNegHom (t j),
      (∀ (r : k⟦X⟧) u, β (r • u) = evalNegHom r • β u) ∧ (∀ i, β (E k C (-t) i) = E k C _ i) ∧
      (∀ i, β (F k C (-t) i) = F k C _ i) ∧ (∀ i, β (H k C (-t) i) = H k C _ i) ∧
      ∀ u, negHomSymm k C t u =
        barOperator k C (t' := t) (fun j => UhB.evalNegHom_evalNegHom (t j)) (β u) := by
  obtain ⟨β, hβ, hE, hF, hH⟩ := exists_ringHom_semilinear (RingHom.id k)
    (isUnit_one.neg : IsUnit (-1 : k)) (C := C) (t₀ := -t) (t := fun j => evalNegHom (t j))
    fun j => by
      rw [UhB.scalarHom_id_neg_one, Pi.neg_apply, map_neg, map_neg, map_one, neg_one_mul, neg_neg]
  refine ⟨β, hβ, hE, hF, hH, fun u => ?_⟩
  have ht : ∀ j, evalNegHom (evalNegHom (t j)) = t j := fun j => UhB.evalNegHom_evalNegHom (t j)
  let b := barOperator k C ht
  have hb (r : k⟦X⟧) (u) : b (r • u) = evalNegHom r • b u := barHom_smul ht r u
  let ψ : UhComp.ofSeries k C (-t) →ₐ[k⟦X⟧] UhComp.ofSeries k C t :=
    { b.toRingHom.comp β with
      commutes' := fun r => by
        change b (β (algebraMap k⟦X⟧ _ r)) = _
        rw [Algebra.algebraMap_eq_smul_one, hβ, map_one, UhB.scalarHom_id_neg_one, hb, map_one,
          UhB.evalNegHom_evalNegHom, Algebra.algebraMap_eq_smul_one] }
  have e : negHomSymm k C t = ψ :=
    hom_ext
      (fun i => (negHomSymm_E k C t i).trans
        ((congrArg b (hE i)).trans (by simp [b, barOperator, barHom])).symm)
      (fun i => (negHomSymm_F k C t i).trans
        ((congrArg b (hF i)).trans (by simp [b, barOperator, barHom])).symm)
      fun i => (negHomSymm_H k C t i).trans
        ((congrArg b (hH i)).trans (by simp [b, barOperator, barHom])).symm
  exact AlgHom.congr_fun e u

end Published3.Links.InverseParameter
