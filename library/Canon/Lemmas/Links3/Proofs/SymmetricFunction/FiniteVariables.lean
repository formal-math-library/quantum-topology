import Canon.Lemmas.Links3.Proofs.SymmetricFunction.SchurPolynomials
import Canon.Published3.SymmetricFunction.Alternant

/-!
# Symmetric functions in finitely many variables

## Main results

* `Published3.Links.toVariables_eq`: the map from symmetric functions to polynomials in `n`
  variables.
* `Published3.Links.betaSeq_eq_addStaircase`: the exponents of an alternant.
-/

noncomputable section

namespace Published3.Links

/-- The map that writes symmetric functions in `n` variables is the official one. -/
theorem toVariables_eq (R : Type*) [CommRing R] (n : ℕ) :
    TopologicalVertex.toVariables R n = (toVariables R n).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun m => ?_
  · exact (MvPolynomial.eval₂_C _ _ r).trans ((toVariables R n).commutes r).symm
  · refine (MvPolynomial.eval₂_X _ _ m).trans
      ((JacobiTrudi.completeHom_X_eq_hsymm R (m + 1)).trans ?_)
    exact (congrArg (SymmetricFunctionRing.proj n)
      (MvPolynomial.aeval_X (fun m => SymmetricFunctionRing.complete R (m + 1)) m)).symm

/-- The exponents of an alternant are the official ones. -/
theorem betaSeq_eq_addStaircase {n : ℕ} (b : Fin n → ℕ) :
    TopologicalVertex.betaSeq b = addStaircase b :=
  rfl

end Published3.Links
