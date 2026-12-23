import Canon.Lemmas.Links3.Proofs.QuantumGroup.GlobalVector
import Canon.Lemmas.Links3.Proofs.QuantumGroup.ShapovalovForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylPositive
import Canon.Other.Proofs.Lemmas.QuantumGroup.TwistedShapovalovNondegenerate

/-!
# The q-Shapovalov form in the global basis

The proof that the Weyl modules are unitary at a root of unity uses the products of the vectors
`G(b) v_λ` of the global basis of `V(λ)`, as Laurent polynomials in `q`.  They are the values of the
official q-Shapovalov form at the members of the official global basis.

## Main result

* `Published3.Links.HighestWeight.shapovalov_globalVector`
-/

open QuantumGroup QuantumGroup.IntegrableModule

namespace Published3.Links.HighestWeight

variable {I : Type} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- **The matrix of the q-Shapovalov form** in the global basis.  The vectors `G(b) v_λ` that do not
vanish are the members of the official global basis of `V(λ)`, by `bijOn_globalVector`. -/
theorem shapovalov_globalVector (b b' : Canon.NegativeHalf.GlobalLabel C.toOther) :
    shapovalov W lam hlam
        (moduleEquiv W lam hlam (Canon.QuantumGroup.globalVector C.toOther (labels W lam) b))
        (moduleEquiv W lam hlam (Canon.QuantumGroup.globalVector C.toOther (labels W lam) b')) =
      Canon.rationalLaurentHom
        (Canon.lusztigForm.globalGram C.toOther (labels W lam) b b') := by
  refine (ShapovalovForm.shapovalov_moduleEquiv W lam hlam _ _).trans ?_
  rw [Canon.QuantumGroup.shapovalovForm_eq_polarisation, Canon.QuantumGroup.globalVector,
    Canon.QuantumGroup.highestWeightBar_projHighestWeight,
    ((Canon.QuantumGroup.crystalLabelling C.toOther).isGlobal_globalVec _ b).bar_eq]
  exact (Canon.lusztigForm.rationalLaurentHom_globalGram _ b b').symm

end Published3.Links.HighestWeight
