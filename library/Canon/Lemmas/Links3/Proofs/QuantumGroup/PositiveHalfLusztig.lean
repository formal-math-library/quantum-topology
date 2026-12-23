/-
The map from the positive half of a quantum group to Lusztig's algebra used in the proofs is the
published one.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.NegativeHalf
import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.FormPairing
import Canon.Published3.QuantumGroup.PositiveHalfLusztig

/-!
# The positive half of a quantum group and Lusztig's algebra `f`

The proofs map the positive half at the parameter `q` to the algebra `f` over `ℚ(q)`, each generator
going to the generator with its index. Both algebras are isomorphic to the published ones, and the
isomorphisms carry this map to the published one.

## Main result

* `Published3.Links.PositiveHalfLusztig.lusztigEquiv_toHalf`: the maps agree.
-/

noncomputable section

open Canon.RootDatum.TriangularModel Published3.QuantumGroup

namespace Published3.Links.PositiveHalfLusztig

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The map that fixes the generators is the published one. -/
theorem lusztigEquiv_toHalf (x : Pos D Canon.qVar) :
    NegativeHalf.lusztigEquiv D (Pos.toHalf x) =
      PositiveHalf.toLusztigAlgebra (RootDatum.cartanDatum D) (Or.inl rfl)
        (positiveHalfEquiv D Canon.qVar x) := by
  set f := PositiveHalf.toLusztigAlgebra (RootDatum.cartanDatum D) (v := Canon.qVar) (Or.inl rfl)
  refine AlgHom.congr_fun (φ₁ := (NegativeHalf.lusztigEquiv D).toAlgHom.comp Pos.toHalf)
    (φ₂ := f.comp (positiveHalfEquiv D Canon.qVar).toAlgHom) (Pos.hom_ext fun i => ?_) x
  change NegativeHalf.lusztigEquiv D (Pos.toHalf (theta D Canon.qVar i)) =
    f (positiveHalfEquiv D Canon.qVar (theta D Canon.qVar i))
  rw [Pos.toHalf_theta, NegativeHalf.lusztigEquiv_theta, positiveHalfEquiv_theta]
  exact (PositiveHalf.lift_theta ..).symm

end Published3.Links.PositiveHalfLusztig

end
