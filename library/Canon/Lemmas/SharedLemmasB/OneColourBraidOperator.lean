/-
The operator of a braid whose strands all carry one colour.
-/
import Canon.ColoredJones.BraidOperator
import Canon.Lemmas.ColoredJones.OneColour

/-!
# The operator of a braid with one colour and the matrix of its words

`ColoredJones.braidOperator` is the operator of a braid whose strands carry any colours, a linear
map over the field of fractions, and `ColoredJones.braidMatrix` the matrix of a braid word all of
whose strands carry the colour `N`, over the Laurent polynomials.  For the constant colour `N` the
matrix of the operator in the basis of the tensors `e_a` is that of any word of the braid.

## Main result

* `SharedLemmasB.OneColourBraidOperator.toMatrix_braidOperator`.
-/

open LaurentPolynomial ColoredJones Module

namespace SharedLemmasB.OneColourBraidOperator

/-- **Strands of one colour.**  In the basis of the tensors `e_a` the operator of a braid all of
whose strands carry the colour `N` has the matrix `braidMatrix N m w` of every word `w` of the
braid. -/
theorem toMatrix_braidOperator {N m : ℕ} {β : Braid.BraidGroup m} {w : List (Fin (m - 1) × Bool)}
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = β) :
    LinearMap.toMatrix
        (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin N))
        (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin N))
        (braidOperator β fun _ => N) =
      (braidMatrix N m w).map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) := by
  ext b a
  refine (congr_fun₂ (LinearMap.toMatrix_toLin _ _ _) b a).trans ?_
  rw [Matrix.of_apply, Matrix.map_apply, ← tau_const_eq_braidMatrix]
  exact congrArg _ (Exists.choose_spec (existsUnique_tau_of_braid_fin β (fun _ => N) a b)
    |>.1 w hw).symm

end SharedLemmasB.OneColourBraidOperator
