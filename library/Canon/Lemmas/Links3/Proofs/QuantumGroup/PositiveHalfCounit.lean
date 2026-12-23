import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Embedding
import Canon.Published3.QuantumGroup.PositiveHalfCounit

/-!
# The augmentation of the positive half of a quantum group

`Canon.NegativeHalf.posAugmentation` is an algebra map from the algebra presented by the quantum
Serre relations to the field of rational functions that sends every generator to zero.  It is the
official counit `Published3.QuantumGroup.PositiveHalf.counit` of the same Cartan datum.

## Main results

* `Published3.Links.counit_positiveHalfEquiv`: the two maps agree.
-/

namespace Published3.Links

open Canon Canon.NegativeHalf Published3.QuantumGroup

/-- **The augmentation** of the positive half of a quantum group is its official counit, under the
isomorphism of the two presented algebras. -/
theorem counit_positiveHalfEquiv {I : Type*} (D : CartanDatum I)
    (x : RootDatum.TriangularModel.Pos D qVar) :
    PositiveHalf.counit (RatFunc ℚ) qVar _ (positiveHalfEquiv D qVar x) = posAugmentation x := by
  suffices h : (PositiveHalf.counit (RatFunc ℚ) qVar _).comp (positiveHalfEquiv D qVar).toAlgHom =
      posAugmentation from DFunLike.congr_fun h x
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
  have h1 : PositiveHalf.counit (RatFunc ℚ) qVar _
      (positiveHalfEquiv D qVar (RootDatum.TriangularModel.theta D qVar i)) = 0 := by
    rw [positiveHalfEquiv_theta, PositiveHalf.counit, PositiveHalf.lift_theta]
  have h2 : posAugmentation (RootDatum.TriangularModel.theta D qVar i) = 0 :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply 0 i)
  exact h1.trans h2.symm

end Published3.Links
