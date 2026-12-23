/-
The action behind the evaluation.
-/
import Canon.Lemmas.TensorCat.Dual.DenseActionFunctor
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.TensorCat.TC.Product

/-!
# The action behind the evaluation

The action of the enveloping category `C ⊠ C^rev` on `C` from which the evaluation of the duality
between `C` and its opposite comes (`TensorCat.FinTensorCat.evaluationActionData`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinTensorCat

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- The functor of a presentation of a product of finite tensor categories is dense for
right exact functors. -/
theorem Product.isRexDense (P : Product C D E) : IsRexDense k P.functor := by
  have h := P.isDeligneTensorProduct.isRexDense
  rwa [Functor.uncurry_obj_curry_obj] at h

variable (C) in
/-- The left action of `C × Cᵐᵒᵖ` on a finite tensor category `C`:
`(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d`. -/
@[reducible]
def envelopingLeftAction : MonoidalLeftAction (C.carrier × C.mop.carrier) C.carrier :=
  twoSidedLeftAction C.carrier

attribute [local instance] envelopingLeftAction

namespace Product

section Evaluation

variable (P : Product C C.mop E)

/-- The two-sided action of `C × Cᵐᵒᵖ` on `C` extends along a presentation of `E` as the
product of `C` and its monoidal opposite to a functor `E × C → C`, right exact and linear in
each variable. -/
theorem exists_evaluationActionFunctor :
    ∃ t : DenseLeftActionFunctor P.functor (𝟭 C.carrier), IsRightExactBilinear k t.act := by
  obtain ⟨G, hG, ⟨e⟩⟩ := P.isDeligneTensorProduct.exists_bifunctor_iso_left
    C.isFiniteAbelian.abelian C.isFiniteAbelian.abelian
    (twoSidedLeftActionFunctor C.carrier)
    (isRightExactLinear_twoSidedLeftActionFunctor_obj C.carrier C.tensor_bilinear)
    (isRightExactBilinear_curry_twoSidedLeftActionFunctor_flip_obj C.carrier C.tensor_bilinear)
  rw [Functor.uncurry_obj_curry_obj] at e
  refine ⟨{ act := G
            φ := fun x y => (e.app x).app y
            φ_natural_left := fun f y => ?_
            φ_natural_right := fun x _ _ g => ?_ }, hG⟩
  · exact congrArg (fun t => t.app y) (e.hom.naturality f)
  · exact (e.hom.app x).naturality g

/-- A functor `E × C → C`, right exact and linear in each variable, extending the two-sided
action of `C × Cᵐᵒᵖ` on `C` along a presentation of `E` as the product of `C` and its
monoidal opposite. -/
noncomputable def evaluationActionFunctor : DenseLeftActionFunctor P.functor (𝟭 C.carrier) :=
  P.exists_evaluationActionFunctor.choose

/-- The extension of the two-sided left action is right exact and linear in each
variable. -/
theorem isRightExactBilinear_evaluationActionFunctor :
    IsRightExactBilinear k P.evaluationActionFunctor.act :=
  P.exists_evaluationActionFunctor.choose_spec

/-- The data of the left action of `E` on `C` extending the two-sided action of
`C × Cᵐᵒᵖ`. -/
noncomputable def evaluationActionData : DenseLeftActionData P.functor (𝟭 C.carrier) :=
  P.evaluationActionFunctor.denseLeftActionData P.isRexDense (isRexDense_id k)
    C.isFiniteAbelian.abelian E.tensor_bilinear P.isRightExactBilinear_evaluationActionFunctor

end Evaluation

end Product

end FinTensorCat

end TensorCat
