/-
Centres and bimodule endofunctors are finite monoidal categories.
-/
import Canon.Lemmas.TensorCat.Column.IndecomposableCriterion
import Canon.Lemmas.TensorCat.KongZheng.General.CentreTensor
import Canon.Lemmas.TensorCat.KongZheng.General.EndExact
import Canon.Lemmas.TensorCat.KongZheng.General.EndFinite
import Canon.Lemmas.TensorCat.KongZheng.Identity.RegularEval
import Canon.FurtherNotions.MonoidalBimodule

/-!
# The Drinfeld centre and the bimodule endofunctors are finite

* `TensorCat.FinBimodCat.isFiniteMonoidal_endCat`: the bimodule endofunctors of a finite bimodule
  category form a finite monoidal category.
* `TensorCat.FinTensorCat.isFiniteMonoidal_centre`: so does the Drinfeld centre of a finite tensor
  category, the endofunctors of the regular bimodule category.
* `TensorCat.FinTensorCat.isTensor_centre_of_isIndecomposableTensorCat`: the centre of an
  indecomposable one is a finite tensor category with a simple unit object.
-/

noncomputable section

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory ComparisonTheorems.MonoidalBimodule

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k]

/-- The bimodule endofunctors of a finite bimodule category form a finite monoidal category. -/
theorem FinBimodCat.isFiniteMonoidal_endCat {C D : FinTensorCat.{w, v, v} k}
    (M : FinBimodCat k C D) : IsFiniteMonoidal k M.endCat :=
  have := M.isFiniteAbelian_endCat
  { tensor_bilinear := M.isRightExactBilinear_curriedTensor_endCat }

/-- The Drinfeld centre of a finite tensor category is a finite monoidal category. -/
theorem FinTensorCat.isFiniteMonoidal_centre (C : FinTensorCat.{w, v, v} k) :
    IsFiniteMonoidal k (linearMonoidalCat k C.carrier) := by
  obtain ⟨_⟩ := C.rigid
  have := (FinBimodCat.regular C).isFiniteAbelian_endCat
  have h := FinBimodCat.isTensorFunctor_regularEval C
  have : (FinBimodCat.regularEval C).asEquivalence.functor.Additive := h.1
  have : (FinBimodCat.regularEval C).asEquivalence.functor.Linear k := h.2.1
  have := IsFiniteAbelian.of_equivalence k (FinBimodCat.regularEval C).asEquivalence
  have : RigidCategory (linearMonoidalCat k C.carrier) :=
    inferInstanceAs (RigidCategory (DrinfeldCenter C.carrier))
  exact
    { tensor_bilinear :=
        ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive,
            inferInstanceAs ((tensorLeft X).Linear k),
            tensorLeft_preservesFiniteColimits_of_rigid X⟩,
          fun X => ⟨inferInstanceAs (tensorRight X).Additive,
            inferInstanceAs ((tensorRight X).Linear k),
            tensorRight_preservesFiniteColimits_of_rigid X⟩⟩ }

/-- The Drinfeld centre of an indecomposable finite tensor category over an algebraically closed
field is a tensor category. -/
theorem FinTensorCat.isTensor_centre_of_isIndecomposableTensorCat [IsAlgClosed k]
    {C : FinTensorCat.{w, v, v} k} (hC : FurtherNotions.IsIndecomposableTensorCat C) :
    IsTensor k (linearMonoidalCat k C.carrier) :=
  have := C.isFiniteMonoidal_centre
  C.isTensor_centre ((FurtherNotions.isIndecomposableTensorCat_iff_isIndecomposable C).1 hC)

end TensorCat
