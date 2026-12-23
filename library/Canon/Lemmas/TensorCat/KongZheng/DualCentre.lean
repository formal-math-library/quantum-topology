/-
The centre of a category and that of its dual category with respect to a module category.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentreFunctor.Linear
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.KongZheng.EndCentre
import Canon.Lemmas.TensorCat.SurfaceDefects.FusionIndecomposable
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.TensorCat.TC.Vect

/-!
# The centre of the dual category

Let `C` be an indecomposable multifusion category over an algebraically closed field of
characteristic zero and `M` a nonzero semisimple module category, that is a bimodule category
from `C` to `Vect`. The left centre functor identifies the centre of `C` with the centre of the
category of module endofunctors of `M`.

* `TensorCat.FinBimodCat.isEquivalence_leftCentreFunctor_of_FPdimCat_eq_one`: the identification
  whenever the other centre has dimension `1`.
* `TensorCat.FinBimodCat.isEquivalence_leftCentreFunctor_vect`: the case of module categories.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- When the centre of the category acting on the right has dimension `1`, the left centre
functor is an equivalence onto the centre of the bimodule endofunctors. -/
theorem isEquivalence_leftCentreFunctor_of_FPdimCat_eq_one {C D : FinTensorCat.{w, v, v + 1} k}
    (M : FinBimodCat k C D) [IsSemisimple M.carrier] [IsMultifusion k C.carrier]
    [IsMultifusion k D.carrier] (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n)
    [IsFusion k (DrinfeldCenter D.carrier)] (h : FPdimCat k (DrinfeldCenter D.carrier) = 1) :
    M.leftCentreFunctor.IsEquivalence := by
  have hC1 := isFusion_center_of_isIndecomposable k hC
  obtain ⟨hE, hdim⟩ := M.FPdimCat_center_oppositeEndCat_large hC hD hM
  rw [h, mul_one] at hdim
  let _ : M.leftCentreFunctor.Braided := M.leftCentreBraided
  have : Simple (𝟙_ (DrinfeldCenter M.oppositeEndCat)) := IsFusion.simple_unit k _
  have : M.leftCentreFunctor.Faithful := faithful_of_isFusion k _ (id_nonzero _)
  have : M.leftCentreFunctor.Full := full_of_hasTrivialMugerCenter k M.leftCentreFunctor
    (hasTrivialMugerCenter_center_of_isIndecomposable k hC)
    (IsFusion.unit_end (k := k) (C := DrinfeldCenter M.oppositeEndCat)).2
  have : M.leftCentreFunctor.EssSurj := essSurj_of_FPdimCat_le k _ hdim.le
  exact {}

/-- **The centre of a category is the centre of its dual category.** For a nonzero semisimple
module category of an indecomposable multifusion category the left centre functor is an
equivalence onto the centre of the category of module endofunctors. -/
theorem isEquivalence_leftCentreFunctor_vect {C : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C (FinTensorCat.vect k)) [IsSemisimple M.carrier]
    [IsMultifusion k C.carrier] (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hM : ∃ n : M.carrier, ¬ IsZero n) : M.leftCentreFunctor.IsEquivalence := by
  have hV : IsFusion k (FinTensorCat.vect k).carrier := fgModuleCat_isFusion
  have : IsFusion k (DrinfeldCenter (FinTensorCat.vect k).carrier) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  refine M.isEquivalence_leftCentreFunctor_of_FPdimCat_eq_one hC
    (IsFusion.isIndecomposable k _) hM ?_
  rw [DrinfeldCenter.FPdimCat_eq_sq k, show FPdimCat k (FinTensorCat.vect k).carrier = 1 from
    FrobeniusPerron.FPdimCat_fgModuleCat k, one_pow]

end TensorCat.FinBimodCat
