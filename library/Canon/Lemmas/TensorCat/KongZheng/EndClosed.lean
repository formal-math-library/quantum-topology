/-
The bimodule endofunctors form a closed bimodule over the two centres.
-/
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.TensorCat.CentreFunctor.Linear
import Canon.Lemmas.TensorCat.KongZheng.EndCentre
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.WittGroup.Products

/-!
# Closedness of the bimodule of bimodule endofunctors

* `TensorCat.FinBimodCat.isClosed_oppositeEndBimodule`: for indecomposable multifusion
  categories `C`, `D` and a nonzero semisimple bimodule category `M`, the canonical functor
  exhibits the centre of `Fun_{C|D}(M, M)` as the Deligne product of the two centres: its two
  restrictions are braided out of non-degenerate categories and have centralizing images, and
  the dimensions multiply.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

universe w v

namespace TensorCat.FinBimodCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}
  (M : FinBimodCat k C D) [IsSemisimple M.carrier]

/-- The centre of the bimodule endofunctors is the completion by direct sums of the pairs of
central objects. -/
theorem isDeligneProduct_oppositeEndCentreFunctor [IsMultifusion k C.carrier] [IsMultifusion k D.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    IsDeligneProduct k M.oppositeEndCentreFunctor := by
  have hC1 := isFusion_center_of_isIndecomposable k hC
  have hD1 := isFusion_center_of_isIndecomposable k hD
  have hC2 := hasTrivialMugerCenter_center_of_isIndecomposable k hC
  have hD2 := hasTrivialMugerCenter_center_of_isIndecomposable k hD
  obtain ⟨hE, hdim⟩ := M.FPdimCat_center_oppositeEndCat hC hD hM
  have hD3 : @HasTrivialMugerCenter (DrinfeldCenter D.carrier) _ _
      (reverseBraidedCategory (DrinfeldCenter D.carrier)) _ := fun X hX =>
    hD2 X fun Y hY => (RevBraided.centralize_iff (M := DrinfeldCenter D.carrier) X Y).1 (hX Y hY)
  let _ : M.leftCentreFunctor.Braided := M.leftCentreBraided
  let _ : BraidedCategory (DrinfeldCenter D.carrier) :=
    reverseBraidedCategory (DrinfeldCenter D.carrier)
  let _ : M.rightCentreFunctor.Braided := M.rightCentreBraided
  have h : ∀ X Y, Centralize (M.leftCentreFunctor.obj X) (M.rightCentreFunctor.obj Y) :=
    M.centralize_leftCentre_rightCentre
  exact (isDeligneProduct_of_FPdimCat_eq_mul k M.leftCentreFunctor M.rightCentreFunctor
    hC2 hD3 h hdim).1

/-- **The bimodule of bimodule endofunctors is closed.** -/
theorem isClosed_oppositeEndBimodule [IsMultifusion k C.carrier] [IsMultifusion k D.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    M.oppositeEndBimodule.IsClosed :=
  haveI := isFusion_center_of_isIndecomposable k hC
  haveI := isFusion_center_of_isIndecomposable k hD
  haveI := (M.FPdimCat_center_oppositeEndCat hC hD hM).1
  (M.isDeligneProduct_oppositeEndCentreFunctor hC hD hM).isDeligneTensorProduct

end TensorCat.FinBimodCat
