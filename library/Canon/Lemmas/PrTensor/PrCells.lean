/-
The cells of the Morita theory of tensor categories, read in `CategoryTheory.Pr`.
-/
import Canon.Lemmas.PrTensor.PrComparison
import Canon.PrTensor.Bimodule

/-!
# Tensor categories and bimodule categories as objects of `CategoryTheory.Pr`

* `PrTensorLemmas.toPr C`: the locally presentable linear category under a tensor category of
  the presentable setting, a tensor category in the sense of
  `CategoryTheory.Pr.IsTensorCategory`.
* `PrTensorLemmas.bimodToPr M`: the one under a bimodule category, a bimodule category in the
  sense of `CategoryTheory.Pr.BimoduleCategory`.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {C D : TensCat k}

/-- The category under a tensor category of the presentable setting, as an object of `Pr`. -/
@[reducible]
def toPr (C : TensCat k) : Pr.{u, u, u + 1} k :=
  letI := C.isPrTensor.locallyPresentable
  ⟨C.carrier⟩

instance instMonoidalToPr (C : TensCat k) : MonoidalCategory (toPr C) := C.monoidal

instance instIsTensorCategoryToPr (C : TensCat k) :
    CategoryTheory.Pr.IsTensorCategory k (toPr C) :=
  isTensorCategory_of_isPrTensor C.carrier C.isPrTensor

/-- The category under a bimodule category of the presentable setting, as an object of `Pr`. -/
def bimodToPr (M : BimodCatB C D) : Pr.{u, u, u + 1} k :=
  letI := M.isLocallyPresentable
  ⟨M.carrier⟩

instance instLeftActionBimodToPr (M : BimodCatB C D) :
    MonoidalLeftAction (toPr C).carrier (bimodToPr M) :=
  M.leftAction

instance instRightActionBimodToPr (M : BimodCatB C D) :
    MonoidalRightAction (toPr D).carrier (bimodToPr M) :=
  M.rightAction

instance instBimoduleCategoryToPr (M : BimodCatB C D) :
    CategoryTheory.Pr.BimoduleCategory (toPr C) (toPr D) (bimodToPr M) where
  toBimoduleAction := bimoduleActionOfBimoduleCategory C.carrier D.carrier M.carrier
  isBilinearCocontinuous_leftAction :=
    isBilinearCocontinuous_of_isCocontinuousBilinear (C := toPr C)
      (D := bimodToPr M) (E := bimodToPr M) _ M.leftAction_bilinear
  isBilinearCocontinuous_rightAction :=
    isBilinearCocontinuous_of_isCocontinuousBilinear (C := bimodToPr M)
      (D := toPr D) (E := bimodToPr M) _
      ⟨M.rightAction_bilinear.2, M.rightAction_bilinear.1⟩

end PrTensorLemmas
