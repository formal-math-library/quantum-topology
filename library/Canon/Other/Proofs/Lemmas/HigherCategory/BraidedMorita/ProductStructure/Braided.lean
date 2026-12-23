import Canon.Other.Proofs.Lemmas.Category.Braided.ProdBraided
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Braiding
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Tensor

/-!
# The braiding on a Deligne–Kelly product of braided tensor categories

A Deligne–Kelly product of the underlying categories of two braided tensor categories is a
product of braided tensor categories: it carries a braiding to which the pair of braidings goes.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {P : PresentableLinearCategory.{w, v, u} k} {box : A.carrier × B.carrier ⥤ P.carrier}

/-- The braiding of pairs extends to the product. -/
theorem IsDeligneKellyProduct.exists_braidedTensorCatProduct
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    ∃ Q : BraidedTensorCat.{w, v, u} k, Q.toPresentableLinearCategory = P ∧
      Nonempty (BraidedTensorCatProduct A B Q) := by
  let := prodBraidedCategory (C₁ := A.carrier) (C₂ := B.carrier)
  let := h.tensorExtension.monoidalCategory h.isTensorBase h.tensorExtension.respects_none
  let := h.tensorExtension.monoidalFunctor h.isTensorBase h.tensorExtension.respects_none
  obtain ⟨β, hβ⟩ := exists_braidedCategory (b := box) h.isTensorBase
    (fun X ↦ h.tensorCat.isCocontinuousLinear_tensorLeft X)
    fun X ↦ h.tensorCat.isCocontinuousLinear_tensorRight X
  exact ⟨{ toTensorCat := h.tensorCat, braided := β }, rfl,
    ⟨{ toTensorCatProduct := h.tensorCatProduct
       map_braiding := hβ }⟩⟩

end Canon
