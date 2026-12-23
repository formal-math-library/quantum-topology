import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Braided

/-!
# Existence of products of tensor categories

Any two tensor categories, and any two braided tensor categories, have a product: a Deligne–Kelly
product of the underlying categories, with the structures of pairs extended to it.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [CommRing k]

/-- Presentable linear categories have a Deligne–Kelly product which is again one. -/
theorem PresentableLinearCategory.exists_deligneKellyProduct
    (C D : PresentableLinearCategory.{w, w, w + 1} k) :
    ∃ (P : PresentableLinearCategory.{w, w, w + 1} k) (box : C.carrier × D.carrier ⥤ P.carrier),
      IsDeligneKellyProduct k (Functor.curry.obj box) := by
  have := C.isLocallyPresentable
  have := D.isLocallyPresentable
  obtain ⟨P, _, _, _, _, B, hB, -⟩ :=
    exists_isDeligneKellyProduct.{w, w + 1, w + 1, w + 1} k C.carrier D.carrier
  exact ⟨{ carrier := P }, Functor.uncurry.obj B,
    hB.of_iso (Functor.currying.unitIso.app B)⟩

/-- Two tensor categories have a product. -/
theorem TensorCat.exists_product (C D : TensorCat.{w, w, w + 1} k) :
    ∃ P : TensorCat.{w, w, w + 1} k, Nonempty (TensorCatProduct C D P) := by
  obtain ⟨P, box, h⟩ :=
    C.toPresentableLinearCategory.exists_deligneKellyProduct D.toPresentableLinearCategory
  exact ⟨h.tensorCat, ⟨h.tensorCatProduct⟩⟩

/-- Two braided tensor categories have a product. -/
theorem BraidedTensorCat.exists_product (A B : BraidedTensorCat.{w, w, w + 1} k) :
    ∃ P : BraidedTensorCat.{w, w, w + 1} k, Nonempty (BraidedTensorCatProduct A B P) := by
  obtain ⟨P, box, h⟩ :=
    A.toPresentableLinearCategory.exists_deligneKellyProduct B.toPresentableLinearCategory
  obtain ⟨Q, -, hQ⟩ := h.exists_braidedTensorCatProduct
  exact ⟨Q, hQ⟩

end Canon
