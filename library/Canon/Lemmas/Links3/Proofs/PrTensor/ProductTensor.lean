/-
The tensor product on a Deligne–Kelly product of tensor categories.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Tensor
import Canon.PrTensor.DeligneKellyTensor

/-!
# The Deligne–Kelly product of two tensor categories

The proofs extend the componentwise tensor product of two tensor categories to the Deligne–Kelly
product of the underlying categories. The result is an official Deligne–Kelly tensor product, and
the official ones are, up to the choice of the functor of pure tensors, the tensor categories
equivalent to it.

## Main results

* `Published3.Links.ProductTensor.tensorProduct`: the product as an official one.
* `Published3.Links.ProductTensor.exists_monoidal_equivalence`: two official products are
  monoidally equivalent, compatibly with the pure tensors.
* `Published3.Links.ProductTensor.exists_carrier_eq_iff`: the tensor categories of the official
  products are those monoidally equivalent to the product of the proofs.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Canon.Bridge.PrTensorCells

namespace Published3.Links.ProductTensor

variable {k : Type u} [Field k]

/-- Two official Deligne–Kelly tensor products of the same tensor categories are monoidally
equivalent, compatibly with the pure tensors. -/
theorem exists_monoidal_equivalence {C D : PrTensor.TensCat k}
    (P Q : PrTensor.DeligneKellyTensorProduct C D) :
    ∃ (F : P.carrier.carrier ⥤ Q.carrier.carrier) (_ : F.Monoidal)
      (i : P.pureTensor ⋙ F ≅ Q.pureTensor),
      F.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k F ∧ NatTrans.IsMonoidal i.hom := by
  have hP := BraidedDualizability.isDeligneKellyProduct_iff.1 P.isDeligneKellyProduct
  have hQ := BraidedDualizability.isDeligneKellyProduct_iff.1 Q.isDeligneKellyProduct
  have := P.carrier.isPrTensor.locallyPresentable
  have := Q.carrier.isPrTensor.locallyPresentable
  obtain ⟨F, hF, ⟨i⟩⟩ := hP.exists_functor_pairs Q.pureTensor hQ.isCocontinuousBilinear
  obtain ⟨G, hG, ⟨j⟩⟩ := hQ.exists_functor_pairs P.pureTensor hP.isCocontinuousBilinear
  obtain ⟨η, -⟩ := hP.exists_natIso_pairs (G := 𝟭 _) (G' := F ⋙ G)
    ⟨inferInstance, inferInstance, inferInstance⟩ (hF.comp hG)
    (j.symm ≪≫ Functor.isoWhiskerRight i.symm G)
  obtain ⟨ε, -⟩ := hQ.exists_natIso_pairs (G := G ⋙ F) (G' := 𝟭 _) (hG.comp hF)
    ⟨inferInstance, inferInstance, inferInstance⟩ (Functor.isoWhiskerRight j F ≪≫ i)
  obtain ⟨m, hm⟩ := PrTensorLemmas.exists_monoidal_isMonoidal k P.pureTensor Q.pureTensor
    P.isDeligneKellyProduct P.carrier.isPrTensor Q.carrier.isPrTensor
    (BraidedDualizability.isCocontinuousLinear_iff.2 hF) i
  exact ⟨F, m, i, (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor,
    BraidedDualizability.isCocontinuousLinear_iff.2 hF, hm⟩

/-- A tensor category monoidally equivalent to that of an official Deligne–Kelly tensor product is
that of another one. -/
theorem exists_carrier_eq_of_equivalence {C D : PrTensor.TensCat k}
    (P : PrTensor.DeligneKellyTensorProduct C D) (E : PrTensor.TensCat k)
    (F : P.carrier.carrier ⥤ E.carrier) (_ : F.IsEquivalence) (_ : F.Monoidal)
    (hF : PrTensor.IsCocontinuousLinear k F) :
    ∃ Q : PrTensor.DeligneKellyTensorProduct C D, Q.carrier = E := by
  have := E.isPrTensor.locallyPresentable
  have : F.asEquivalence.functor.Additive := hF.1
  have : F.asEquivalence.functor.Linear k := hF.2.1
  exact ⟨{ carrier := E
           pureTensor := P.pureTensor ⋙ F
           isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_comp_equivalence k
            P.isDeligneKellyProduct F.asEquivalence }, rfl⟩

variable {C D : Canon.TensorCat.{u, u, u + 1} k}
  {P : Canon.PresentableLinearCategory.{u, u, u + 1} k} {box : C.carrier × D.carrier ⥤ P.carrier}
  (h : Canon.IsDeligneKellyProduct k (Functor.curry.obj box))

/-- The Deligne–Kelly product of two tensor categories, with the tensor product extended from pure
tensors, is an official one. -/
def tensorProduct : PrTensor.DeligneKellyTensorProduct (tensBack C) (tensBack D) where
  carrier := tensBack h.tensorCat
  pureTensor := box
  monoidal := h.tensorCatProduct.monoidal
  isDeligneKellyProduct := BraidedDualizability.isDeligneKellyProduct_iff.2 h

/-- The tensor categories of the official Deligne–Kelly tensor products are those monoidally
equivalent to the product of the proofs. -/
theorem exists_carrier_eq_iff (E : PrTensor.TensCat k) :
    (∃ Q : PrTensor.DeligneKellyTensorProduct (tensBack C) (tensBack D), Q.carrier = E) ↔
      ∃ F : h.tensorCat.carrier ⥤ E.carrier,
        F.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k F ∧ Nonempty F.Monoidal := by
  constructor
  · rintro ⟨Q, rfl⟩
    obtain ⟨F, m, -, he, hF, -⟩ := exists_monoidal_equivalence (tensorProduct h) Q
    exact ⟨F, he, hF, ⟨m⟩⟩
  · rintro ⟨F, he, hF, ⟨m⟩⟩
    exact exists_carrier_eq_of_equivalence (tensorProduct h) E F he m hF

end Published3.Links.ProductTensor
