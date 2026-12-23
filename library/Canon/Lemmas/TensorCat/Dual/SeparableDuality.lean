/-
The dual of a separable tensor category, inside the separable tensor categories.
-/
import Canon.Lemmas.TensorCat.Dual.Assembly
import Canon.Lemmas.TensorCat.TCSep.ProductSeparable

/-!
# A separable tensor category has a separable dual

* `TensorCat.FinTensorCat.exists_duality_of_isSeparable`: a separable tensor category `C` has
  a dual `D` in the 3-category of finite tensor categories such that `D` and the two products
  of `C` and `D` on which the evaluation and the coevaluation act are separable, and the
  evaluation and the coevaluation are semisimple.

The dual is the monoidal opposite `Cᵐᵒᵖ`, and the evaluation and the coevaluation are the
category `C` itself, acted on by `C ⊠ Cᵐᵒᵖ` and by `Cᵐᵒᵖ ⊠ C`; the two zigzag composites are
identity bimodule categories (`TensorCat.FinTensorCat.nonempty_composite_zigzag`,
`TensorCat.FinTensorCat.nonempty_composite_zigzagMirror`). The monoidal opposite of a
separable tensor category is separable (`TensorCat.FinTensorCat.isSeparable_mop`), and so is
a product of two separable tensor categories (`TensorCat.FinTensorCat.Product.isSeparable`).
-/

namespace TensorCat

open CategoryTheory

universe w

namespace FinTensorCat

variable {k : Type w} [Field k]

/-- A separable tensor category `C` has a dual in the 3-category of finite tensor categories
all of whose data are separable: the dual `D`, the product of `C` and `D` on which the
evaluation acts and the product of `D` and `C` on which the coevaluation acts are separable
tensor categories, and the evaluation and the coevaluation are semisimple bimodule
categories. The dual is the monoidal opposite of `C`. -/
theorem exists_duality_of_isSeparable (C : FinTensorCat.{w, w, w + 1} k)
    (hC : IsSeparable k C.carrier) :
    ∃ (D : FinTensorCat.{w, w, w + 1} k) (d : Duality C D), IsSeparable k D.carrier ∧
      IsSeparable k d.prod.carrier ∧ IsSeparable k d.prod'.carrier ∧
        IsSemisimple d.ev.carrier ∧ IsSemisimple d.coev.carrier := by
  have : PerfectField k := hC.1
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hD : IsSeparable k C.mop.carrier := C.isSeparable_mop hC
  have hDs : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  have hV : IsSemisimple (vect k).carrier := fgModuleCat_isSemisimple
  obtain ⟨E, ⟨P⟩⟩ := exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product_of_isSemisimple C.mop C
  have hE : IsSemisimple E.carrier := P.isSemisimple
  have hE' : IsSemisimple E'.carrier := P'.isSemisimple
  -- the first zigzag
  obtain ⟨W, ⟨T⟩⟩ := exists_product_of_isSemisimple C E'
  obtain ⟨T', hT⟩ := Product.exists_isAssociative P P' T
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
  obtain ⟨I, ⟨eI⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C) P'.coevaluation U T
  obtain ⟨J, ⟨eJ⟩⟩ :=
    FinBimodCat.exists_externalProduct P.evaluation (FinBimodCat.regular C) T' U'
  have hZ := nonempty_composite_zigzag hT hU hU' eI eJ
  -- the second zigzag
  obtain ⟨W₂, ⟨S⟩⟩ := exists_product_of_isSemisimple C.mop E
  obtain ⟨S', hS⟩ := Product.exists_isAssociative P' P S
  obtain ⟨V, hV₁⟩ := C.mop.exists_product_isRightUnit
  obtain ⟨V', hV₁'⟩ := C.mop.exists_product_isLeftUnit
  obtain ⟨I₂, ⟨eI₂⟩⟩ :=
    FinBimodCat.exists_externalProduct P'.coevaluation (FinBimodCat.regular C.mop) V' S'
  obtain ⟨J₂, ⟨eJ₂⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C.mop) P.evaluation S V
  have hZ₂ := nonempty_composite_zigzagMirror hS hV₁ hV₁' eI₂ eJ₂
  exact ⟨C.mop,
    { prod := E
      prodPresentation := P
      prod' := E'
      prodPresentation' := P'
      ev := P.evaluation
      coev := P'.coevaluation
      zigzag := ⟨W, T, T', U, U', I, J, FinBimodCat.regular C, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩,
        hZ, ⟨Bicategory.Equivalence.id _⟩⟩
      zigzag' := ⟨W₂, S, S', V, V', I₂, J₂, FinBimodCat.regular C.mop, hS, hV₁, hV₁',
        ⟨eI₂⟩, ⟨eJ₂⟩, hZ₂, ⟨Bicategory.Equivalence.id _⟩⟩ },
    hD, P.isSeparable hC hD, P'.isSeparable hD hC, hCs, hCs⟩

end FinTensorCat

end TensorCat
