/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Canon.Lemmas.TensorCat.Picard.SelfTransport

/-!
# The product of two module categories

Two finite semisimple module categories over a braided fusion category in characteristic zero have a
relative tensor product, which is unique up to equivalence of module categories.

## Main results

* `TensorCat.SemisimpleModuleCat.exists_nonempty_product_iff`
-/

universe w

open CategoryTheory

namespace TensorCat.SemisimpleModuleCat

/-- **The product of two module categories** over a braided fusion category exists, and the module
categories that are presented as the product are those that are equivalent to it. -/
theorem exists_nonempty_product_iff {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier] [IsFusion k C.carrier]
    (M N : SemisimpleModuleCat k C) : ∃ P : SemisimpleModuleCat k C,
      ∀ Q : SemisimpleModuleCat k C, Nonempty (Product M N Q) ↔ P.IsEquivalent Q := by
  obtain ⟨P, ⟨c⟩⟩ := exists_product M N
  refine ⟨P, fun Q => ⟨fun ⟨d⟩ => ?_, nonempty_product_of_isEquivalent c⟩⟩
  exact (FurtherTheory.PicardClosure.bimodClassOf_eq_iff P Q).1
    ((FurtherTheory.PicardClosure.bimodClassOf_product c).trans
      (FurtherTheory.PicardClosure.bimodClassOf_product d).symm)

end TensorCat.SemisimpleModuleCat
