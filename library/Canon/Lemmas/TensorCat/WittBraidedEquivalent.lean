/-
Braided equivalent braided fusion categories are Witt equivalent.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.Witt

/-!
# Braided equivalence implies Witt equivalence

Over an algebraically closed field, two braided fusion categories `C` and `D` that are braided
equivalent are Witt equivalent. The constructed Deligne product `D ⊠ Z(D)` of `D` with its own
Drinfeld centre is a product of `D` with a centre, and, along the equivalence `C ⥤ D`, a
product of `C` with the same centre; so the two products asked for by Witt equivalence can be
taken to be the same category. No hypothesis on the Müger centres is needed.

* `TensorCat.IsBraidedEquivalent.isWittEquivalent`: the statement, for categories whose objects
  are in the universe above that of the morphisms.
-/

universe w v

open CategoryTheory MonoidalCategory

namespace TensorCat

attribute [local instance] matCompletionLinear

open DeligneProduct

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- **Braided equivalent braided fusion categories are Witt equivalent.** Over an algebraically
closed field, let `C` and `D` be braided fusion categories that are braided equivalent. The
constructed Deligne product of `D` with its own Drinfeld centre is a product of `D` with a
centre, and a product of `C` with the same centre along the equivalence; so `C` and `D` are
Witt equivalent. -/
theorem IsBraidedEquivalent.isWittEquivalent [IsFusion k C] [IsFusion k D]
    (h : IsBraidedEquivalent k C D) : IsWittEquivalent k C D := by
  obtain ⟨F, hB, hF, hE⟩ := h
  have := hF.1
  have := hF.2.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hT := isDeligneProduct_box k D (DrinfeldCenter D)
  have hb := isProdBraided_box k D (DrinfeldCenter D)
  have hML : MonoidalLinear k (DeligneProduct k D (DrinfeldCenter D)) := hT.monoidalLinear
  refine ⟨inferInstance, inferInstance,
    DeligneProduct k D (DrinfeldCenter D), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hML, inferInstance,
    DeligneProduct k D (DrinfeldCenter D), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hML, inferInstance, ?_, ?_, IsBraidedEquivalent.refl k _⟩
  · exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, DrinfeldCenter.isInherited k D,
      F.prod (𝟭 (DrinfeldCenter D)) ⋙ box k D (DrinfeldCenter D), inferInstance,
      hT.prod_comp k F (𝟭 (DrinfeldCenter D)),
      prod_braided_comp_braiding F (𝟭 (DrinfeldCenter D)) _ hb⟩
  · exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, DrinfeldCenter.isInherited k D,
      box k D (DrinfeldCenter D), inferInstance, hT, hb⟩

end TensorCat
