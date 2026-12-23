import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements

/-!
# De Rham prestacks of products

A prestack in groupoids that is the product of two others has the product of their de Rham prestacks
as its own.

## Main results

* `SatakeTheory.IsPointEquivalence.isPointwiseEquivalence_lift`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsTheory
open DerivedGeometry.ClassicalPrestack (prodLift)
open LanglandsTheory.Hecke (deRhamMap_comp)

namespace SatakeTheory

variable {k : Type u} [Field k] {W X Y : ClassicalPrestack k}
  {F : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- **The de Rham prestack of a product** is the product of those of its factors. -/
theorem IsPointEquivalence.isPointwiseEquivalence_lift (h : IsPointEquivalence (prodLift F G)) :
    IsPointwiseEquivalence (prod.lift (ClassicalPrestack.deRhamMap F)
      (ClassicalPrestack.deRhamMap G)) := by
  have := isIso_deRhamProdComparison X Y
  have e : prod.lift (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G) =
      ClassicalPrestack.deRhamMap (prodLift F G) ≫ deRhamProdComparison X Y := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, deRhamProdComparison_fst, ← deRhamMap_comp]; rfl)
    (by rw [Category.assoc, prod.lift_snd, deRhamProdComparison_snd, ← deRhamMap_comp]; rfl)
  exact e ▸ h.isPointwiseEquivalence.comp (isPointwiseEquivalence_of_isIso _)

end SatakeTheory
