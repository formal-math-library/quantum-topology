import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# The de Rham prestack of points with a tuple

The de Rham prestack of the product of a prestack `B` with the tuples of points of a curve is the
product of the de Rham prestacks.

## Main definitions and results

* `SatakeTheory.Tori.tuplePart`, `SatakeTheory.Tori.bundlePart`: the projections.
* `SatakeTheory.Tori.isIso_lift_bundlePart`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (B : ClassicalPrestack k)
  (ι : Type u)

variable {X} in
/-- The tuple of a point with a tuple. -/
def tuplePart : (B.prod (pointsStack X ι)).deRham ⟶ tuplesDeRham X ι :=
  ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _) ≫ stackTuples X ι

/-- The point of `B` of a point with a tuple. -/
def bundlePart : (B.prod (pointsStack X ι)).deRham ⟶ B.deRham :=
  ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _)

/-- `(B × X^ι)_dR` is the product of the de Rham prestacks. -/
theorem isIso_lift_bundlePart : IsIso (prod.lift (bundlePart X B ι) (tuplePart B ι)) := by
  have := isIso_deRhamProdComparison B (pointsStack X ι)
  have := isIso_stackTuples X ι
  have e : prod.lift (bundlePart X B ι) (tuplePart B ι) =
      deRhamProdComparison B (pointsStack X ι) ≫ prod.map (𝟙 _) (stackTuples X ι) := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc, prod.map_fst, Category.comp_id, deRhamProdComparison_fst]
      rfl
    · rw [prod.lift_snd, Category.assoc, prod.map_snd, deRhamProdComparison_snd_assoc]
      rfl
  have : IsIso (prod.map (𝟙 B.deRham) (stackTuples X ι)) := by
    refine ⟨prod.map (𝟙 _) (inv (stackTuples X ι)), ?_, ?_⟩
    · rw [prod.map_id_comp, IsIso.hom_inv_id, prod.map_id_id]
    · rw [prod.map_id_comp, IsIso.inv_hom_id, prod.map_id_id]
  rw [e]
  infer_instance

end SatakeTheory.Tori
