import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Points with a tuple at other labels

A map of labels `ι → κ` takes a point of a prestack `B` with a tuple labelled by `κ` to the point
with the tuple labelled by `ι`.

## Main definitions and results

* `SatakeTheory.Tori.bundleRelabel`: the map.
* `SatakeTheory.Tori.bundleRelabel_bundlePart`, `SatakeTheory.Tori.bundleRelabel_tuplePart`: the point
  of `B` and the tuple.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsTheory LanglandsStatement

namespace SatakeTheory.Tori

/-- Tuples at other labels, in the de Rham prestack of the tuples. -/
theorem pointsStackMap_stackTuples {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {ι κ : Type u} (φ : ι → κ) :
    ClassicalPrestack.deRhamMap (pointsStackMap X φ) ≫ stackTuples X ι =
      stackTuples X κ ≫ tuplesDiagonal X φ := by
  let d := ClassicalPrestack.deRhamMap (pointsStackMap X φ)
  have h : ∀ f g : (pointsStack X κ).deRham ⟶ tuplesDeRham X ι,
      Prestack.Hom.points f ≫ Limits.pullback.snd _ _ =
        Prestack.Hom.points g ≫ Limits.pullback.snd _ _ → f = g := fun f g h =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
      ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm) h))
  refine h _ _ ?_
  have h₁ : Prestack.Hom.points d ≫ Prestack.Hom.points (stackTuples X ι) ≫
      Limits.pullback.snd _ _ = _ := congrArg (_ ≫ ·) (stackTuples_chains X ι)
  have h₂ : Prestack.Hom.points (stackTuples X κ) ≫ Prestack.Hom.points (tuplesDiagonal X φ) ≫
      Limits.pullback.snd _ _ = _ := (congrArg (_ ≫ ·) (elementsOverMap_snd _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (stackTuples_chains X κ)))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  ext d ⟨⟨x, a⟩, h⟩
  rfl

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (B : ClassicalPrestack k)
  {ι κ : Type u} (φ : ι → κ)

/-- A point with a tuple, with the tuple at other labels. -/
def bundleRelabel : (B.prod (pointsStack X κ)).toBasedCategory ⥤ᵇ
    (B.prod (pointsStack X ι)).toBasedCategory :=
  ClassicalPrestack.prodLift (ClassicalPrestack.fiberProductFst _ _)
    ((ClassicalPrestack.fiberProductSnd _ _).comp (pointsStackMap X φ))

/-- Its point of `B` is the same. -/
theorem bundleRelabel_bundlePart : ClassicalPrestack.deRhamMap (bundleRelabel (X := X) B φ) ≫
    bundlePart X B ι = bundlePart X B κ :=
  deRhamMap_comp_eq (bundleRelabel B φ) (ClassicalPrestack.fiberProductFst _ _)

/-- Its tuple is that at the other labels. -/
theorem bundleRelabel_tuplePart : ClassicalPrestack.deRhamMap (bundleRelabel (X := X) B φ) ≫
    tuplePart B ι = tuplePart B κ ≫ tuplesDiagonal X φ := by
  have e₁ := deRhamMap_comp_eq (bundleRelabel (X := X) B φ) (ClassicalPrestack.fiberProductSnd _ _)
  have e₂ := deRhamMap_comp_eq (W := B.prod (pointsStack X κ))
    (ClassicalPrestack.fiberProductSnd _ _) (pointsStackMap X φ)
  rw [tuplePart, tuplePart, ← Category.assoc, e₁, Category.assoc, ← pointsStackMap_stackTuples,
    ← Category.assoc, e₂]
  rfl

end SatakeTheory.Tori
