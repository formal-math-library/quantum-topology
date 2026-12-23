import Canon.Lemmas.SatakeTheory.Tori.Fibres.GerbeProduct

/-!
# Half-twisted D-modules on a product

The product of the gerbe of square roots of a line with a prestack is the gerbe of square roots of
the inverse image of the line.  So the D-modules on the product of the base with the prestack that
are half-twisted along the first factor are those half-twisted by the inverse image of the line.

## Main results

* `SatakeTheory.Tori.halfTwistedProdTo` and `SatakeTheory.Tori.toHalfTwistedProd`: the comparison.
* `SatakeTheory.Tori.isIso_halfTwistedProdTo`: it is an isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- Sheaves half-twisted along the first factor pull back to half-twisted sheaves for the inverse
image of the line. -/
def halfTwistedProdTo :
    (halfTwistedProd L T : SSet.{u + 1}) ⟶ (halfTwisted (prodLine L T) : SSet.{u + 1}) :=
  Subcomplex.lift ((halfTwistedProd L T).ι ≫ dmodPullback (gerbeToProd L T))
    (range_dmodPullback_negatedSheaves_le (gerbeToProd L T) fun _ he =>
      automorphismLoops_image (gerbeToProd L T) (fun _ => rfl) he)

/-- Half-twisted sheaves for the inverse image of the line pull back to sheaves half-twisted along
the first factor. -/
def toHalfTwistedProd :
    (halfTwisted (prodLine L T) : SSet.{u + 1}) ⟶ (halfTwistedProd L T : SSet.{u + 1}) :=
  Subcomplex.lift ((halfTwisted (prodLine L T)).ι ≫ dmodPullback (prodToGerbe L T))
    (range_dmodPullback_negatedSheaves_le (prodToGerbe L T) fun _ he =>
      automorphismLoops_image (prodToGerbe L T) (fun _ => rfl) he)

/-- Pullback of D-modules along the identity. -/
theorem dmodPullback_id (X : ClassicalPrestack k) :
    dmodPullback (BasedFunctor.id X.toBasedCategory) = 𝟙 _ :=
  (congrArg Prestack.underlyingPullback
    (show deRhamMap (BasedFunctor.id X.toBasedCategory) = 𝟙 _ from rfl)).trans
      (Prestack.underlyingPullback_id _)

/-- Pullbacks of D-modules along maps that compose to the identity compose to the identity. -/
theorem dmodPullback_comp_eq_id {X Y : ClassicalPrestack k}
    {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {g : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (h : f.comp g = BasedFunctor.id _) : dmodPullback g ≫ dmodPullback f = 𝟙 _ :=
  (Prestack.underlyingPullback_comp _ _).symm.trans
    ((congrArg dmodPullback h).trans (dmodPullback_id _))

theorem halfTwistedProdTo_ι : halfTwistedProdTo L T ≫ (halfTwisted (prodLine L T)).ι =
    (halfTwistedProd L T).ι ≫ dmodPullback (gerbeToProd L T) :=
  Subcomplex.lift_ι _ _

theorem toHalfTwistedProd_ι : toHalfTwistedProd L T ≫ (halfTwistedProd L T).ι =
    (halfTwisted (prodLine L T)).ι ≫ dmodPullback (prodToGerbe L T) :=
  Subcomplex.lift_ι _ _

/-- **The half-twisted D-modules on a product** are those half-twisted by the inverse image of the
line. -/
theorem isIso_halfTwistedProdTo : IsIso (halfTwistedProdTo L T) := by
  have h₁ : dmodPullback (gerbeToProd L T) ≫ dmodPullback (prodToGerbe L T) = 𝟙 _ :=
    dmodPullback_comp_eq_id rfl
  have h₂ : dmodPullback (prodToGerbe L T) ≫ dmodPullback (gerbeToProd L T) = 𝟙 _ :=
    dmodPullback_comp_eq_id rfl
  refine ⟨toHalfTwistedProd L T, ?_, ?_⟩
  · rw [← cancel_mono (halfTwistedProd L T).ι, Category.assoc, toHalfTwistedProd_ι,
      reassoc_of% halfTwistedProdTo_ι, h₁, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (halfTwisted (prodLine L T)).ι, Category.assoc, halfTwistedProdTo_ι,
      reassoc_of% toHalfTwistedProd_ι, h₂, Category.comp_id, Category.id_comp]

end SatakeTheory.Tori
