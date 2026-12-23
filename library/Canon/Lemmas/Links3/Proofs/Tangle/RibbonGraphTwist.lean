import Canon.Lemmas.Links3.Proofs.Tangle.NestedArcs
import Canon.Lemmas.Links3.Proofs.Tangle.RibbonGraphBraiding
import Canon.Published3.Tangle.RibbonGraphTwist

/-!
# The twist of the category of coloured ribbon graphs

The proofs twist a row of ends in the category of sliced diagrams by a loop of the whole bundle of
strands.  The official twist is a curl of another form.  The comparison of the two categories takes
the first to the second, because both are inverse to the Drinfeld morphism.

## Main results

* `Published3.Links.RibbonGraphCat.map_drinfeldMorphism`: the Drinfeld morphisms correspond.
* `Published3.Links.RibbonGraphCat.mapIso_twistIso`, `map_twistHom`: the twists correspond.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace Published3.Links.RibbonGraphCat

open Canon.SlicedTangle (DiagramCategory)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The comparison respects the coevaluations, nested cups. -/
theorem map_coevaluation (X : DiagramCategory κ Coupon) :
    comparison.map (η_ X Xᘁ) = η_ (comparison.obj X) (comparison.obj X)ᘁ :=
  RibbonGraphCat.homMk_eq_of_word (map_simpleEquiv_cupsWord X.ends)

/-- The comparison respects the evaluations, nested caps. -/
theorem map_evaluation (X : DiagramCategory κ Coupon) :
    comparison.map (ε_ X Xᘁ) = ε_ (comparison.obj X) (comparison.obj X)ᘁ :=
  RibbonGraphCat.homMk_eq_of_word ((map_simpleEquiv_capsWord _).trans
    (congrArg _ (dualEnds_dualEnds X.ends)))

/-- The comparison respects juxtaposition with vertical strands on the left. -/
theorem map_whiskerLeft (X : DiagramCategory κ Coupon) {Y Z : DiagramCategory κ Coupon}
    (f : Y ⟶ Z) : comparison.map (X ◁ f) = comparison.obj X ◁ comparison.map f :=
  (Functor.Monoidal.map_whiskerLeft comparison X f).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The comparison respects juxtaposition with vertical strands on the right. -/
theorem map_whiskerRight {Y Z : DiagramCategory κ Coupon} (f : Y ⟶ Z)
    (X : DiagramCategory κ Coupon) : comparison.map (f ▷ X) = comparison.map f ▷ comparison.obj X :=
  (Functor.Monoidal.map_whiskerRight comparison f X).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- **The Drinfeld morphisms** of the proofs are the official ones. -/
theorem map_drinfeldMorphism (X : DiagramCategory κ Coupon) :
    comparison.map (Canon.drinfeldMorphism X) = TensorCat.drinfeldMorphism (comparison.obj X) := by
  have h₁ : comparison.map (ρ_ X).inv = (ρ_ (comparison.obj X)).inv := by
    rw [DiagramCategory.rightUnitor_inv_eq, comparison_map_eqToHom]
    rfl
  have h₂ := (map_whiskerLeft X (η_ Xᘁ (Xᘁ)ᘁ)).trans
    (congrArg (comparison.obj X ◁ ·) (map_coevaluation Xᘁ))
  have h₃ : comparison.map (α_ X Xᘁ (Xᘁ)ᘁ).inv =
      (α_ (comparison.obj X) (comparison.obj X)ᘁ ((comparison.obj X)ᘁ)ᘁ).inv := by
    rw [DiagramCategory.associator_inv_eq, comparison_map_eqToHom]
    rfl
  have h₄ := (map_whiskerRight (β_ X Xᘁ).hom (Xᘁ)ᘁ).trans
    (congrArg (· ▷ comparison.obj (Xᘁ)ᘁ) (congrArg Iso.hom (mapIso_braiding X Xᘁ)))
  have h₅ := (map_whiskerRight (ε_ X Xᘁ) (Xᘁ)ᘁ).trans
    (congrArg (· ▷ comparison.obj (Xᘁ)ᘁ) (map_evaluation X))
  have h₆ : comparison.map (λ_ (Xᘁ)ᘁ).hom = (λ_ ((comparison.obj X)ᘁ)ᘁ).hom := by
    rw [DiagramCategory.leftUnitor_hom_eq, comparison_map_eqToHom]
    rfl
  simp only [Canon.drinfeldMorphism, Functor.map_comp]
  exact congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) h₂ (congrArg₂ (· ≫ ·) h₃ (congrArg₂ (· ≫ ·) h₄
    (congrArg₂ (· ≫ ·) h₅ h₆))))

/-- **The twist as an isomorphism** is the official one. -/
theorem mapIso_twistIso (X : DiagramCategory κ Coupon) :
    comparison.mapIso (DiagramCategory.twistIso X) =
      RibbonGraphCat.twistIso (comparison.obj X) := by
  refine Iso.ext_inv ((comparison.map_comp _ _).trans ?_)
  exact congrArg₂ (· ≫ ·) (map_drinfeldMorphism X) (comparison_map_eqToHom _)

/-- **The twist of a row** is the official one. -/
theorem map_twistHom (X : DiagramCategory κ Coupon) :
    comparison.map (DiagramCategory.twistHom X) = RibbonGraphCat.twistHom (comparison.obj X) :=
  congrArg Iso.hom (mapIso_twistIso X)

end Published3.Links.RibbonGraphCat
