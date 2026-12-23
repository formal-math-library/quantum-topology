import Canon.Lemmas.MainEquivalence.Crystals.GluedSchemes
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.IsolatedCovectors

/-!
# Crystals on a scheme at its points

A map from an affine scheme to a scheme is a point of its prestack. The restriction of crystals to
this point is the inverse image along the map.

## Main definition

* `SatakeTheory.CoarseFunctor.Frame.schemePoint`: a map from an affine scheme as a point.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.pointRestriction_schemePoint`: the restriction to the point.
* `SatakeTheory.CoarseFunctor.Joint.chartModule_schemePoint`: the module over the operators.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {W : Over (Spec (CommRingCat.of k))} {C : CommAlgCat.{u} k}
  (i : (algSpec (CommRingCat.of k)).obj (op C) ⟶ W)

namespace Frame

/-- A map from an affine scheme to a scheme, as a point of the prestack of the scheme. -/
abbrev schemePoint : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj W)).obj :=
  (⟨C, i⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements)

instance smooth_schemePoint [hC : Algebra.Smooth k C] : Algebra.Smooth k
    ((ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj W)).p.obj (schemePoint i)) := hC

/-- A map out of the point is the point of the affine scheme under it, composed with the map. -/
theorem sliceToScheme_comp_map :
    sliceToScheme _ (𝟙 (pointSpec (schemePoint i))) ⋙
        CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map i) =
      CategoryOfElements.π ((ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj W)).mapsFrom
        (schemePoint i)) := by
  refine CategoryTheory.Functor.ext (fun z => Sigma.ext rfl (heq_of_eq ?_)) fun z w χ => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp i)).trans z.2.down.2)
  · refine CategoryOfElements.ext _ _ _ ?_
    refine Eq.trans ?_ (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) (val_eqToHom _)
      (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) rfl (val_eqToHom _))))).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map of prestacks of the point is that of the map of schemes. -/
theorem pointFunctor_schemePoint :
    pointFunctor _ (𝟙 (pointSpec (schemePoint i))) =
      ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map i) := by
  have h : (pointFunctor _ (𝟙 (pointSpec (schemePoint i)))).toFunctor =
      (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map i)).toFunctor := by
    change sliceSection _ _ ⋙ _ = CategoryOfElements.map _
    rw [← sliceToScheme_comp_map, ← Functor.assoc, sliceSection_comp]
    rfl
  cases hF : pointFunctor _ (𝟙 (pointSpec (schemePoint i)))
  cases hG : ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map i)
  rw [hF, hG] at h
  subst h
  rfl

/-- **The restriction of crystals to the point** is the inverse image along the map. -/
theorem pointRestriction_schemePoint [CharZero k] : pointRestriction _ (schemePoint i) =
    Prestack.underlyingPullback (schemeDeRhamMap i) :=
  congrArg (fun t => Prestack.underlyingPullback (deRhamMap t)) (pointFunctor_schemePoint i)

end Frame

namespace Joint

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The module over the operators of a crystal on a scheme** at the point is that of the inverse
image of the crystal. -/
theorem chartModule_schemePoint [Algebra.Smooth k C] : chartModule (Frame.schemePoint i) =
    inverse ((Scheme.schemePoints (CommRingCat.of k)).map i) ⋙ (moduleCrystal k C).inv ⋙
      DerivedCategory.homologyFunctor _ 0 :=
  congrArg (fun t => StableHomotopy.map _ (Prestack.isStableCategory_qcoh _) t ⋙
    (moduleCrystal k C).inv ⋙ DerivedCategory.homologyFunctor _ 0)
      (Frame.pointRestriction_schemePoint i)

end Joint

end SatakeTheory.CoarseFunctor

end
