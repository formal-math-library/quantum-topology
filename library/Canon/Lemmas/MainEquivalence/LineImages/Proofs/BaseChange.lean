import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.MainEquivalence.LineImages.HasDirectImage
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Base change for direct images of sheaves of crystals

A morphism of prestacks in groupoids whose de Rham prestacks are universally left adjointable has
direct images of sheaves of crystals: left adjoints of pullback.  They commute with base change.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsPushforward`: the direct image along a morphism.
* `SatakeTheory.MainEquivalence.exists_iso_isUniversalArrowTo`: base change.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral DerivedGeometry
open DerivedGeometry.Prestack hiding deRham deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap leftFibrations_points_deRhamMap
  isPullback_points_deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y P Q : ClassicalPrestack k}
  {b : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {t : Q.toBasedCategory ⥤ᵇ X.toBasedCategory} {a : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- **The direct image of all sheaves along a morphism**: the left adjoint of pullback. -/
abbrev IsPushforward (b : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (F : sheafColours X.deRham ⥤ sheafColours Y.deRham) : Prop :=
  (⊤ : ObjectProperty (sheafColours X.deRham)).HasDirectImage (𝟭 _)
    (colourPullback (deRhamMap b)) F

/-- Universally left adjointable morphisms have direct images. -/
theorem exists_isPushforward (hb : IsUniversallyLeftAdjointable (deRhamMap b)) :
    ∃ F, IsPushforward b F := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hb
  let adj := Adjunction.ofIsRightAdjoint (colourPullback (deRhamMap b))
  exact ⟨_, Functor.whiskerLeft (⊤ : ObjectProperty _).ι adj.unit, fun _ =>
    adj.isUniversalArrowTo_unit _⟩

/-- Pullback of sheaves along a composite. -/
theorem colourPullback_deRhamMap_comp (t : Q.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (b : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : colourPullback (deRhamMap (t.comp b)) =
      colourPullback (deRhamMap b) ⋙ colourPullback (deRhamMap t) :=
  (congrArg colourPullback (LanglandsTheory.deRhamMap_comp_eq t b)).symm.trans
    (colourPullback_comp rfl)

variable (w : t.comp b = a.comp s)

include w

omit [CharZero k] in
/-- Squares of de Rham prestacks. -/
private theorem deRhamMap_square : deRhamMap t ≫ deRhamMap b = deRhamMap a ≫ deRhamMap s :=
  (LanglandsTheory.deRhamMap_comp_eq t b).trans
    ((congrArg deRhamMap w).trans (LanglandsTheory.deRhamMap_comp_eq a s).symm)

/-- Pullbacks of sheaves along the sides of a commutative square. -/
theorem nonempty_colourPullback_square :
    Nonempty (colourPullback (deRhamMap b) ⋙ colourPullback (deRhamMap t) ≅
      colourPullback (deRhamMap s) ⋙ colourPullback (deRhamMap a)) :=
  let ⟨e, _⟩ := exists_colourPullback_square (deRhamMap_square w)
  ⟨e⟩

variable (hb : IsUniversallyLeftAdjointable (deRhamMap b)) (hb' : SSet.leftFibrations (pointsMap b))
  (sq : IsPullback (pointsMap t) (pointsMap a) (pointsMap b) (pointsMap s))

include hb hb' sq

/-- Base changes of universally left adjointable morphisms. -/
theorem isUniversallyLeftAdjointable_baseChange :
    IsUniversallyLeftAdjointable (deRhamMap a) ∧ SSet.leftFibrations (pointsMap a) :=
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  ⟨hb.of_isPullback (leftFibrations_points_deRhamMap b hb')
    (isPullback_points_deRhamMap sq (deRhamMap_square w)),
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hb'⟩

/-- **Direct images of sheaves commute with base change.** -/
theorem exists_iso_isUniversalArrowTo :
    ∃ e : colourPullback (deRhamMap b) ⋙ colourPullback (deRhamMap t) ≅
        colourPullback (deRhamMap s) ⋙ colourPullback (deRhamMap a),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap b)).obj N),
        (colourPullback (deRhamMap b)).IsUniversalArrowTo u →
          (colourPullback (deRhamMap a)).IsUniversalArrowTo
            ((colourPullback (deRhamMap t)).map u ≫ e.hom.app N) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (deRhamMap_square w)
  exact ⟨e, fun u hu => isUniversalArrowTo_colourPullback_push (deRhamMap_square w) (fun ζ hζ =>
    (hb.isLeftAdjointableAt_field (𝟙 Y.deRham)).isKeptUniversal_of_isPullback
      (leftFibrations_points_deRhamMap b hb') (isPullback_points_deRhamMap sq (deRhamMap_square w))
        (deRhamMap_square w) hζ) hu he⟩

end SatakeTheory.MainEquivalence

end
