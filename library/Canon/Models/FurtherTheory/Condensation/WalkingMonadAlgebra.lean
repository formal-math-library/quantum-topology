import Canon.HigherFusion.Condensation.Completeness
import Canon.HigherFusion.Condensation.Shape.Sanity
import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows
import Canon.Models.FurtherTheory.Condensation.HomotopyMonad

/-!
# The walking 2-condensation monad is a non-unital special Frobenius algebra

The walking condensation monad has the object `X` and the arrows of the walking condensation
between two of its copies.  In the homotopy 2-category the endomorphism `e` of `X` that is the
composite of the two arrows of the condensation has an associative multiplication and a
coassociative comultiplication with the two Frobenius laws and composite the identity of `e`; the
identity of `Y` is a retract of the composite of these arrows in the other order.

## Main results

* `FurtherTheory.Condensation.exists_walkingMonad_algebra`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.Condensation

/-- The walking 2-condensation is a 2-fold Segal space. -/
theorem isNFoldSegal_condensationShape_two : IsNFoldSegal (condensationShape.{u} 2) :=
  (isFreeOn_condensationShapeUnit 2).1.1

/-- **The unpacked walking 2-condensation monad.** Its arrows from `X` to `X` are all those of
the walking condensation, and one of them, a composite through `Y`, carries a multiplication and
a comultiplication that form an associative, coassociative, Frobenius, special algebra. -/
theorem exists_walkingMonad_algebra :
    letI := homotopyTwoCategory (n := 0) (condensationShape.{u} 2)
      isNFoldSegal_condensationShape_two
    ∀ x : (condensationShape.{u} 2).Obj, x = condensationShapeX 2 →
      ∃ (x₀ : (walkingCondensationMonad.{u} 2).Obj) (f : x ⟶ condensationShapeY 2)
        (g : condensationShapeY 2 ⟶ x) (P : Bicategory.CondensationMonad (f ≫ g)),
        objMap (walkingCondensationMonadι 2) x₀ = x ∧
          IsIso (homSpaceMap (n := 1) (walkingCondensationMonadι 2) x₀ x₀) ∧
          Nonempty (Retract (𝟙 (condensationShapeY.{u} 2))
            (g ≫ f)) ∧
          P.comul ≫ Bicategory.whiskerRight P.comul (f ≫ g) ≫
              (Bicategory.associator (f ≫ g) (f ≫ g) (f ≫ g)).hom =
            P.comul ≫ Bicategory.whiskerLeft (f ≫ g) P.comul := by
  rintro x rfl
  obtain ⟨c⟩ := CondensationSanity.map (condensationShapeUnit.{u} 2)
    (CondensationShapeSanity.condenses_condensationShape.{u} 2)
  let x₀ : (walkingCondensationMonad.{u} 2).Obj :=
    ⟨condensationShapeX 2, fun v => mem_componentsSubcomplex_zero.2 (by
      rw [hom_zeroIndex_ext v (𝟙 _), op_id, (condensationShape 2).map_id]
      exact rfl)⟩
  obtain ⟨hr, P, hP⟩ := exists_condensationMonad isNFoldSegal_condensationShape_two
    (x := condensationShapeX.{u} 2) (y := condensationShapeY.{u} 2) c _ _ rfl rfl
  exact ⟨x₀, _, _, P, rfl,
    Condensation.isIso_homSpaceMap_fullSubι (n := 1) _ _ x₀ x₀, hr, hP⟩

end FurtherTheory.Condensation
