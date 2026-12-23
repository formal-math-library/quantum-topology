import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.UniversalSources
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.UnitGeneration

/-!
# Universal arrows tensored with sheaves from an affine base

Let `c : W' ⟶ W` be a map of prestacks over an affine prestack `T` and `v` a universal arrow to
pullback of sheaves along `c`.  Then `v` tensored with the pullback of any sheaf on `T` is universal
again: this holds for the structure sheaf of `T`, which generates.  No other arrow has to be
universal, and pullback along `c` needs no left adjoint.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_whiskerRight_of_affine`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Functor.LaxMonoidal Opposite
  SSet InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral.RankOne InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W' W T : Prestack k}

/-- **Universal arrows tensored with sheaves from an affine base are universal.** -/
theorem isUniversalArrowTo_whiskerRight_of_affine {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) (c : W' ⟶ W) (q : W ⟶ T) {a : ColoursQCoh hm W'}
    {r : ColoursQCoh hm W} {v : a ⟶ (pullbackColourMap hm c).obj r}
    (hv : (pullbackColourMap hm c).IsUniversalArrowTo v) (K : ColoursQCoh hm T) :
    (pullbackColourMap hm c).IsUniversalArrowTo
      (v ▷ (pullbackColourMap hm c).obj ((pullbackColourMap hm q).obj K) ≫
        μ (pullbackColourMap hm c) r ((pullbackColourMap hm q).obj K)) := by
  let L := hoToColours hm T
  let Q := pullbackColourMap hm q
  let C := pullbackColourMap hm c
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm T).commShift
  have : L.IsTriangulated := (chosenColours hm T).isTriangulated
  let τ : Q ⋙ C ⋙ tensorLeft a ⟶ (Q ⋙ tensorLeft r) ⋙ C :=
    { app := fun B => v ▷ C.obj (Q.obj B) ≫ μ C r (Q.obj B)
      naturality := fun A B f => by
        dsimp
        rw [whisker_exchange_assoc, μ_natural_right, Category.assoc] }
  have hJ (J : Type u) : PreservesColimitsOfShape (Discrete J) (Q ⋙ C ⋙ tensorLeft a) ∧
      PreservesColimitsOfShape (Discrete J) (Q ⋙ tensorLeft r) := by
    have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) q J
    have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) c J
    have := Tori.preservesCoproducts_tensorLeft a J
    have := Tori.preservesCoproducts_tensorLeft r J
    exact ⟨inferInstance, inferInstance⟩
  have (J : Type u) := (hJ J).1
  have (J : Type u) := (hJ J).2
  let σ : L ⋙ Q ⋙ C ⋙ tensorLeft a ⟶ (L ⋙ Q ⋙ tensorLeft r) ⋙ C := Functor.whiskerLeft L τ
  have (J : Type u) := isClosedUnderColimitsOfShape_universalSources σ (Discrete J)
  refine isUniversalArrowTo_app_of_iso τ (L.objObjPreimageIso K)
    (isUniversalArrowTo_app_of_iso σ ((shiftFunctorZero _ ℤ).app _)
      (prop_of_structureSheaf hx (universalSources σ) (fun n => ?_) (L.objPreimage K) 0))
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm T)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf T))
  let e : L.obj ((hoObj (structureSheaf T : (QCoh T : SSet.{u + 1}) _⦋0⦌))⟦n⟧) ≅
      (𝟙_ (ColoursQCoh hm T))⟦n⟧ := (L.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso i
  obtain ⟨s⟩ := exists_iso_shift_unit (M := ColoursQCoh hm T) n
  let t : Q.obj ((𝟙_ _)⟦n⟧) ⊗ Q.obj ((𝟙_ _)⟦-n⟧) ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso Q _ _ ≪≫ Q.mapIso s ≪≫ (Functor.Monoidal.εIso Q).symm
  exact isUniversalArrowTo_app_of_iso τ e.symm
    ((Functor.IsUniversalArrowTo.whiskerRight_iff v _).2
      (hv.whiskerLeft_of_invertible (β_ _ _ ≪≫ t) t))

end SatakeTheory.CoarseFunctor
