import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ClassPowers
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointShifts

/-!
# Powers of a class of degree two on a square of prestacks

A class of degree two over the point, seen in the monoidal homotopy category of sheaves, has powers.
If pullback from the point to `Y` has a left adjoint compatible with base change, and a power of
the sum of the two pullbacks of a class to `Y × Y` vanishes together with that of the class, then
so does the power before.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `SatakeTheory.Tori.classPower_colourClass_eq_zero_of_add`: the vanishing.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral LanglandsSpectral.RankOne
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.Tori

/-- Identifications of objects around a map and its image may be moved. -/
theorem comp_eqToHom_eq {A B : Type*} [Category* A] [Category* B] (E : A ⥤ B) {U V V' N : A}
    {T T' O R O₁ O₂ : B} {u : O ⟶ E.obj U} {h₁ : U = V} {g : V ⟶ N} {m : E.obj U ⟶ R}
    {h₂ : E.obj U = E.obj V} {h₂' : E.obj N = R} (hm : m = eqToHom h₂ ≫ E.map g ≫ eqToHom h₂')
    {h₃ : R = T} {h₅ : N = V'} {h₆ : E.obj V' = T'} {z : O ⟶ T}
    (hz : z = u ≫ m ≫ eqToHom h₃) {ι : O ⟶ O₁} {m' : O₁ ⟶ O₂} {i : O₂ ⟶ T} (hz' : z = ι ≫ m' ≫ i)
    {j : T ⟶ T'} (hj : ∃ h₄, j = eqToHom h₄) :
    ι ≫ m' ≫ i ≫ j = (u ≫ E.map (eqToHom h₁)) ≫ E.map (g ≫ eqToHom h₅) ≫ eqToHom h₆ := by
  obtain ⟨h₄, hj⟩ := hj
  subst h₁ hm h₄ hj h₅
  rw [← Category.assoc m', ← Category.assoc ι, ← hz', hz]
  simp

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {W Y : Prestack k}
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- Pullback commutes with the passage to monoidal homotopy categories. -/
def hoToColoursSquare (f : W ⟶ Y) :
    hoPullback f ⋙ hoToColours hm W ≅ hoToColours hm Y ⋙ pullbackColourMap hm f :=
  NatIso.ofComponents (fun M => eqToIso (hoToColours_obj_hoPullback hm f M).symm) fun {M N} g => by
    have h := map_hoToColours_map hm f g
    dsimp only [Functor.comp_map, eqToIso.hom]
    rw [h]
    simp

/-- Universal arrows for pullback in the monoidal homotopy category. -/
theorem isUniversalArrowTo_hoToColours {f : W ⟶ Y} {M : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    {N : hoFunctor.obj (QCoh Y : SSet.{u + 1})} {η : M ⟶ (hoPullback f).obj N}
    (h : (hoPullback f).IsUniversalArrowTo η) :
    (pullbackColourMap hm f).IsUniversalArrowTo ((hoToColours hm W).map η ≫
      eqToHom (hoToColours_obj_hoPullback hm f N).symm) := by
  have : (hoToColours hm W).IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  exact (Functor.IsUniversalArrowTo.map_equivalence_iff (hoToColoursSquare hm f) η).2 h

/-- A universal arrow out of the structure sheaf to sheaves from the point. -/
theorem isUniversalArrowTo_colourClass {η : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    (h : (hoPullback (toPoint Y)).IsUniversalArrowTo η) :
    (pullbackColourMap hm (toPoint Y)).IsUniversalArrowTo (colourClass hm η) :=
  (Functor.IsUniversalArrowTo.precomp_iff (colourUnit hm Y).hom _).2
    (isUniversalArrowTo_hoToColours hm h)

/-- Universal arrows that are kept universal along a square stay so in the monoidal homotopy
categories. -/
theorem isUniversalArrowTo_map_colourClass {p q : W ⟶ Y}
    {η : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L}
    (h : (hoPullback q).IsUniversalArrowTo ((hoPullback p).map η ≫
      eqToHom ((hoPullback_obj_base (toPoint_ext (p ≫ toPoint Y) (toPoint W)) L).trans
        (hoPullback_obj_base (toPoint_ext (q ≫ toPoint Y) (toPoint W)) L).symm))) :
    (pullbackColourMap hm q).IsUniversalArrowTo ((pullbackColourMap hm p).map (colourClass hm η) ≫
      (pullbackColourMapOfEq hm (toPoint_ext (p ≫ toPoint Y) (toPoint W))).inv.app _ ≫
        (pullbackColourMapOfEq hm (toPoint_ext (q ≫ toPoint Y) (toPoint W))).hom.app _) := by
  refine (Functor.IsUniversalArrowTo.precomp_iff (ε (pullbackColourMap hm p)) _).1 ?_
  have key : ε (pullbackColourMap hm p) ≫ (pullbackColourMap hm p).map (colourClass hm η) ≫
      (pullbackColourMapOfEq hm (toPoint_ext (p ≫ toPoint Y) (toPoint W))).inv.app _ ≫
        (pullbackColourMapOfEq hm (toPoint_ext (q ≫ toPoint Y) (toPoint W))).hom.app _ =
      ((colourUnit hm W).hom ≫ (hoToColours hm W).map
        (eqToHom (hoPullback_obj_unitSheaf p).symm)) ≫ (hoToColours hm W).map
          ((hoPullback p).map η ≫ eqToHom ((hoPullback_obj_base (toPoint_ext (p ≫ toPoint Y)
            (toPoint W)) L).trans (hoPullback_obj_base (toPoint_ext (q ≫ toPoint Y)
              (toPoint W)) L).symm)) ≫ eqToHom (hoToColours_obj_hoPullback hm q _).symm := by
    exact comp_eqToHom_eq (hoToColours hm W) (map_pointClassPullback hm p η)
      (colourClass_eq hm (RK1.pointClassPullback p η)) (colourClass_pullback hm p η)
      (exists_pullbackColourMapOfEq_app hm _ _)
  rw [key]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (isUniversalArrowTo_hoToColours hm h)

/-- Shifts of the unit of the point pull back to those of the unit. -/
theorem nonempty_colourFromPoint_iso_shift {n : ℤ}
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦n⟧) (Z : Prestack k) :
    Nonempty (colourFromPoint hm Z L ≅ (𝟙_ (ColoursQCoh hm Z))⟦n⟧) := by
  let := (chosenColours hm (Prestack.point k)).commShift
  let H := hoToColours hm (Prestack.point k)
  let F := pullbackColourMap hm (toPoint Z)
  exact ⟨F.mapIso (H.mapIso i ≪≫ (H.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (colourUnitPoint hm)) ≪≫
    (F.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso F).symm⟩

/-- Non-zero maps to shifts of the unit of the point split. -/
theorem isSplitEpi_colours_point {n : ℤ}
    {v : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    {y : (hoToColours hm (Prestack.point k)).obj v ⟶
      (𝟙_ (ColoursQCoh hm (Prestack.point k)))⟦n⟧} (hy : y ≠ 0) : IsSplitEpi y := by
  let := (chosenColours hm (Prestack.point k)).commShift
  have := (chosenColours hm (Prestack.point k)).isTriangulated
  let H := hoToColours hm (Prestack.point k)
  have : H.IsEquivalence := isEquivalence_underlyingToColours _
  let i : H.obj ((unitSheaf (Prestack.point k))⟦n⟧) ≅ _ :=
    (H.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso (colourUnitPoint hm)
  obtain ⟨z, hz⟩ := H.map_surjective (y ≫ i.inv)
  have : IsSplitEpi z := isSplitEpi_shift_point fun h => hy ((cancel_mono i.inv).1 (hz.symm.trans
    ((congrArg H.map h).trans ((H.map_zero _ _).trans zero_comp.symm))))
  have h : y = H.map z ≫ i.hom := by rw [hz]; simp
  rw [h]
  infer_instance

/-- Natural numbers are invertible on the unit. -/
theorem isIso_nsmul_id_colours (Z : Prestack k) {N : ℕ} (hN : N ≠ 0) :
    IsIso (N • 𝟙 (𝟙_ (ColoursQCoh hm Z))) := by
  let := (chosenColours hm (Prestack.point k)).commShift
  have := (chosenColours hm (Prestack.point k)).isTriangulated
  let F := pullbackColourMap hm (toPoint Z)
  let H := hoToColours hm (Prestack.point k)
  have h₀ : IsIso (N • 𝟙 (H.obj (unitSheaf (Prestack.point k)))) := by
    have h := isIso_nsmul_id_point (k := k) hN
    have h' : H.map (N • 𝟙 _) = N • 𝟙 (H.obj (unitSheaf (Prestack.point k))) := by
      rw [H.map_nsmul, H.map_id]
    rw [← h']
    exact @Functor.map_isIso _ _ _ _ _ _ H _ h
  have h₁ : IsIso (N • 𝟙 (𝟙_ (ColoursQCoh hm (Prestack.point k)))) := by
    have h : N • 𝟙 (𝟙_ (ColoursQCoh hm (Prestack.point k))) = (colourUnitPoint hm).inv ≫
        (N • 𝟙 _) ≫ (colourUnitPoint hm).hom := by
      simp
    rw [h]
    infer_instance
  have h₂ : N • 𝟙 (𝟙_ (ColoursQCoh hm Z)) = ε F ≫ F.map (N • 𝟙 (𝟙_ _)) ≫ η F := by
    rw [F.map_nsmul, F.map_id]
    simp
  rw [h₂]
  infer_instance

/-- **Powers of a class on a product.**  If a power of the sum of the two pullbacks of a class of
degree two to a square vanishes together with that of the class, so does the power before. -/
theorem classPower_colourClass_eq_zero_of_add
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (hY : IsUniversallyLeftAdjointable (toPoint Y)) {p q : W ⟶ Y}
    (sq : IsPullback (Hom.points p) (Hom.points q) Y.proj Y.proj)
    {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} {n : ℕ}
    (he : classPower (colourClass hm e) (n + 2) = 0)
    (hadd : classPower (colourClass hm (RK1.pointClassPullback p e) +
      colourClass hm (RK1.pointClassPullback q e)) (n + 2) = 0) :
    classPower (colourClass hm e) (n + 1) = 0 := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨v, η, hη, -⟩ := hY.exists_isKeptUniversal (isEquivalence_toAnimated k) (unitSheaf Y)
  have hp : Hom.points (toPoint Y) = Y.proj :=
    (Category.comp_id _).symm.trans (Hom.points_proj (toPoint Y))
  have w : p ≫ toPoint Y = q ≫ toPoint Y := toPoint_ext _ _
  have hk : IsKeptUniversal w η :=
    (hY.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
      (by change leftFibrations (Hom.points (toPoint Y)); rw [hp]; exact Y.property)
      (by
        change IsPullback (Hom.points p) (Hom.points q) (Hom.points (toPoint Y))
          (Hom.points (toPoint Y))
        rw [hp]; exact sq) w hη
  obtain ⟨iY⟩ := nonempty_colourFromPoint_iso_shift hm i Y
  obtain ⟨iW⟩ := nonempty_colourFromPoint_iso_shift hm i W
  have : (tensorLeft (colourFromPoint hm Y L)).Faithful := by
    have := isEquivalence_tensorRight_shift_unit (C := ColoursQCoh hm Y) 2
    exact Functor.Faithful.of_iso (((curriedTensor _).flip.mapIso iY.symm) ≪≫
      (BraidedCategory.tensorLeftIsoTensorRight _).symm)
  refine classPower_eq_zero_of_kept_universal
    (pullbackColourMapOfEq hm (toPoint_ext (p ≫ toPoint Y) (toPoint W)))
    (pullbackColourMapOfEq hm (toPoint_ext (q ≫ toPoint Y) (toPoint W)))
    (isUniversalArrowTo_colourClass hm hη) (isUniversalArrowTo_map_colourClass hm hk) ?_
    (MulFamily.braiding_self_eq_id_of_iso iW braiding_shift_two_self) ?_ he ?_
  · intro m y hy
    let := (chosenColours hm (Prestack.point k)).commShift
    let H := hoToColours hm (Prestack.point k)
    let iP : H.obj L ≅ (𝟙_ (ColoursQCoh hm (Prestack.point k)))⟦(2 : ℤ)⟧ :=
      H.mapIso i ≪≫ (H.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso (colourUnitPoint hm)
    let r := rightPowerShift iP m
    have : IsSplitEpi (y ≫ r.hom) := isSplitEpi_colours_point hm fun h =>
      hy ((cancel_mono r.hom).1 (h.trans zero_comp.symm))
    have h : y = (y ≫ r.hom) ≫ r.inv := by simp
    rw [h]
    infer_instance
  · intro m N x hN h
    have := isIso_nsmul_id_colours hm W hN
    exact eq_zero_of_nsmul_eq_zero x h
  · rw [colourClass_pullback, colourClass_pullback] at hadd
    exact hadd

end SatakeTheory.Tori
