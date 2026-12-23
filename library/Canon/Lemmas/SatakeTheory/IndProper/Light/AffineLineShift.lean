import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.SatakeTheory.IndProper.Light.HolonomicPoint
import Canon.Lemmas.SatakeTheory.IndProper.Light.PointPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.SatakeTheory.IndProper.Light.AffineLine

/-!
# The unit pulled back to the affine line has no self-extension

The inverse image `a^!` of the unit object of the point, for `a : 𝔸¹ → pt`, is the functions
shifted by one, and the functions of the affine line have no first extension by themselves.

## Main results

* `SatakeTheory.AffineLine.subsingleton_hom_shift_pull_unit`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry TopologicalSpace DerivedCategory
  Opposite

noncomputable section

namespace SatakeTheory.AffineLine

open ClassicalLanglands ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- `a^* 1` is the functions, for a map `a` to the point. -/
def derivedInverseImageUnitIso {P' X : Over (Spec (CommRingCat.of k))} (hP : P' = Point.point k)
    (p : X ⟶ P') : (derivedInverseImage p).obj ((singleFunctor _ 0).obj (structureModule P')) ≅
      (singleFunctor _ 0).obj (structureModule X) := by
  subst hP
  exact Point.derivedInverseImageStructureIso p

/-- `a^! 1` is the shifted functions, for the map `a` from the affine line to the point. -/
def holPullUnitIso : (shriekPullback (toPoint (affineLineVariety (k := k))).hom).obj
      (holUnit (k := k)).obj ≅
    ((singleFunctor _ 0).obj
      (structureModule (affineLineVariety (k := k)).obj))⟦(1 : ℤ)⟧ :=
  haveI : CompactSpace (affineLineVariety (k := k)).obj.left := compactSpace_of_quasiCompact _
  letI (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (dimensionPairLocus (toPoint (affineLineVariety (k := k))).hom p)
      (differentialOperatorSheaf (affineLineVariety (k := k)).obj)))
  let a := (toPoint (affineLineVariety (k := k))).hom
  let e : shriekPullback.{w, w} a ≅ derivedInverseImage a ⋙ shiftFunctor _ (1 : ℤ) :=
    Functor.isoWhiskerLeft (derivedInverseImage a)
      (componentShiftCongr (pairwise_disjoint_dimensionPairLocus a) (iSup_dimensionPairLocus a)
        (e := fun _ => (1 : ℤ)) (fun p hp => by
          obtain ⟨x, hx₁, hx₂⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
          have : SmoothOfRelativeDimension 1 (affineLineVariety (k := k)).obj.hom :=
            (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
              (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))).2
              (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
                (projectiveLine.isStandardSmooth_algebraMap k))
          have h₁ : p.1 = 1 := dimensionLocus_unique hx₁
            ((dimensionLocus_eq_top_of_smoothOfRelativeDimension
              (X := (affineLineVariety (k := k)).obj) 1).ge trivial)
          have : SmoothOfRelativeDimension 0 (point (k := k)).obj.hom :=
            inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
          have h₂ : p.2 = 0 := dimensionLocus_unique hx₂
            ((dimensionLocus_eq_top_of_smoothOfRelativeDimension
              (X := (point (k := k)).obj) 0).ge trivial)
          omega) ≪≫ componentShiftConstIso _ _ _)
  e.app (holUnit (k := k)).obj ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (derivedInverseImageUnitIso obj_point a)

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
theorem obj_affineLineVariety : (affineLineVariety (k := k)).obj = affineLineOver k := rfl

/-- The functions of the affine line have no first extension by themselves, in the derived
category. -/
theorem subsingleton_hom_shift_functions {X : Over (Spec (CommRingCat.of k))}
    (hX : X = affineLineOver k) :
    Subsingleton ((singleFunctor _ 0).obj (structureModule X) ⟶
      ((singleFunctor _ 0).obj (structureModule X))⟦(1 : ℤ)⟧) := by
  subst hX
  let := HasExt.standard (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))
  have := subsingleton_ext k 0
  exact (Abelian.Ext.homEquiv (n := 1)).symm.injective.subsingleton

/-- **The unit pulled back to the affine line has no maps to its shift by one.** -/
theorem subsingleton_hom_shift_pull_unit :
    Subsingleton ((shriekPullback (toPoint (affineLineVariety (k := k))).hom).obj
        (holUnit (k := k)).obj ⟶
      ((shriekPullback (toPoint (affineLineVariety (k := k))).hom).obj
        (holUnit (k := k)).obj)⟦(1 : ℤ)⟧) := by
  have := subsingleton_hom_shift_functions (k := k) obj_affineLineVariety
  let S := (singleFunctor _ 0).obj (structureModule (affineLineVariety (k := k)).obj)
  have : Subsingleton (S⟦(1 : ℤ)⟧ ⟶ (S⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) :=
    (shiftFunctor _ (1 : ℤ)).map_surjective.subsingleton
  exact (holPullUnitIso.homCongr
    ((shiftFunctor _ (1 : ℤ)).mapIso holPullUnitIso)).injective.subsingleton

/-- An object of `Hol(𝔸¹)` isomorphic to the pulled back unit has no maps to its shift by one. -/
theorem subsingleton_hom_shift_hol (A : Hol.{w} (affineLineVariety (k := k)))
    (e : A.obj ≅ (shriekPullback (toPoint (affineLineVariety (k := k))).hom).obj
      (holUnit (k := k)).obj) :
    Subsingleton (A ⟶ A⟦(1 : ℤ)⟧) := by
  have := subsingleton_hom_shift_pull_unit (k := k)
  let ι := (holonomicComplexes (affineLineVariety (k := k)).obj).ι
  have : Subsingleton (ι.obj A ⟶ ι.obj (A⟦(1 : ℤ)⟧)) :=
    (e.homCongr ((ι.commShiftIso (1 : ℤ)).app A ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso e)).injective.subsingleton
  exact ι.map_injective.subsingleton

end SatakeTheory.AffineLine

end
