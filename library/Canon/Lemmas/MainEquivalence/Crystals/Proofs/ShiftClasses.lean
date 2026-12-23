import Canon.Lemmas.InfinityCat.Operators.TensorShift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ConstantSheaves
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource

/-!
# Shifts of sheaves as tensor products

Shifts of quasi-coherent sheaves on prestacks are tensor products with the shifts of the structure
sheaf. These are pulled back from the point.

## Main definition

* `SatakeTheory.CoarseFunctor.desuspendedUnit`: the desuspended structure sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.exists_shift_iso_tensorClass`: all shifts.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftRightColours isTriangulatedRightColours
  commShiftLeftColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Tensoring with the desuspended unit is desuspension, in the monoidal homotopy category. -/
theorem nonempty_colours_shift_iso (Y : Prestack k) :
    Nonempty (tensorRight ((𝟙_ (ColoursQCoh hm Y))⟦(-1 : ℤ)⟧) ≅ shiftFunctor _ (-1 : ℤ)) := by
  have hY := isStableCategory_qcoh Y
  have : Quasicategory (Operators.underlyingSSet (qcohMonoidal hm Y)) := hY.quasicategory
  let _ : HasShift (hoFunctor.obj (Operators.underlyingSSet (qcohMonoidal hm Y))) ℤ :=
    suspensionHasShift hY
  let L : hoFunctor.obj (Operators.underlyingSSet (qcohMonoidal hm Y)) ⥤ ColoursQCoh hm Y :=
    toColours hm Y
  let _ : L.CommShift ℤ := (chosenColours hm Y).commShift
  exact Operators.nonempty_tensorRight_unit_shift_iso.{u} L rfl (suspensionShiftIso hY)
    (fun T hT => preservesColimitsInEachVariable_qcoh_of_field hm Y hT) hY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance)

/-- The desuspended structure sheaf. -/
abbrev desuspendedUnit (Y : Prestack k) : ColoursQCoh hm Y := (𝟙_ (ColoursQCoh hm Y))⟦(-1 : ℤ)⟧

/-- It is pulled back from the point. -/
theorem toSkeleton_desuspendedUnit (Y : Prestack k) : toSkeleton (desuspendedUnit hm Y) =
    pullbackClass (Prestack.toPoint Y) (toSkeleton (desuspendedUnit hm (Prestack.point k))) := by
  let F := pullbackColourMap hm (Prestack.toPoint Y)
  have h : Nonempty (desuspendedUnit hm Y ≅ F.obj (desuspendedUnit hm (Prestack.point k))) :=
    ⟨((F.commShiftIso (-1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (Functor.Monoidal.εIso F).symm).symm⟩
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 h).trans (toSkeleton_colourPullback _ _)

/-- Tensoring with it is desuspension. -/
theorem nonempty_desuspension_iso (Y : Prestack k) :
    Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) (-1 : ℤ) ≅
      tensorClass (toSkeleton (desuspendedUnit hm Y))) := by
  obtain ⟨i⟩ := nonempty_colours_shift_iso hm Y
  obtain ⟨j⟩ := nonempty_tensorClass_comp_toColours_iso (desuspendedUnit hm Y) rfl
  let _ : (toColours hm Y).CommShift ℤ := (chosenColours hm Y).commShift
  exact ⟨Functor.fullyFaithfulCancelRight (toColours hm Y)
    ((toColours hm Y).commShiftIso (-1 : ℤ) ≪≫ Functor.isoWhiskerLeft _
      (i.symm ≪≫ (BraidedCategory.tensorLeftIsoTensorRight (desuspendedUnit hm Y)).symm) ≪≫
        j.symm)⟩

variable (k) in
/-- **Shifts are tensor products** with sheaves pulled back from the point. -/
theorem exists_shift_iso_tensorClass (n : ℤ) : ∃ u : SheafClasses (Prestack.point k),
    ∀ Y : Prestack k, Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ≅
      tensorClass (pullbackClass (Prestack.toPoint Y) u)) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let P (n : ℤ) (u : SheafClasses (Prestack.point k)) : Prop := ∀ Y : Prestack k,
    Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ≅
      tensorClass (pullbackClass (Prestack.toPoint Y) u))
  have add {a b : ℤ} {u v} (hu : P a u) (hv : P b v) : P (a + b) (u * v) := fun Y => by
    obtain ⟨i⟩ := hu Y
    obtain ⟨j⟩ := hv Y
    obtain ⟨l⟩ := nonempty_tensorClass_mul_iso (pullbackClass (Prestack.toPoint Y) u)
      (pullbackClass (Prestack.toPoint Y) v)
    rw [map_mul]
    exact ⟨shiftFunctorAdd _ a b ≪≫ Functor.isoWhiskerRight i _ ≪≫
      Functor.isoWhiskerLeft _ j ≪≫ l⟩
  have h₀ : P 0 1 := fun Y => by
    obtain ⟨i⟩ := nonempty_tensorClass_one_iso (Y := Y)
    rw [map_one]
    exact ⟨shiftFunctorZero _ ℤ ≪≫ i.symm⟩
  have h₁ : P (-1) (toSkeleton (desuspendedUnit hm _)) := fun Y =>
    toSkeleton_desuspendedUnit hm Y ▸ nonempty_desuspension_iso hm Y
  let v : ColoursQCoh hm (Prestack.point k) := (𝟙_ (ColoursQCoh hm (Prestack.point k)))⟦(1 : ℤ)⟧
  have hv : toSkeleton v * toSkeleton (desuspendedUnit hm _) = 1 := by
    obtain ⟨i⟩ := nonempty_unit_shift_tensor_iso (hm := hm) (Y := Prestack.point k) 1
    exact (Skeleton.toSkeleton_tensorObj (C := ColoursQCoh hm (Prestack.point k)) _ _).symm.trans
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)
  have h₂ : P 1 (toSkeleton v) := fun Y => by
    obtain ⟨i⟩ := h₁ Y
    obtain ⟨l⟩ := nonempty_tensorClass_mul_iso (pullbackClass (Prestack.toPoint Y) (toSkeleton v))
      (pullbackClass (Prestack.toPoint Y) (toSkeleton (desuspendedUnit hm _)))
    obtain ⟨j⟩ := nonempty_tensorClass_one_iso (Y := Y)
    rw [← map_mul, hv, map_one] at l
    let T := tensorClass (pullbackClass (Prestack.toPoint Y) (toSkeleton v))
    exact ⟨(T.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft T
      (shiftFunctorCompIsoId (StableHomotopy (isStableCategory_qcoh Y)) (-1 : ℤ) 1
        (neg_add_cancel 1)).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Functor.isoWhiskerLeft T i ≪≫ l ≪≫ j)
            (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) (1 : ℤ)) ≪≫
              Functor.leftUnitor _).symm⟩
  change ∃ u, P n u
  induction n with
  | zero => exact ⟨1, h₀⟩
  | succ n ih => exact ih.elim fun u hu => ⟨_, add hu h₂⟩
  | pred n ih => exact ih.elim fun u hu => ⟨_, add hu h₁⟩

end SatakeTheory.CoarseFunctor

end
