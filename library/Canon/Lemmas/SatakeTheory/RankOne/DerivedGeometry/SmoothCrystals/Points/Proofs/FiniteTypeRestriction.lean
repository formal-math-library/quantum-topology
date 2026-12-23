import Canon.Lemmas.InfinityCat.Proofs.RightCofinalSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.LiftedPoints
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.FilteredCommasCofinal

/-!
# Crystals are determined at the points of finite type

For an algebra `R` of finite type a classical point of `R` is the filtered colimit of the points
over the subalgebras of finite type which contain the image of `R`.  So the points of finite type
are right cofinal among all, and restriction of coCartesian sections to them is an equivalence.

## Main results

* `DerivedGeometry.SmoothCrystals.isFiltered_costructuredArrow_finiteTypePoints`;
* `DerivedGeometry.SmoothCrystals.isEquivalence_restrict_finiteTypePoints`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  SatakeTheory.RankOne.InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k R : Type u}

section Ring

variable [CommRing k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

/-- **The points of finite type over a point form a filtered category.** -/
theorem isFiltered_costructuredArrow_finiteTypePoints (y : ClassicalPoint k R) :
    IsFiltered (CostructuredArrow (finiteTypePoints k R).ι y) := by
  let C := CostructuredArrow (finiteTypePoints k R).ι y
  let obj : ∀ S : Subalgebra k y.alg, S.FG → y.pt.range ≤ S → C := fun S hS hR =>
    CostructuredArrow.mk
      (Y := ⟨⟨CommAlgCat.of k S, y.pt.codRestrict S fun r => hR ⟨r, rfl⟩⟩,
        (Subalgebra.fg_iff_finiteType S).1 hS⟩)
      (⟨S.val, fun r => by simp⟩ : (_ : ClassicalPoint k R) ⟶ y)
  have hR : y.pt.range.FG := (Subalgebra.fg_iff_finiteType _).2
    (Algebra.FiniteType.of_surjective y.pt.rangeRestrict y.pt.rangeRestrict_surjective)
  have himage : ∀ Y : C, Y.hom.toAlgHom.range.FG := fun Y =>
    haveI : Algebra.FiniteType k ((finiteTypePoints k R).ι.obj Y.left).alg := Y.left.property
    (Subalgebra.fg_iff_finiteType _).2
      (Algebra.FiniteType.of_surjective Y.hom.toAlgHom.rangeRestrict
        Y.hom.toAlgHom.rangeRestrict_surjective)
  have stage : ∀ (Y : C) (S : Subalgebra k y.alg) (hS : S.FG) (hRS : y.pt.range ≤ S),
      Y.hom.toAlgHom.range ≤ S → Nonempty (Y ⟶ obj S hS hRS) := fun Y S hS hRS hle =>
    ⟨CostructuredArrow.homMk
      (ObjectProperty.homMk
        ⟨Y.hom.toAlgHom.codRestrict S fun a => hle ⟨a, rfl⟩, fun r =>
          (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).1
            (Y.hom.isNilpotent r)⟩)
      (ClassicalPoint.hom_ext (AlgHom.ext fun _ => rfl))⟩
  refine { nonempty := ⟨obj _ hR le_rfl⟩, cocone_objs := fun Y Y' => ?_, cocone_maps := ?_ }
  · obtain ⟨f⟩ := stage Y _ ((hR.sup (himage Y)).sup (himage Y'))
      (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)
    obtain ⟨g⟩ := stage Y' _ ((hR.sup (himage Y)).sup (himage Y'))
      (le_sup_left.trans le_sup_left) le_sup_right
    exact ⟨_, f, g, trivial⟩
  · intro Y Y' f f'
    obtain ⟨w⟩ := stage Y' _ (hR.sup (himage Y')) le_sup_left le_sup_right
    refine ⟨_, w, ?_⟩
    refine CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext
      (ClassicalPoint.hom_ext (AlgHom.ext fun z => Subtype.val_injective ?_)))
    have e := congr(($(CostructuredArrow.w (f ≫ w))).toAlgHom z)
    have e' := congr(($(CostructuredArrow.w (f' ≫ w))).toAlgHom z)
    exact e.trans e'.symm

/-- **The points of finite type are right cofinal among all points.** -/
theorem isRightCofinal_finiteTypeInclusion :
    IsRightCofinal (nerveMap (finiteTypePoints k R).ι) :=
  isRightCofinal_nerveMap_of_isFiltered_costructuredArrow _
    isFiltered_costructuredArrow_finiteTypePoints

end Ring

/-- **Restriction of crystals to the points of finite type is an equivalence.** -/
theorem isEquivalence_restrict_finiteTypePoints [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (Q : PointModels k R) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Q.pointAlgebras ▷ NFin.{u + 1}) (nerveMap (finiteTypePoints k R).ι)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  exact isRightCofinal_finiteTypeInclusion.isEquivalence_coCartesianSectionsRestrict
    (isCoCartesianFibration_moduleFamilyProj (k := k)) _

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals
