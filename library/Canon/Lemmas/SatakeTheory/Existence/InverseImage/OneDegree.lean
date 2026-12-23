import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Complexes with one cohomology object in a full subcategory

Let `ι : B ⥤ S` be a fully faithful exact functor of abelian categories.  A functor to the derived
category of `B` whose values have in `S` one cohomology object, from `B` and in a fixed degree, is
that object in this degree.

## Main results

* `SatakeTheory.nonempty_iso_singleFunctor_of_mapDerivedCategory`.
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

namespace SatakeTheory

variable {B S C : Type*} [Category* B] [Category* S] [Category* C] [Abelian B] [Abelian S]
  [HasDerivedCategory B] [HasDerivedCategory S] (ι : B ⥤ S) [ι.Full] [ι.Faithful] [ι.Additive]
  [PreservesFiniteLimits ι] [PreservesFiniteColimits ι]

omit [ι.Full] in
/-- Such an object has no other cohomology. -/
theorem isZero_homology_of_mapDerivedCategory {K : DerivedCategory B} {n : ℤ} {M : S}
    (e : ι.mapDerivedCategory.obj K ≅ (singleFunctor S n).obj M) {i : ℤ} (hi : i ≠ n) :
    IsZero ((homologyFunctor B i).obj K) := by
  have h : IsZero (ι.obj ((homologyFunctor B i).obj K)) := by
    refine IsZero.of_iso ?_ ((ι.mapDerivedHomologyIso i).symm.app K ≪≫
      (homologyFunctor S i).mapIso e)
    rcases lt_or_gt_of_ne hi with h | h
    · exact isZero_of_isGE ((singleFunctor S n).obj M) n i h
    · exact isZero_of_isLE ((singleFunctor S n).obj M) n i h
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact ι.map_injective (by rw [ι.map_id, ι.map_zero, h])

/-- **A functor with one cohomology object.** -/
theorem nonempty_iso_singleFunctor_of_mapDerivedCategory {G : C ⥤ DerivedCategory B} {P : C ⥤ B}
    {n : ℤ} (e : G ⋙ ι.mapDerivedCategory ≅ P ⋙ ι ⋙ singleFunctor S n) :
    Nonempty (G ≅ P ⋙ singleFunctor B n) := by
  have hG (c) : (singleFunctor B n).essImage (G.obj c) := by
    have : (G.obj c).IsGE n := (isGE_iff _ n).2 fun i hi =>
      isZero_homology_of_mapDerivedCategory ι (e.app c) hi.ne
    have : (G.obj c).IsLE n := (isLE_iff _ n).2 fun i hi =>
      isZero_homology_of_mapDerivedCategory ι (e.app c) hi.ne'
    obtain ⟨M, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (G.obj c) n
    exact ⟨M, ⟨i.symm⟩⟩
  let L := Functor.essImage.liftFunctor G (singleFunctor B n) hG
  let i : L ⋙ singleFunctor B n ≅ G := Functor.essImage.liftFunctorCompIso _ _ _
  let j : L ≅ P := Functor.fullyFaithfulCancelRight (ι ⋙ singleFunctor S n)
    (Functor.isoWhiskerLeft L (ι.mapDerivedCategorySingleFunctor n).symm ≪≫
      Functor.isoWhiskerRight i ι.mapDerivedCategory ≪≫ e)
  exact ⟨i.symm ≪≫ Functor.isoWhiskerRight j (singleFunctor B n)⟩

section Direct

variable {B' S' : Type*} [Category* B'] [Category* S'] [Abelian B'] [Abelian S']
  [HasDerivedCategory B'] [HasDerivedCategory S'] (ι' : B' ⥤ S') [ι'.Additive]
  [PreservesFiniteLimits ι'] [PreservesFiniteColimits ι'] {push : S ⥤ S'}
  {d shr : DerivedCategory S' ⥤ DerivedCategory S} {L : DerivedCategory B' ⥤ DerivedCategory B}

/-- If `d`, shifted by `-c`, undoes `push`, a functor `L` of complexes in the subcategories that is
`d` on the objects takes direct images to the objects, shifted by `c`. -/
theorem nonempty_iso_singleFunctor_of_push {c m n : ℤ} (hn : c + n = m)
    (σ : shr ≅ d ⋙ shiftFunctor _ (-c)) (κ : push ⋙ singleFunctor S' m ⋙ shr ≅ singleFunctor S m)
    (β : singleFunctor B' m ⋙ ι'.mapDerivedCategory ⋙ d ≅
      singleFunctor B' m ⋙ L ⋙ ι.mapDerivedCategory)
    {F : C ⥤ B} {F' : C ⥤ B'} (θ : F ⋙ ι ⋙ push ≅ F' ⋙ ι') :
    Nonempty (F' ⋙ singleFunctor B' m ⋙ L ≅ F ⋙ singleFunctor B n) := by
  let d' : d ≅ shr ⋙ shiftFunctor _ c := d.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft d (shiftFunctorCompIsoId _ (-c) c (neg_add_cancel c)).symm ≪≫
      Functor.isoWhiskerRight σ.symm (shiftFunctor _ c)
  let e : (F' ⋙ singleFunctor B' m ⋙ L) ⋙ ι.mapDerivedCategory ≅ F ⋙ ι ⋙ singleFunctor S n :=
    Functor.isoWhiskerLeft F' β.symm ≪≫
    Functor.isoWhiskerLeft F' (Functor.isoWhiskerRight (ι'.mapDerivedCategorySingleFunctor m) d) ≪≫
    Functor.isoWhiskerRight θ.symm (singleFunctor S' m ⋙ d) ≪≫
    Functor.isoWhiskerLeft (F ⋙ ι ⋙ push ⋙ singleFunctor S' m) d' ≪≫
    Functor.isoWhiskerLeft (F ⋙ ι) (Functor.isoWhiskerRight κ (shiftFunctor _ c)) ≪≫
    Functor.isoWhiskerLeft (F ⋙ ι) ((singleFunctors S).shiftIso c n m hn)
  exact nonempty_iso_singleFunctor_of_mapDerivedCategory ι e

end Direct

end SatakeTheory
