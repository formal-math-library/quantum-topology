import Canon.Lemmas.ModularExtension.Relative.SymmetricCentralizer
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.ModularExtension.Basic

/-!
# The dimension criterion for minimal extensions

Let `ι : C ⥤ M` be a braided full embedding of a braided fusion category in a non-degenerate one,
and let `η : E ⥤ C` be a braided full embedding with image the Müger centre of `C`.

* `TensorCat.isMinimalExtension_iff_FPdimCat_eq`: `M` is a minimal extension of `C` exactly when its
  dimension is that of `C` times that of `E`.
* `TensorCat.IsMinimalExtension.centralizer_comp_essImage` and
  `TensorCat.IsMinimalExtension.centralizer_essImage`: then `C` and `E` are the centralizers of each
  other in `M`.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

/-- The image of the Müger centre. -/
theorem map_mugerCenter_eq_essImage {E : Type u₁} [Category.{v₁} E] {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory C] [BraidedCategory C] {M : Type u₃} [Category.{v₃} M] {η : E ⥤ C}
    (h : mugerCenter C = η.essImage) (ι : C ⥤ M) : (mugerCenter C).map ι = (η ⋙ ι).essImage := by
  rw [h]
  ext Y
  constructor
  · rintro ⟨X, ⟨Z, ⟨i⟩⟩, ⟨e⟩⟩
    exact ⟨Z, ⟨ι.mapIso i ≪≫ e⟩⟩
  · rintro ⟨Z, ⟨e⟩⟩
    exact ⟨η.obj Z, η.obj_mem_essImage Z, ⟨e⟩⟩

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [IsFusion ℂ E] {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M]
  [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] {η : E ⥤ C} {ι : C ⥤ M} [ι.Braided]

omit [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [BraidedCategory E] [IsFusion ℂ E] in
/-- In a minimal extension the category is the centralizer of its Müger centre. -/
theorem IsMinimalExtension.centralizer_comp_essImage (hι : IsMinimalExtension ι)
    (h : mugerCenter C = η.essImage) : centralizer (η ⋙ ι).essImage = ι.essImage :=
  map_mugerCenter_eq_essImage h ι ▸ hι.centralizer_map_mugerCenter

/-- In a minimal extension the Müger centre is the centralizer of the category. -/
theorem IsMinimalExtension.centralizer_essImage [η.Braided] [η.Additive] [η.Full] [η.Faithful]
    (hι : IsMinimalExtension ι) (h : mugerCenter C = η.essImage) :
    centralizer ι.essImage = (η ⋙ ι).essImage := by
  obtain ⟨_, hM, _, _, _, _, -⟩ := id hι
  let _ := IsLocallyFinite.toAbelian ℂ E
  have : IsThickMonoidal (η ⋙ ι).essImage := isThickMonoidal_essImage (η ⋙ ι)
  rw [← hι.centralizer_comp_essImage h]
  exact centralizer_centralizer_of_hasTrivialMugerCenter ℂ hM _
    fun _ _ _ => IsThickMonoidal.prop_rightDual ℂ _

/-- **The dimension criterion.** A braided full embedding of `C` in a non-degenerate braided fusion
category is a minimal extension exactly when the dimension of the latter is that of `C` times that
of its Müger centre. -/
theorem isMinimalExtension_iff_FPdimCat_eq [IsFusion ℂ C] [IsFusion ℂ M] (η : E ⥤ C) [η.Braided]
    [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful] (h : mugerCenter C = η.essImage) (ι : C ⥤ M)
    [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful] (hM : HasTrivialMugerCenter M) :
    IsMinimalExtension ι ↔ FPdimCat ℂ M = FPdimCat ℂ C * FPdimCat ℂ E := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  let _ := IsLocallyFinite.toAbelian ℂ E
  let P := (η ⋙ ι).essImage
  have : IsThickMonoidal P := isThickMonoidal_essImage (η ⋙ ι)
  have := IsThickMonoidal.isFusion_fullSubcategory ℂ P
  have := IsThickMonoidal.isFusion_fullSubcategory ℂ (centralizer P)
  have hι (X : C) : centralizer P (ι.obj X) := fun Y ⟨Z, ⟨e⟩⟩ =>
    (Centralize.map ι ((mugerCenter_iff C).1 (h ▸ η.obj_mem_essImage Z) X).symm).of_iso_right e
  have hP := FPdimCat_mul_FPdimCat_centralizer ℂ hM P fun X ⟨Z, ⟨e⟩⟩ =>
    (centralizer P).prop_of_iso e (hι (η.obj Z))
  rw [← FPdimCat_eq_of_isTensorEquivalent ℂ (SubcategoryLift.isTensorEquivalent P (η ⋙ ι)
    (η ⋙ ι).obj_mem_essImage fun _ h => h), mul_comm] at hP
  have h0 : FPdimCat ℂ E ≠ 0 := (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ E)).ne'
  rw [← hP, mul_left_inj' h0]
  refine ⟨fun hm => ?_, fun hd => ⟨‹_›, hM, ‹_›, ‹_›, ‹_›, ‹_›, ?_⟩⟩
  · exact (FPdimCat_eq_of_isTensorEquivalent ℂ (SubcategoryLift.isTensorEquivalent (centralizer P) ι
      hι (hm.centralizer_comp_essImage h).le)).symm
  · rw [map_mugerCenter_eq_essImage h]
    let L := (centralizer P).lift ι hι
    let _ : L.Monoidal := SubcategoryLift.monoidal (centralizer P) ι hι
    have : L.Additive := SubcategoryLift.additive (centralizer P) ι hι
    have : L.Linear ℂ := SubcategoryLift.linear (centralizer P) ι hι
    have := essSurj_of_FPdimCat_le ℂ L hd.le
    refine le_antisymm (fun Y hY => ?_) fun Y ⟨X, ⟨e⟩⟩ => (centralizer P).prop_of_iso e (hι X)
    exact ⟨_, ⟨(centralizer P).ι.mapIso (L.objObjPreimageIso ⟨Y, hY⟩)⟩⟩

end TensorCat
