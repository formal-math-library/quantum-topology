/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.WittGroup.SuperLocalModules

/-!
# Witt equivalence over super vector spaces through relative centres

Let `A` and `B` be braided fusion categories whose Müger centre is the category `sVec` of super
vector spaces.

* `TensorCat.isSuperWittEquivalent_iff_isRelativeCenter`: they are Witt equivalent over `sVec`
  exactly when `A ⊠_sVec B^rev` is the relative centre of a fusion category over `sVec`.
* `TensorCat.SuperBraidedFusionCat.isRelativeCenter_of_superClass_eq_one`: a category with trivial
  class in the super Witt group is a relative centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u u₁ u₂

namespace TensorCat

open IsSuperWittEquivalent (IsRelativeCenter)

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- A category with `sVec` in its Müger centre that embeds in a Drinfeld centre has at most half the
dimension of that centre. -/
theorem two_mul_FPdimCat_le_of_fullyFaithful {Q : Type u} [Category.{v} Q] [Preadditive Q]
    [Linear k Q] [MonoidalCategory Q] [BraidedCategory Q] [IsFusion k Q]
    {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    (g : (SuperVec k).1 ⥤ Q) [g.Braided] [g.Additive] [g.Linear k]
    (hg : g.essImage ≤ mugerCenter Q) (Φ : Q ⥤ DrinfeldCenter A) [Φ.Braided] [Φ.Additive]
    [Φ.Linear k] [Φ.Full] [Φ.Faithful] : 2 * FPdimCat k Q ≤ FPdimCat k A ^ 2 := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : Simple (𝟙_ (DrinfeldCenter A)) := IsFusion.simple_unit k _
  have hZM : HasTrivialMugerCenter (DrinfeldCenter A) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A)
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  let s : (SuperVec k).1 ⥤ DrinfeldCenter A := g ⋙ Φ
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k s
  have hinv : IsInvertible (s.obj (SuperVec.fermionLine k)) :=
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2
      (GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k t)
  have hK : IsFusion k (centralizer s.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (centralizer s.essImage)
  have hmem : ∀ X, centralizer s.essImage (Φ.obj X) := by
    rintro X W ⟨V, ⟨e⟩⟩
    exact Centralize.of_iso_right e
      (Centralize.map Φ (((mugerCenter_iff Q).1 (hg _ (g.obj_mem_essImage V)) X).symm))
  let F : Q ⥤ (centralizer s.essImage).FullSubcategory := (centralizer s.essImage).lift Φ hmem
  let _ : F.Monoidal := SubcategoryLift.monoidal _ Φ hmem
  have : F.Additive := SubcategoryLift.additive _ Φ _
  have : F.Linear k := SubcategoryLift.linear _ Φ _
  have : F.Full := ⟨fun {X Y} q => ⟨Φ.preimage q.hom, by ext; simp [F]⟩⟩
  have : F.Faithful := ⟨fun {X Y} q q' h => Φ.map_injective (congrArg (fun m => m.hom) h)⟩
  rw [← DrinfeldCenter.FPdimCat_eq_sq k, FPdimCat_eq_two_mul_of_centralizes k hZM t
    (isEmpty_fermion_iso_unit k hinv (SuperVec.braiding_map_fermionLine k s) two_ne_zero)
    (centralizer s.essImage) fun X _ => centralizer_essImage_iff_centralize_fermionLine s X]
  exact mul_le_mul_of_nonneg_left (FPdimCat_le_of_fullyFaithful k F) zero_le_two

namespace SuperBraidedFusionCat

open scoped CategoryTheory.Obj in
/-- **A category with trivial class in the super Witt group is a relative centre.** -/
theorem isRelativeCenter_of_superClass_eq_one {P : SuperBraidedFusionCat.{v, v} k}
    (h : superClass P = 1) : IsRelativeCenter k P.emb := by
  rw [superClass, ← Con.coe_one, Con.eq] at h
  obtain ⟨_, ⟨Z₁, rfl, hZ₁⟩, _, ⟨Z₂, rfl, hZ₂⟩, h⟩ := h
  rw [one_mul, BraidedClass.mk_mul_mk_eq_iff] at h
  obtain ⟨A, _, _, _, _, _, _, _, ι, _, _, _, _, _, -, -, -, -, hA⟩ := hZ₂.exists_centerEmbedding
  obtain ⟨F, _, _, _, _, _, F', _, _, _, _, _, hF, -, -⟩ := h.exists_pair
  obtain ⟨E, _, hE, hle⟩ := exists_condensable_of_isRelativeCenter k hZ₁
  have hL : IsCondensable k ((F' ⋙ ι).obj E) := isCondensable_map E k (F' ⋙ ι) hE
  have := hL.1
  have hFL : ∀ X, Centralize ((F ⋙ ι).obj X) ((F' ⋙ ι).obj E) := fun X => (hF X E).map ι
  obtain ⟨U, R, _, hR⟩ := CentralMod.exists_component k ((F' ⋙ ι).obj E) hL
  let Φ : P.Obj ⥤ DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    CentralMod.central (F ⋙ ι) hFL ⋙ componentCenter R
  have hm := essImage_emb_eq_mugerCenter P
  have hZ := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
  have : Simple (𝟙_ (DrinfeldCenter
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)) := IsFusion.simple_unit k _
  have := full_of_superVec_center (P.emb ⋙ Φ)
  have : Φ.Full := full_of_essImage_eq_mugerCenter k Φ P.emb hm
  have : Φ.Faithful := faithful_of_monoidal k Φ (id_nonzero _)
  refine isRelativeCenter_of_fullyFaithful k P.emb hm.le Φ (le_antisymm
    (two_mul_FPdimCat_le_of_fullyFaithful P.emb hm.le Φ) ?_)
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hl : FPdim ((F' ⋙ ι).obj E) = FPdim E := by
    let _ := IsLocallyFinite.toAbelian k (DrinfeldCenter A)
    let _ := IsLocallyFinite.toAbelian k Z₁.Obj
    have := preservesFiniteLimits_of_isSemisimple k (F' ⋙ ι)
    have := preservesFiniteColimits_of_isSemisimple k (F' ⋙ ι)
    exact FrobeniusPerron.FPdim_map_obj k k (F' ⋙ ι) E
  have hpos : 0 < FPdim E ^ 2 := by linarith [one_le_FPdimCat_of_isFusion k Z₁.Obj]
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← mul_pow, ← hl, hR, ← hA, h.two_mul_FPdimCat k, hl]
  nlinarith [one_le_FPdimCat_of_isFusion k P.Obj]

end SuperBraidedFusionCat

variable {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {e : (SuperVec k).1 ⥤ A} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {e' : (SuperVec k).1 ⥤ B} [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- An embedding of `sVec` is additive for the reversed braiding as well. -/
local instance : (RevBraided.superEmb e').Additive := inferInstanceAs e'.Additive

/-- An embedding of `sVec` is linear for the reversed braiding as well. -/
local instance : (RevBraided.superEmb e').Linear k := inferInstanceAs (e'.Linear k)

/-- An embedding of `sVec` is full for the reversed braiding as well. -/
local instance : (RevBraided.superEmb e').Full := inferInstanceAs e'.Full

/-- An embedding of `sVec` is faithful for the reversed braiding as well. -/
local instance : (RevBraided.superEmb e').Faithful := inferInstanceAs e'.Faithful

open SuperBraidedFusionCat in
/-- **Witt equivalence over super vector spaces through a relative centre.**  Let the Müger centres
of `A` and `B` be the category `sVec` of super vector spaces, and let `P` be a tensor product over
`sVec` of `A` and the reverse of `B`, with any embedding of `sVec` in its Müger centre.  Then `A`
and `B` are Witt equivalent over `sVec` exactly when `P` is, as a braided fusion category over
`sVec`, the relative centre of a fusion category over `sVec`. -/
theorem isSuperWittEquivalent_iff_isRelativeCenter (he : e.essImage = mugerCenter A)
    (he' : e'.essImage = mugerCenter B) {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    [MonoidalCategory P] [BraidedCategory P]
    (hP : IsSuperTensorProduct k e (RevBraided.superEmb e') P) (g : (SuperVec k).1 ⥤ P) [g.Braided]
    [g.Additive] [g.Linear k] [g.Full] [g.Faithful] (hg : g.essImage ≤ mugerCenter P) :
    IsSuperWittEquivalent k e e' ↔ IsRelativeCenter k g := by
  obtain ⟨A₀, hA⟩ := exists_isBraidedEquivalent_superBraidedFusionCat he
  obtain ⟨B₀, hB⟩ := exists_isBraidedEquivalent_superBraidedFusionCat he'
  obtain ⟨P₀, hP₀⟩ := exists_isSuperTensorProduct A₀ B₀.reverse
  obtain ⟨P₁, hP₁⟩ := exists_isSuperTensorProduct B₀ B₀.reverse
  obtain ⟨Q, _, _, _, _, _, -, hQ⟩ := exists_isSuperTensorProduct_of_fusion k B₀.reverse.emb e
    (essImage_emb_eq_mugerCenter B₀.reverse).le he.le
  have : IsFusion k P := hP.isFusion k
  have hPP : IsBraidedEquivalent k P₀.Obj P :=
    (hP₀.isBraidedEquivalent (essImage_emb_eq_mugerCenter A₀) he hQ.swap hA).trans
      (hQ.isBraidedEquivalent (essImage_emb_eq_mugerCenter B₀.reverse)
        (RevBraided.essImage_superEmb_eq_mugerCenter he') hP.swap hB.reverse)
  rw [isSuperWittEquivalent_iff_superClass_eq he he' hA hB,
    ← mul_left_inj (superClass B₀.reverse), ← superClass_eq_mul hP₀, ← superClass_eq_mul hP₁,
    superClass_eq_one (SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hP₁)]
  exact ⟨fun h => (isRelativeCenter_of_superClass_eq_one h).of_isBraidedEquivalent hPP
      (essImage_emb_eq_mugerCenter P₀) hg,
    fun h => superClass_eq_one (C := P₀) (h.of_isBraidedEquivalent hPP.symm
      h.essImage_eq_mugerCenter (essImage_emb_eq_mugerCenter P₀).le)⟩

end TensorCat
