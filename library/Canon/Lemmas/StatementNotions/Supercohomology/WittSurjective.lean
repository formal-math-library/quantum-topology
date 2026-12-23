import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Loops
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.TransparentUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.NondegenerateTarget
import Canon.Lemmas.TensorCat.WittGroup.FermionCentralizerClass

/-!
# The Witt group maps onto the super Witt group

Every class of the super Witt group over `ℂ` is that of `C ⊠ sVect` for a non-degenerate braided
fusion category `C`: a minimal non-degenerate extension of a category in the class.

## Main results

* `StatementNotions.exists_isSuperization_of`: the category `C`.
-/

open CategoryTheory MonoidalCategory TensorCat
open FurtherProofs.EmergentFermions

namespace StatementNotions

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- A braided functor from a category over super vector spaces to a braided fusion category is full
and faithful. -/
theorem full_and_faithful_of_emb (D : SuperBraidedFusionCat.{0, 0} ℂ) {M : Type 1}
    [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [IsFusion ℂ M] (F : D.Obj ⥤ M) [F.Braided] [F.Additive] [F.Linear ℂ] : F.Full ∧ F.Faithful := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := SuperVec.isFusion ℂ
  have := IsLocallyFinite.hasKernels ℂ M
  have : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  obtain ⟨⟨t⟩, -, hne⟩ := exists_fermion_of_braided (D.emb ⋙ F) (id_nonzero (𝟙_ M))
  have : Simple ((D.emb ⋙ F).obj ((𝟭 _).obj (SuperVec.fermionLine ℂ))) :=
    simple_of_tensor_self_iso_unit ℂ t
  have : (D.emb ⋙ F).Full := full_of_hom_fermionLine_eq_zero (𝟭 (SuperVec ℂ).1)
    (by
      ext X
      exact ⟨fun _ => (mugerCenter_iff (SuperVec ℂ).1).2 fun Y =>
        SymmetricCategory.symmetry X Y, fun _ => Functor.obj_mem_essImage (𝟭 _) X⟩)
    (fun X => (mugerCenter_iff (SuperVec ℂ).1).2 fun Y => SymmetricCategory.symmetry X Y)
    (D.emb ⋙ F) fun f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hne.elim (asIso f)
  exact ⟨full_of_essImage_eq_mugerCenter ℂ F D.emb
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D), faithful_of_monoidal ℂ F (id_nonzero _)⟩

/-- **The Witt group maps onto the super Witt group.**  Every super Witt class is that of
`C ⊠ sVect` for a non-degenerate braided fusion category `C`. -/
theorem exists_isSuperization_of (x : SuperWittGroup.{0, 0} ℂ) :
    ∃ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ),
      IsSuperization ℂ C.Obj P.emb ∧ (PresentedGroup.of P : SuperWittGroup.{0, 0} ℂ) = x := by
  obtain ⟨D, rfl⟩ := SuperBraidedFusionCat.of_surjective x
  obtain ⟨M, _, _, _, _, _, hM, F, _, _, _, hM', hd⟩ :=
    exists_nondegenerate_of_isSlightlyDegenerate (B := D.Obj)
      (isBraidedEquivalent_mugerCenter_of_essImage ℂ D.emb
        (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D)).symm
  obtain ⟨_, _⟩ := full_and_faithful_of_emb D F
  let C : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hM, hM'⟩
  obtain ⟨P, hP⟩ := exists_superBraidedFusionCat_isSuperization C
  exact ⟨C, P, hP, of_superization_eq_of_fermion_centralizer C P D hP F hd⟩

end StatementNotions
