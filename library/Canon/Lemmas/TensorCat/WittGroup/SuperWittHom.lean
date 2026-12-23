/-
The homomorphism from the Witt group to the super Witt group.
-/
import Canon.Lemmas.TensorCat.WittGroup.Basic
import Canon.Lemmas.TensorCat.WittGroup.SuperWittMap
import Canon.TensorCat.SuperWittGroup

/-!
# The homomorphism `[C] ↦ [C ⊠ sVec]`

* `TensorCat.exists_superBraidedFusionCat_isSuperization`: every non-degenerate braided fusion
  category has a superization among the braided fusion categories over `sVec`;
* `TensorCat.exists_hom_superWitt`: a homomorphism from the Witt group to the super Witt group
  sends the class of `C` to the class of every superization of `C`.
-/

open CategoryTheory MonoidalCategory

universe v

noncomputable section

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- Every non-degenerate braided fusion category has a superization among the braided fusion
categories over `sVec`. -/
theorem exists_superBraidedFusionCat_isSuperization
    (C : NondegenerateBraidedFusionCat.{v, v} k) :
    ∃ P : SuperBraidedFusionCat.{v, v} k, IsSuperization k C.Obj P.emb := by
  obtain ⟨P, _, _, _, _, _, hP, e, hb, ha, hl, hf, hi, he, hs⟩ :=
    exists_superization k C.Obj (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C)
  exact ⟨⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e, hb, hP,
    ha, hl, hf, hi, he⟩, hs⟩

/-- **The homomorphism to the super Witt group.**  Some homomorphism from the Witt group to the
super Witt group sends the class of every non-degenerate braided fusion category to the class of
each of its superizations. -/
theorem exists_hom_superWitt (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ S : WittGroup.{v, v} k →* SuperWittGroup.{v, v} k,
      ∀ (C : NondegenerateBraidedFusionCat.{v, v} k) (P : SuperBraidedFusionCat.{v, v} k),
        IsSuperization k C.Obj P.emb → S (WittGroup.mk C) = PresentedGroup.of P := by
  let sup : NondegenerateBraidedFusionCat.{v, v} k → SuperBraidedFusionCat.{v, v} k := fun C =>
    (exists_superBraidedFusionCat_isSuperization C).choose
  have hsup : ∀ C, IsSuperization k C.Obj (sup C).emb := fun C =>
    (exists_superBraidedFusionCat_isSuperization C).choose_spec
  have heq : ∀ (C D : NondegenerateBraidedFusionCat.{v, v} k)
      (P Q : SuperBraidedFusionCat.{v, v} k), IsSuperization k C.Obj P.emb →
      IsSuperization k D.Obj Q.emb → IsWittEquivalent k C.Obj D.Obj →
        (PresentedGroup.of P : SuperWittGroup.{v, v} k) = PresentedGroup.of Q :=
    fun C D P Q hP hQ h => mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inl ⟨P, Q,
      isSuperWittEquivalent_of_isWittEquivalent k P.emb Q.emb
        (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C)
        (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj D) hP hQ h, rfl⟩))
  have hmul : ∀ C D X, NondegenerateBraidedFusionCat.IsProduct C D X →
      (PresentedGroup.of (sup X) : SuperWittGroup.{v, v} k) =
        PresentedGroup.of (sup C) * PresentedGroup.of (sup D) := by
    rintro C D X ⟨T, _, hT, hb⟩
    exact mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inr ⟨sup C, sup D, sup X,
      isSuperTensorProduct_of_isSuperization k (sup C).emb (sup D).emb
        (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C)
        (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj D) hT hb (hsup C) (hsup D)
        (hsup X), rfl⟩))
  exact ⟨WittGroup.lift (fun C => PresentedGroup.of (sup C))
    (fun C D h => heq C D _ _ (hsup C) (hsup D) h) hmul,
    fun C P hP => heq C C _ _ (hsup C) hP (WittGroup.mk_eq_mk_iff.1 rfl)⟩

end TensorCat
