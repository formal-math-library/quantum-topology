import Canon.Lemmas.TensorCat.WittGroup.AnisotropicCentralizing
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicExists

/-!
# A Witt class has one completely anisotropic category

* `TensorCat.isBraidedEquivalent_of_isWittEquivalent_of_anisotropic`: two non-degenerate braided
  fusion categories that are Witt equivalent and whose only connected étale algebra is the unit
  object are braided equivalent.
-/

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

universe w v v' u u₁ u₂

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj

section Transfer

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- That the unit is the only connected étale algebra passes to braided equivalent categories. -/
theorem IsBraidedEquivalent.forall_isCondensable_iso_unit (h : IsBraidedEquivalent k C D)
    (hD : ∀ (E : D) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ D))
    (E : C) [MonObj E] (hE : IsCondensable k E) : Nonempty (E ≅ 𝟙_ C) := by
  obtain ⟨F, _, hF, _⟩ := h
  have := hF.additive
  have := hF.linear
  obtain ⟨e⟩ := hD (F.obj E) (isCondensable_map E k F hE)
  exact ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩

/-- That the unit is the only connected étale algebra passes to the reverse braiding. -/
theorem forall_isCondensable_iso_unit_revBraided
    (hC : ∀ (E : C) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C)) (E : RevBraided C)
    [i : MonObj E] (hE : IsCondensable k E) : Nonempty (E ≅ 𝟙_ (RevBraided C)) := by
  let _ : @MonObj C _ _ E := i
  refine @hC E i ⟨⟨?_⟩, hE.2.1, hE.2.2⟩
  exact ((Iso.inv_comp_eq _).1 hE.1.mul_comm).symm

/-- The reverse of the reverse is the category itself. -/
theorem isBraidedEquivalent_revBraided_revBraided :
    IsBraidedEquivalent k C (RevBraided (RevBraided C)) :=
  IsBraidedEquivalent.refl k C

end Transfer

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- Witt equivalence is symmetric. -/
theorem IsWittEquivalent.symm (h : IsWittEquivalent k C D) : IsWittEquivalent k D C := by
  obtain ⟨hC, hD, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, h₁, h₂, h₁₂⟩ := h
  exact ⟨hD, hC, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, h₂, h₁,
    h₁₂.symm⟩

variable [CharZero k]

/-- Two non-degenerate braided fusion categories of the set of representatives that are Witt
equivalent and have no connected étale algebra other than the unit are braided equivalent. -/
theorem NondegenerateBraidedFusionCat.isBraidedEquivalent_of_wittClass_eq [Small.{v} k]
    {C D : NondegenerateBraidedFusionCat.{w, v} k}
    (h : NondegenerateBraidedFusionCat.wittClass C = NondegenerateBraidedFusionCat.wittClass D)
    (hC : ∀ (E : C.Obj) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C.Obj))
    (hD : ∀ (E : D.Obj) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ D.Obj)) :
    IsBraidedEquivalent k C.Obj D.Obj := by
  obtain ⟨-, -, hCM, hDM, P, _, _, _, _, _, T, hTm, hT, hb, A, _, _, _, _, _, _, hA, hPA⟩ :=
    NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittRelated.1 h
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hP : IsFusion k P := hPA.isTensorEquivalent.isFusion_iff.2 hZ
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have := IsMultitensor.monoidalLinear (k := k) (C := P)
  let T' : C.Obj × RevBraided D.Obj ⥤ P := T
  let _ : T'.Monoidal := hTm
  have hT' : IsDeligneProduct k T' := hT
  have hb' : IsProdBraided T' := hb
  obtain ⟨i, _, _, _, j, _, _, _, hij, hd⟩ := exists_braided_pair_of_isDeligneProduct k hT' hb'
  have hdim : FPdimCat k C.Obj * FPdimCat k (RevBraided D.Obj) = FPdimCat k A ^ 2 := by
    rw [← hd, FPdimCat_eq_of_isTensorEquivalent k hPA.isTensorEquivalent,
      DrinfeldCenter.FPdimCat_eq_sq k]
  obtain ⟨F, _, hF, _⟩ := hPA
  have := hF.additive
  have := hF.linear
  exact ((isBraidedEquivalent_revBraided_revBraided (C := D.Obj)).trans
    (isBraidedEquivalent_of_centralizing_of_anisotropic k (i ⋙ F) (j ⋙ F) hC
      (forall_isCondensable_iso_unit_revBraided hD) (fun X Y => (hij X Y).map F) hdim)).symm

/-- **Uniqueness of the completely anisotropic category in a Witt class**
(Davydov–Müger–Nikshych–Ostrik, Theorem 5.13). -/
theorem isBraidedEquivalent_of_isWittEquivalent_of_anisotropic (hC : IsFusion k C)
    (hD : IsFusion k D) (hCM : HasTrivialMugerCenter C) (hDM : HasTrivialMugerCenter D)
    (hCA : ∀ (E : C) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ C))
    (hDA : ∀ (E : D) [MonObj E], IsCondensable k E → Nonempty (E ≅ 𝟙_ D))
    (h : IsWittEquivalent k C D) : IsBraidedEquivalent k C D := by
  obtain ⟨C₀, eC⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hCM
  obtain ⟨D₀, eD⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k D hDM
  have h₀ : IsWittEquivalent k C₀.Obj D₀.Obj :=
    (isWittEquivalent_of_isBraidedEquivalent_small eD.symm
      (isWittEquivalent_of_isBraidedEquivalent_small eC.symm h).symm).symm
  have := NondegenerateBraidedFusionCat.small C₀
  exact eC.trans ((NondegenerateBraidedFusionCat.isBraidedEquivalent_of_wittClass_eq
    (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.2 h₀)
    (fun E _ hE => eC.symm.forall_isCondensable_iso_unit hCA E hE)
    (fun E _ hE => eD.symm.forall_isCondensable_iso_unit hDA E hE)).trans eD.symm)

end TensorCat
