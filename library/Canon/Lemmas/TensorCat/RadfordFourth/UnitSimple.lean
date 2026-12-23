/-
The unit object of a finite tensor category with scalar endomorphisms is simple.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.ArtinianObject

/-!
# The unit object is simple

In a rigid linear abelian monoidal category, tensoring is exact, and the transpose
`j : 𝟙 ⟶ Xᘁ` of a simple subobject `i : X ⟶ 𝟙` is epi. So `X ⟶ X ⊗ Xᘁ` is an isomorphism and the
coevaluation gives a nonzero endomorphism of the unit that factors through `i`
(`CategoryTheory.IsFiniteTensorCategory.simple_tensorUnit`).
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]

namespace IsFiniteTensorCategory

include k in
/-- In a finite tensor category tensoring on the left preserves monomorphisms and epimorphisms. -/
theorem mono_epi_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (Mono f → Mono (X ◁ f)) ∧ (Epi f → Epi (X ◁ f)) := by
  let : HasRightDual X := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) X).some
  let : HasLeftDual X := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) X).some
  have := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  have := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
  exact ⟨fun _ => (tensorLeft X).map_mono f, fun _ => (tensorLeft X).map_epi f⟩

include k in
/-- In a finite tensor category tensoring on the right preserves monomorphisms and
epimorphisms. -/
theorem mono_epi_whiskerRight {Y Z : C} (f : Y ⟶ Z) (X : C) :
    (Mono f → Mono (f ▷ X)) ∧ (Epi f → Epi (f ▷ X)) := by
  let : HasRightDual X := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) X).some
  let : HasLeftDual X := (IsFiniteTensorCategory.nonempty_hasLeftDual (k := k) X).some
  have := (tensorRightAdjunction X Xᘁ).isLeftAdjoint
  have := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  exact ⟨fun _ => (tensorRight X).map_mono f, fun _ => (tensorRight X).map_epi f⟩

/-- The unit object of a finite tensor category is simple when it is nonzero and its
endomorphisms are the scalars. -/
theorem simple_tensorUnit (h0 : ¬ IsZero (𝟙_ C))
    (hend : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, f = a • 𝟙 (𝟙_ C)) : Simple (𝟙_ C) := by
  have hsimple : ∀ {X : C} (i : X ⟶ 𝟙_ C), Simple X → Mono i → IsIso i := by
    intro X i hX hi
    let : HasRightDual X := (IsFiniteTensorCategory.nonempty_hasRightDual (k := k) X).some
    let j : 𝟙_ C ⟶ Xᘁ := η_ X Xᘁ ≫ i ▷ Xᘁ ≫ (λ_ Xᘁ).hom
    have hj : Epi j := ⟨fun {W} u v h => by
      have key : ∀ w : Xᘁ ⟶ W, j ≫ w = (η_ X Xᘁ ≫ X ◁ w) ≫ i ▷ W ≫ (λ_ W).hom := fun w => by
        simp only [j, Category.assoc]
        rw [whisker_exchange_assoc, MonoidalCategory.leftUnitor_naturality]
      have : Mono (i ▷ W) := (mono_epi_whiskerRight k i W).1 hi
      rw [key, key, cancel_mono] at h
      have h' := congrArg (tensorLeftHomEquiv (𝟙_ C) X Xᘁ W).symm h
      rwa [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
        tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, cancel_epi] at h'⟩
    let φ : X ⟶ X ⊗ Xᘁ := (ρ_ X).inv ≫ X ◁ j
    have hη : η_ X Xᘁ ≠ 0 := fun h => by
      have h1 := ExactPairing.evaluation_coevaluation X Xᘁ
      rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
      apply id_nonzero X
      have h2 := congrArg (fun t => (λ_ X).inv ≫ t ≫ (ρ_ X).hom) h1
      simpa using h2.symm
    have : Epi (X ◁ j) := (mono_epi_whiskerLeft k X j).2 hj
    have : Epi φ := epi_comp _ _
    have hφ : φ ≠ 0 := fun h => by
      apply hη
      refine IsZero.eq_of_tgt ?_ _ _
      rw [IsZero.iff_id_eq_zero, ← cancel_epi φ, Category.comp_id, h, zero_comp]
    have : Mono φ := mono_of_nonzero_from_simple hφ
    have : IsIso φ := isIso_of_mono_of_epi φ
    obtain ⟨a, ha⟩ := hend ((η_ X Xᘁ ≫ inv φ) ≫ i)
    have ha0 : a ≠ 0 := fun h => by
      rw [h, zero_smul, ← zero_comp (f := i), cancel_mono, ← cancel_mono φ, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, zero_comp] at ha
      exact hη ha
    have : IsSplitEpi i := IsSplitEpi.mk'
      ⟨a⁻¹ • (η_ X Xᘁ ≫ inv φ), by rw [Linear.smul_comp, ha, smul_smul, inv_mul_cancel₀ ha0,
        one_smul]⟩
    exact isIso_of_mono_of_isSplitEpi i
  refine ⟨fun {Y} f _ => ⟨fun _ hf => h0 ?_, fun hf0 => ?_⟩⟩
  · subst hf
    exact IsZero.of_epi_zero Y (𝟙_ C)
  · have hY : ¬ IsZero Y := fun h => hf0 (h.eq_of_src f 0)
    have : IsArtinianObject Y :=
      (IsFiniteAbelian.isFiniteLengthObject (k := k) Y).isArtinianObject
    obtain ⟨S, hS⟩ := exists_simple_subobject hY
    have := hsimple (S.arrow ≫ f) hS (mono_comp _ _)
    have : IsSplitEpi f := IsSplitEpi.mk' ⟨inv (S.arrow ≫ f) ≫ S.arrow, by simp⟩
    exact isIso_of_mono_of_isSplitEpi f

end IsFiniteTensorCategory

end CategoryTheory
