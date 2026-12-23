import Canon.Lemmas.FurtherTheorems.RelativeProduct.Dimension
import Canon.Lemmas.FurtherTheorems.RelativeProduct.ThreeFactors
import Canon.Lemmas.ModularExtension.Minimal.Model
import Canon.Lemmas.ModularExtension.Relative.CanonicalFrame
import Canon.Lemmas.ModularExtension.Relative.Centralizing
import Canon.Lemmas.ModularExtension.Relative.DimensionCriterion
import Canon.Lemmas.ModularExtension.Relative.Recognition
import Canon.Lemmas.ModularExtension.Relative.RevLift
import Canon.StandardForms.GaloisSignature

/-!
# Relative products of minimal extensions exist

Let `C` be a braided fusion category over `ℂ` with Müger centre `E`.  A minimal extension of `C` and
a minimal extension of `E` have a relative product over `E`, and it is a minimal extension of `C`
(`FurtherTheorems.exists_isRelativeProduct`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat TensorCat.LocalMod FurtherTheorems.RelativeProduct

universe v u₀ u u₁ u₂

namespace FurtherTheorems

section Free

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {P : Type (max 1 u₁ u₂)} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (η : E ⥤ C) [η.Braided] [η.Additive] [η.Linear ℂ]
  (ι : C ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full]
  (T : M × N ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
  (hd : ∀ c, Centralize ((ι ⋙ fstFunctor T).obj c) (glue (η ⋙ ι) κ T))

/-- The free local modules over the canonical algebra are full and faithful on `C`. -/
theorem full_and_faithful_freeFunctor_glue :
    (freeFunctor (ι ⋙ fstFunctor T) hd).Full ∧ (freeFunctor (ι ⋙ fstFunctor T) hd).Faithful := by
  have hA := (isCondensable_glue (η ⋙ ι) κ T hb.out).2.1
  obtain ⟨i, -⟩ := freeFunctor_revLift (ι ⋙ fstFunctor T) hd hA
  let K : M ⥤ ProjMod (glue (η ⋙ ι) κ T) :=
    fstFunctor T ⋙ ProjMod.central _ ⋙ DrinfeldCenter.forget _
  let R := RevBraided.toRev (freeFunctor (ι ⋙ fstFunctor T) hd)
  let L := revLift hA ⋙ DrinfeldCenter.forget _
  obtain ⟨-, -, h1, h2⟩ :=
    canonicalAlgebra.isCentralEmbedding_fst (RevBraided.toRev (η ⋙ ι)) κ (revRev T)
  have : K.Full := h1
  have : K.Faithful := h2
  have : L.Faithful := (revLift_embedding hA).faithful
  let i' : ι ⋙ K ≅ R ⋙ L := i
  have : (R ⋙ L).Full := .of_iso i'
  have : (R ⋙ L).Faithful := .of_iso i'
  exact ⟨show R.Full from .of_comp_faithful R L, show R.Faithful from .of_comp R L⟩

end Free

open StandardForms.GaloisSignature in
/-- **Relative products exist.**  A minimal extension of `C` and a minimal extension of its Müger
centre `E` have a relative product over `E` that is a minimal extension of `C`. -/
theorem exists_isRelativeProduct {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] {η : E ⥤ C} [η.Braided]
    (hη : IsBraidedFusionOver ℂ η) (E₁ : MinimalExtension C) (E₂ : MinimalExtension E) :
    ∃ E₃ : MinimalExtension C, IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) := by
  obtain ⟨_, _, _, _, _, _, h⟩ := id hη
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  have hM := E₁.isMinimalExtension.hasTrivialMugerCenter
  have hN := E₂.isMinimalExtension.hasTrivialMugerCenter
  obtain ⟨P, _, _, _, _, _, _, T, _, hT, hb, hP⟩ := exists_isDeligneProduct hM hN
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  have : MonoidalPreadditive P := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ P := IsMultitensor.monoidalLinear
  have := IsMultitensor.hasCoequalizers ℂ P
  have := IsMultitensor.preservesColimits_tensorLeft ℂ (C := P)
  have := IsMultitensor.preservesColimits_tensorRight ℂ (C := P)
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have hd (c : C) : Centralize ((E₁.ι ⋙ fstFunctor T).obj c) (glue (η ⋙ E₁.ι) E₂.ι T) :=
    have hb' : IsProdBraided (revRev T) := hb
    canonicalAlgebra.centralize_fst (RevBraided.toRev (η ⋙ E₁.ι)) E₂.ι hb' fun b =>
      Centralize.map E₁.ι ((h ▸ η.obj_mem_essImage b : mugerCenter C (η.obj b)) c trivial).symm
  have hA := isCondensable_glue (η ⋙ E₁.ι) E₂.ι T hb
  have := LocalMod.isFusion_of_isNondegenerate ℂ hP hA
  obtain ⟨_, _⟩ := full_and_faithful_freeFunctor_glue η E₁.ι E₂.ι T hd
  have hj : IsMinimalExtension (freeFunctor (E₁.ι ⋙ fstFunctor T) hd) := by
    have h1 := (isMinimalExtension_iff_FPdimCat_eq η h.symm E₁.ι hM).1 E₁.isMinimalExtension
    have h2 := (isMinimalExtension_iff_FPdimCat_eq (𝟭 E) (mugerCenter_eq_essImage_id E) E₂.ι hN).1
      E₂.isMinimalExtension
    have h3 := LocalMod.FPdimCat_mul_FPdim_sq ℂ hP hA
    rw [FPdim_eq_of_isGluingAlgebra (η ⋙ E₁.ι) E₂.ι T hT (isGluingAlgebra_glue _ _ _),
      hT.FPdimCat_eq_mul, h1, h2] at h3
    rw [isMinimalExtension_iff_FPdimCat_eq η h.symm _ (LocalMod.hasTrivialMugerCenter ℂ hP hA)]
    refine mul_right_cancel₀ (pow_ne_zero 2 (FPdimCat_pos ℂ E).ne') (h3.trans ?_)
    ring
  obtain ⟨E₃, e⟩ := hj.exists_minimalExtension_isEquivalentExtension
  exact ⟨E₃, isRelativeProduct_of_isEquivalentExtension_glue hη E₁.isMinimalExtension
    E₂.isMinimalExtension T hd e.symm⟩

end FurtherTheorems
