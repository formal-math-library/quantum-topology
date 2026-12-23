import Canon.ModularExtension.MinimalModular
import Canon.ModularExtension.Basic.Sanity
import Canon.TensorCat.GlobalDim.Sanity
import Canon.Lemmas.ModularExtension.MinimalModular
import Canon.Lemmas.ModularExtension.SlightlyDegenerateModels
import Canon.Lemmas.ModularExtension.ThreeFermionToricExtension
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim

/-!
# Tests for minimal modular extensions of a slightly degenerate category

`TensorCat.IsMinimalModularExtension ι` says that the braided functor `ι : C ⥤ M` between
braided fusion categories over the complex numbers includes the slightly degenerate category
`C` in a category `M` with trivial Müger centre and twice the global dimension.

* Examples: the pointed model of super vector spaces, of global dimension `2`, in the toric
  code and in the three fermion category, of global dimension `4`, along the diagonal
  embedding; the product of super vector spaces and the toric code, of global dimension `8`
  and not symmetric, in the square of the toric code and in the product of the three fermion
  category and the toric code, of global dimension `16`.  All four are also minimal extensions
  in the sense of `TensorCat.IsMinimalExtension`, where the size of the extension is fixed by
  a centralizer instead of a dimension.
* Non-examples: the `ℤ/2`-graded vector spaces with the exchange of the factors as braiding in
  the toric code (a full braided embedding in a category with trivial Müger centre and twice
  the dimension, but the smaller category, though degenerate, is not slightly degenerate);
  super vector spaces in the square of the toric code (eight times the dimension); super
  vector spaces in their product with the `ℤ/2`-graded vector spaces (twice the dimension,
  but the Müger centre of the larger category is not trivial); vector spaces in the toric
  code; the identity functor of any category; any functor from a category with trivial
  Müger centre.
* Properties: the smaller category is degenerate, and its transparent fermion is no longer
  transparent in the extension; the dimension of the extension is the product of the
  dimensions of the smaller category and of its Müger centre, a real number at least `2`; the
  extension is strictly larger; the duals chosen do not matter; an extension of the model of
  super vector spaces has global dimension `4`.
-/

namespace TensorCat

namespace MinimalModularExtensionSanity

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

/-! ### The predicate and its properties -/

section General

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M]
  [IsFusion ℂ M]

/-- The global dimension of a minimal modular extension is a real number, at least `2`, and
that of the smaller category is half of it. -/
theorem exists_globalDim_eq (ι : C ⥤ M) [ι.Braided] (h : IsMinimalModularExtension ι) :
    ∃ r : ℝ, 2 ≤ r ∧ globalDim ℂ M = r ∧ globalDim ℂ C = r / 2 := by
  obtain ⟨s, hs, hC⟩ := GlobalDimSanity.globalDim_complex_ge_one (C := C)
  refine ⟨2 * s, by linarith, ?_, ?_⟩
  · rw [h.globalDim_eq, hC]
    push_cast
    ring
  · rw [hC]
    push_cast
    ring

/-- The dimension condition in the form that holds for the extensions of any degenerate
category: the global dimension of a minimal modular extension is the product of the global
dimensions of the smaller category and of its Müger centre, the latter being `2`. -/
theorem globalDim_eq_mul_globalDim_mugerCenter (ι : C ⥤ M) [ι.Braided]
    (h : IsMinimalModularExtension ι) :
    globalDim ℂ (mugerCenter C).FullSubcategory = 2 ∧
      globalDim ℂ M = globalDim ℂ C * globalDim ℂ (mugerCenter C).FullSubcategory := by
  have h2 := h.isSlightlyDegenerate.globalDim_mugerCenter
  exact ⟨h2, by rw [h.globalDim_eq, h2, mul_comm]⟩

/-- The smaller category of a minimal modular extension is degenerate: its Müger centre is
not trivial. -/
theorem not_hasTrivialMugerCenter_source (ι : C ⥤ M) [ι.Braided]
    (h : IsMinimalModularExtension ι) : ¬ HasTrivialMugerCenter C :=
  h.isSlightlyDegenerate.not_hasTrivialMugerCenter two_ne_zero

/-- A braided fusion category with trivial Müger centre has no minimal modular extension in
this sense: no functor from it is one. -/
theorem not_isMinimalModularExtension_of_hasTrivialMugerCenter (hC : HasTrivialMugerCenter C)
    (ι : C ⥤ M) [ι.Braided] : ¬ IsMinimalModularExtension ι := fun h =>
  not_hasTrivialMugerCenter_source ι h hC

/-- The smaller category of a minimal modular extension has a transparent fermion, an object
that centralizes the whole category and has self-braiding `-𝟙`, and the extension makes it
visible: its image is not transparent in the larger category. -/
theorem exists_fermion_not_mugerCenter_map (ι : C ⥤ M) [ι.Braided]
    (h : IsMinimalModularExtension ι) :
    ∃ δ : C, mugerCenter C δ ∧ (β_ δ δ).hom = -𝟙 (δ ⊗ δ) ∧ ¬ mugerCenter M (ι.obj δ) := by
  have := h.additive
  exact h.isSlightlyDegenerate.exists_fermion_not_mugerCenter_map h.hasTrivialMugerCenter ι

/-- A minimal modular extension is strictly larger than the category it extends: the inclusion
is not essentially surjective, since an equivalence would preserve the global dimension. -/
theorem not_essSurj (ι : C ⥤ M) [ι.Braided] (h : IsMinimalModularExtension ι) : ¬ ι.EssSurj := by
  intro hι
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  have : ι.IsEquivalence := { }
  obtain ⟨s, hs, hC⟩ := GlobalDimSanity.globalDim_complex_ge_one (C := C)
  have h1 := h.globalDim_eq
  rw [globalDim_eq_of_equivalence ℂ ι, hC] at h1
  have h2 : s = 2 * s := by exact_mod_cast h1
  linarith

/-- No braided fusion category is a minimal modular extension of itself. -/
theorem not_isMinimalModularExtension_id : ¬ IsMinimalModularExtension (𝟭 C) := fun h =>
  not_essSurj (𝟭 C) h inferInstance

/-- Link with `TensorCat.IsMinimalExtension`, where the size of the extension is fixed by a
centralizer: a minimal modular extension is a minimal extension in that sense exactly when the
centralizer of the image of the Müger centre is the image. -/
theorem isMinimalExtension_iff_of_isMinimalModularExtension (ι : C ⥤ M) [ι.Braided]
    (h : IsMinimalModularExtension ι) :
    IsMinimalExtension ι ↔ centralizer ((mugerCenter C).map ι) = ι.essImage :=
  ⟨fun h' => h'.centralizer_map_mugerCenter,
    fun h' => ⟨inferInstance, h.hasTrivialMugerCenter, h.additive, h.linear, h.full, h.faithful,
      h'⟩⟩

end General

/-! ### The choice of duals -/

section Duals

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] [IsFusion ℂ M]

/-- The duals chosen in the two categories do not matter: the predicate for two structures of
right duals on each category is the same. -/
theorem isMinimalModularExtension_iff_of_rightRigidCategory (ι : C ⥤ M) [ι.Braided]
    (R₁ R₁' : RightRigidCategory C) (R₂ R₂' : RightRigidCategory M) :
    @IsMinimalModularExtension C _ _ _ _ _ R₁ _ M _ _ _ _ _ R₂ _ ι _ ↔
      @IsMinimalModularExtension C _ _ _ _ _ R₁' _ M _ _ _ _ _ R₂' _ ι _ := by
  suffices key : ∀ (S₁ S₁' : RightRigidCategory C) (S₂ S₂' : RightRigidCategory M),
      @IsMinimalModularExtension C _ _ _ _ _ S₁ _ M _ _ _ _ _ S₂ _ ι _ →
        @IsMinimalModularExtension C _ _ _ _ _ S₁' _ M _ _ _ _ _ S₂' _ ι _ from
    ⟨key _ _ _ _, key _ _ _ _⟩
  intro S₁ S₁' S₂ S₂' h
  obtain ⟨hs, hMu, ha, hl, hf, hfa, hd⟩ := h
  refine @IsMinimalModularExtension.mk C _ _ _ _ _ S₁' _ M _ _ _ _ _ S₂' _ ι _ hs hMu ha hl hf
    hfa ?_
  rw [GlobalDimSanity.globalDim_eq_of_rightRigidCategory ℂ S₂' S₂,
    GlobalDimSanity.globalDim_eq_of_rightRigidCategory ℂ S₁' S₁]
  exact hd

end Duals

/-! ### The pointed models -/

section Models

open VecG groupCohomology

/-- The two smaller categories of the examples are of the source's kind: the pointed model of
super vector spaces, of global dimension `2`, and its product with the toric code, of global
dimension `8`, are slightly degenerate. -/
theorem isSlightlyDegenerate_sVec_sVecToric :
    (IsSlightlyDegenerate ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ∧
        globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) = 2) ∧
      IsSlightlyDegenerate ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) ∧
      globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) = 8 :=
  ⟨⟨isSlightlyDegenerate_sVec ℂ, globalDim_sVec⟩,
    isSlightlyDegenerate_sVecToric ℂ two_ne_zero, globalDim_sVecToric⟩

/-- The toric code, of global dimension `4`, is a minimal modular extension of the model of
super vector spaces along the diagonal embedding. -/
theorem isMinimalModularExtension_sVecToToric :
    IsMinimalModularExtension (pushforward (sVecToToric ℂ).toCocycleHom) where
  isSlightlyDegenerate := isSlightlyDegenerate_sVec ℂ
  hasTrivialMugerCenter := isUnitaryModular_toric.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToToric_full ℂ
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_toric, globalDim_sVec]
    norm_num

/-- The three fermion category, of global dimension `4`, is a minimal modular extension of the
model of super vector spaces along the diagonal embedding. -/
theorem isMinimalModularExtension_sVecToThreeFermion :
    IsMinimalModularExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom) where
  isSlightlyDegenerate := isSlightlyDegenerate_sVec ℂ
  hasTrivialMugerCenter := isUnitaryModular_threeFermion.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToThreeFermion_full ℂ
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_threeFermion, globalDim_sVec]
    norm_num

/-- The square of the toric code, of global dimension `16`, is a minimal modular extension of
the product of super vector spaces and the toric code, a slightly degenerate category of
global dimension `8` that is not symmetric, along the embedding `(a, b, c) ↦ (a, a, b, c)`. -/
theorem isMinimalModularExtension_sVecToricToToricSq :
    IsMinimalModularExtension (pushforward (sVecToricToToricSq ℂ).toCocycleHom) where
  isSlightlyDegenerate := isSlightlyDegenerate_sVecToric ℂ two_ne_zero
  hasTrivialMugerCenter := isUnitaryModular_toricSq.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToricToToricSq_full ℂ
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_toricSq, globalDim_sVecToric]
    norm_num

/-- The product of the three fermion category and the toric code, of global dimension `16`, is
another minimal modular extension of the product of super vector spaces and the toric
code. -/
theorem isMinimalModularExtension_sVecToricToThreeFermionToric :
    IsMinimalModularExtension (pushforward (sVecToricToThreeFermionToric ℂ).toCocycleHom) where
  isSlightlyDegenerate := isSlightlyDegenerate_sVecToric ℂ two_ne_zero
  hasTrivialMugerCenter := isUnitaryModular_threeFermionToric.hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToricToThreeFermionToric_full ℂ
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_eq_card, globalDim_sVecToric]
    simp
    norm_num

/-- The four extensions are also minimal extensions in the sense of
`TensorCat.IsMinimalExtension`: the image is the centralizer of the image of the Müger
centre. -/
theorem isMinimalExtension_models :
    (IsMinimalExtension (pushforward (sVecToToric ℂ).toCocycleHom) ∧
        IsMinimalExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom)) ∧
      IsMinimalExtension (pushforward (sVecToricToToricSq ℂ).toCocycleHom) ∧
      IsMinimalExtension (pushforward (sVecToricToThreeFermionToric ℂ).toCocycleHom) :=
  ⟨⟨VecG.isMinimalExtension_sVecToToric, VecG.isMinimalExtension_sVecToThreeFermion⟩,
    isMinimalExtension_sVecToricToToricSq, isMinimalExtension_sVecToricToThreeFermionToric⟩

/-- A minimal modular extension of the model of super vector spaces has global dimension
`4`. -/
theorem globalDim_eq_four {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]
    (ι : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) ⥤ M) [ι.Braided]
    (h : IsMinimalModularExtension ι) : globalDim ℂ M = 4 := by
  rw [h.globalDim_eq, globalDim_sVec]
  norm_num

/-- The embedding along the first factor of the `ℤ/2`-graded vector spaces with the exchange
of the factors as braiding in the toric code is a braided full embedding of a degenerate
category in a category with trivial Müger centre and twice the dimension, but not a minimal
modular extension: the smaller category is not slightly degenerate, its transparent line of
degree `1` having trivial self-braiding. -/
theorem not_isMinimalModularExtension_repToToric :
    (pushforward (repToToric ℂ).toCocycleHom).Full ∧
      ¬ HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) ∧
      HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ∧
      globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) =
        2 * globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
          (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) ∧
      ¬ IsMinimalModularExtension (pushforward (repToToric ℂ).toCocycleHom) := by
  refine ⟨pushforward_full _ (repToToric_injective ℂ), not_hasTrivialMugerCenter_one,
    isUnitaryModular_toric.hasTrivialMugerCenter, ?_, fun h =>
      not_isSlightlyDegenerate_one ℂ two_ne_zero _ h.isSlightlyDegenerate⟩
  rw [globalDim_toric, globalDim_two]
  norm_num

/-- The embedding `a ↦ (a, a, 0, 0)` of super vector spaces in the square of the toric code
is a braided full embedding of a slightly degenerate category in a category with trivial
Müger centre, but not a minimal modular extension: the square of the toric code has eight
times the dimension of super vector spaces. -/
theorem not_isMinimalModularExtension_sVecToToricSq :
    (pushforward (sVecToToricSq ℂ).toCocycleHom).Full ∧
      HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))) ∧
      ¬ IsMinimalModularExtension (pushforward (sVecToToricSq ℂ).toCocycleHom) := by
  refine ⟨pushforward_full _ (sVecToToricSq_injective ℂ),
    isUnitaryModular_toricSq.hasTrivialMugerCenter, fun h => ?_⟩
  have h1 := h.globalDim_eq
  rw [globalDim_toricSq, globalDim_sVec] at h1
  norm_num at h1

/-- The embedding of super vector spaces as the first factor of their product with the
`ℤ/2`-graded vector spaces is a braided full embedding of a slightly degenerate category in a
fusion category of twice the dimension, but not a minimal modular extension: the Müger centre
of the larger category, which is symmetric, is not trivial. -/
theorem not_isMinimalModularExtension_sVecToSVecRep :
    (pushforward (sVecToSVecRep ℂ).toCocycleHom).Full ∧
      globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) =
        2 * globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ∧
      ¬ IsMinimalModularExtension (pushforward (sVecToSVecRep ℂ).toCocycleHom) := by
  refine ⟨pushforward_full _ (sVecToSVecRep_injective ℂ), ?_, fun h =>
    not_hasTrivialMugerCenter_sVecRep h.hasTrivialMugerCenter⟩
  rw [globalDim_sVecRep, globalDim_sVec]
  norm_num

/-- The inclusion of vector spaces in the toric code is a braided full embedding in a category
with trivial Müger centre, but not a minimal modular extension: vector spaces have trivial
Müger centre, and the toric code has four times their dimension. -/
theorem not_isMinimalModularExtension_vecToToric :
    (pushforward (AbelianCocycleHom.ofSubsingleton (1 : mulAbelianCocycles₃ Unit ℂˣ)
        (toricCocycle ℂ)).toCocycleHom).Full ∧
      HasTrivialMugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ∧
      ¬ IsMinimalModularExtension (pushforward (AbelianCocycleHom.ofSubsingleton
        (1 : mulAbelianCocycles₃ Unit ℂˣ) (toricCocycle ℂ)).toCocycleHom) := by
  refine ⟨pushforward_full_ofSubsingleton _ _, isUnitaryModular_toric.hasTrivialMugerCenter,
    fun h => ?_⟩
  have h1 := h.globalDim_eq
  rw [globalDim_toric, globalDim_unit] at h1
  norm_num at h1

end Models

end MinimalModularExtensionSanity

end TensorCat
