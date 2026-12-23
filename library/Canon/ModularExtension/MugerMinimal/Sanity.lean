import Canon.ModularExtension.MugerMinimal
import Canon.ModularExtension.MinimalModular.Sanity
import Canon.Lemmas.ModularExtension.MugerMinimal
import Canon.CategoryTheory.Monoidal.Fusion.QuasiFrobenius
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Widening.ExampleThreeFermion

/-!
# Tests for minimal modular extensions of unitary pre-modular categories

`TensorCat.IsUnitaryMinimalModularExtension ι` says that the braided functor `ι : C ⥤ M` from
a unitary pre-modular category is a `ℂ`-linear full embedding in a unitary modular category
`M` with `dim M = dim C · dim Z₂(C)`.

* The dimension of the Müger centre: it is the sum of the squares of the dimensions of the
  transparent simple objects, it is `1` when the Müger centre is trivial and `dim C` when `C`
  is symmetric; so the extension of a symmetric category has dimension `(dim C)²`, and a
  category is a minimal modular extension of itself exactly when it is modular.
* Examples: the trivially braided category of the cyclic group of order `5` in two modular
  categories of the cyclic group of order `25`, of dimension `25 = 5 · 5`; super vector spaces
  in the toric code and in the three fermion category, of dimension `4 = 2 · 2`.
* Non-examples: vector spaces in the toric code (the dimension is too large), the two lines of
  the `ℤ/2`-graded vector spaces sent to the unit object of the toric code (not full), super
  vector spaces in their product with the representations of `ℤ/2` (the right dimension, but
  the larger category is not modular), and the identity functor of super vector spaces.
* Links: with `TensorCat.IsMinimalModularExtension`, the notion for a slightly degenerate
  category, where the factor is `2`; with `TensorCat.IsMinimalExtension`, where the size is
  fixed by a centralizer; with the older `CategoryTheory.Functor.IsMinimalModularExtension`.
-/

namespace TensorCat

namespace UnitaryMinimalModularExtensionSanity

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

/-! ### The dimension condition -/

section General

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryBraidedFusion C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]
  [DaggerCategory M]

/-- The three dimensions of a minimal modular extension are real numbers, at least `1`; so the
extension is at least as large as the category it extends. -/
theorem exists_globalDim_eq (ι : C ⥤ M) [ι.Braided] (h : IsUnitaryMinimalModularExtension ι) :
    ∃ r s : ℝ, 1 ≤ r ∧ 1 ≤ s ∧ globalDim ℂ C = r ∧
      globalDim ℂ (mugerCenter C).FullSubcategory = s ∧ globalDim ℂ M = (r * s : ℝ) := by
  have := isFusion_mugerCenter ℂ (C := C)
  obtain ⟨r, hr, hC⟩ := GlobalDimSanity.globalDim_complex_ge_one (C := C)
  obtain ⟨s, hs, hZ⟩ :=
    GlobalDimSanity.globalDim_complex_ge_one (C := (mugerCenter C).FullSubcategory)
  refine ⟨r, s, hr, hs, hC, hZ, ?_⟩
  rw [h.globalDim_eq, hC, hZ]
  push_cast
  rfl

/-- With pre-modular structures `θ` on `C` and `θ'` on `M`, the dimension condition is the
source's equation between sums of squares of dimensions of simple objects: the sum over `M`
is the product of the sum over `C` and the sum over the transparent simple objects of `C`. -/
theorem premodularDim_eq (ι : C ⥤ M) [ι.Braided] (h : IsUnitaryMinimalModularExtension ι)
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular ℂ θ) {θ' : 𝟭 M ≅ 𝟭 M} (hθ' : IsPremodular ℂ θ') :
    premodularDim ℂ θ' = premodularDim ℂ θ *
      ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, ribbonScalarDim ℂ θ a.1.out ^ 2 := by
  rw [← hθ'.2.globalDim_eq_premodularDim ℂ, ← hθ.2.globalDim_eq_premodularDim ℂ,
    ← hθ.2.globalDim_mugerCenter_eq_finsum ℂ]
  exact h.globalDim_eq

/-- A minimal modular extension of a symmetric category, one in which every object is
transparent, has the square of its dimension. -/
theorem globalDim_eq_sq_of_mugerCenter_eq_top (ι : C ⥤ M) [ι.Braided]
    (h : IsUnitaryMinimalModularExtension ι) (hC : mugerCenter C = ⊤) :
    globalDim ℂ M = globalDim ℂ C ^ 2 := by
  rw [h.globalDim_eq, globalDim_mugerCenter_of_eq_top ℂ hC, sq]

/-- A minimal modular extension of a category with trivial Müger centre has the dimension of
the category. -/
theorem globalDim_eq_of_hasTrivialMugerCenter (ι : C ⥤ M) [ι.Braided]
    (h : IsUnitaryMinimalModularExtension ι) (hC : HasTrivialMugerCenter C) :
    globalDim ℂ M = globalDim ℂ C := by
  rw [h.globalDim_eq, globalDim_mugerCenter_of_hasTrivialMugerCenter ℂ hC, mul_one]

/-- A unitary pre-modular category is a minimal modular extension of itself, by the identity
functor, exactly when it is a unitary modular category. -/
theorem isUnitaryMinimalModularExtension_id_iff :
    IsUnitaryMinimalModularExtension (𝟭 C) ↔ IsUnitaryModular C :=
  ⟨fun h => h.isUnitaryModular, fun h =>
    { isUnitaryModular := h
      additive := inferInstance
      linear := inferInstance
      full := inferInstance
      faithful := inferInstance
      globalDim_eq := by
        rw [globalDim_mugerCenter_of_hasTrivialMugerCenter ℂ h.hasTrivialMugerCenter,
          mul_one] }⟩

/-- Link with `TensorCat.IsMinimalModularExtension`, the notion for a slightly degenerate
category `C`, whose Müger centre has dimension `2`: for such a `C` and a unitary braided
fusion category `M` the two notions agree. -/
theorem isUnitaryMinimalModularExtension_iff_isMinimalModularExtension
    [IsUnitaryBraidedFusion M] (ι : C ⥤ M) [ι.Braided] (hC : IsSlightlyDegenerate ℂ C) :
    IsUnitaryMinimalModularExtension ι ↔ IsMinimalModularExtension ι :=
  have h2 : globalDim ℂ (mugerCenter C).FullSubcategory = 2 := hC.globalDim_mugerCenter
  ⟨fun h => ⟨hC, h.isUnitaryModular.hasTrivialMugerCenter, h.additive, h.linear,
      h.full, h.faithful, by rw [h.globalDim_eq, h2, mul_comm]⟩,
    fun h => ⟨⟨h.hasTrivialMugerCenter⟩, h.additive, h.linear, h.full, h.faithful,
      by rw [h.globalDim_eq, h2, mul_comm]⟩⟩

/-- Link with `TensorCat.IsMinimalExtension`, where the size of the extension is fixed by a
centralizer: a minimal modular extension is a minimal extension in that sense exactly when
the centralizer of the image of the Müger centre is the image. -/
theorem isMinimalExtension_iff_of_isUnitaryMinimalModularExtension (ι : C ⥤ M) [ι.Braided]
    (h : IsUnitaryMinimalModularExtension ι) :
    IsMinimalExtension ι ↔ centralizer ((mugerCenter C).map ι) = ι.essImage :=
  ⟨fun h' => h'.centralizer_map_mugerCenter,
    fun h' => ⟨inferInstance, h.isUnitaryModular.hasTrivialMugerCenter, h.additive, h.linear,
      h.full, h.faithful, h'⟩⟩

end General

/-! ### The choice of duals -/

section Duals

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M] [DaggerCategory M]

/-- The duals chosen in the two categories do not matter: the predicate for two structures of
right duals on each category is the same. -/
theorem isUnitaryMinimalModularExtension_iff_of_rightRigidCategory (ι : C ⥤ M) [ι.Braided]
    (R₁ R₁' : RightRigidCategory C) (R₂ R₂' : RightRigidCategory M) :
    @IsUnitaryMinimalModularExtension C _ _ _ _ _ R₁ _ _ _ M _ _ _ _ _ R₂ _ _ ι _ ↔
      @IsUnitaryMinimalModularExtension C _ _ _ _ _ R₁' _ _ _ M _ _ _ _ _ R₂' _ _ ι _ := by
  have := isFusion_mugerCenter ℂ (C := C)
  suffices key : ∀ (S₁ S₁' : RightRigidCategory C) (S₂ S₂' : RightRigidCategory M),
      @IsUnitaryMinimalModularExtension C _ _ _ _ _ S₁ _ _ _ M _ _ _ _ _ S₂ _ _ ι _ →
        @IsUnitaryMinimalModularExtension C _ _ _ _ _ S₁' _ _ _ M _ _ _ _ _ S₂' _ _ ι _ from
    ⟨key _ _ _ _, key _ _ _ _⟩
  intro S₁ S₁' S₂ S₂' h
  obtain ⟨hM, ha, hl, hf, hfa, hd⟩ := h
  refine @IsUnitaryMinimalModularExtension.mk C _ _ _ _ _ S₁' _ _ _ M _ _ _ _ _ S₂' _ _ ι _
    hM ha hl hf hfa ?_
  rw [globalDim_eq_of_rightRigidCategory ℂ S₂' S₂, globalDim_eq_of_rightRigidCategory ℂ S₁' S₁,
    globalDim_eq_of_rightRigidCategory ℂ
      (@mugerCenter_rightRigidCategory C _ _ _ S₁') (@mugerCenter_rightRigidCategory C _ _ _ S₁)]
  exact hd

end Duals

/-! ### The pointed models -/

section Models

open VecG groupCohomology

/-- The source's example of a symmetric category: the trivially braided category of the
cyclic group of order `5`, of dimension `5`, has the pointed modular category of the cyclic
group of order `25`, of dimension `25 = 5 · 5`, as a minimal modular extension, along each of
the two embeddings `j ↦ 5 j` and `j ↦ 10 j`. -/
theorem isUnitaryMinimalModularExtension_rep5To25 {m : ZMod 25} (hm : m = 1 ∨ m = 2) :
    IsUnitaryMinimalModularExtension (pushforward (rep5To25 m).toCocycleHom) where
  isUnitaryModular := inferInstance
  additive := inferInstance
  linear := inferInstance
  full := pushforward_full _ (rep5To25_injective hm)
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_cyclic25, globalDim_five, globalDim_mugerCenter_one]
    norm_num

/-- The toric code, of dimension `4`, is a minimal modular extension of the model of super
vector spaces, of dimension `2` and with Müger centre of dimension `2`, along the diagonal
embedding. -/
theorem isUnitaryMinimalModularExtension_sVecToToric :
    IsUnitaryMinimalModularExtension (pushforward (sVecToToric ℂ).toCocycleHom) where
  isUnitaryModular := inferInstance
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToToric_full ℂ
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_toric, globalDim_sVec, globalDim_mugerCenter_sVec]
    norm_num

/-- The three fermion category, of dimension `4`, is a minimal modular extension of the model
of super vector spaces along the diagonal embedding. -/
theorem isUnitaryMinimalModularExtension_sVecToThreeFermion :
    IsUnitaryMinimalModularExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom) where
  isUnitaryModular := inferInstance
  additive := inferInstance
  linear := inferInstance
  full := pushforward_sVecToThreeFermion_full ℂ
  faithful := inferInstance
  globalDim_eq := by
    rw [globalDim_threeFermion, globalDim_sVec, globalDim_mugerCenter_sVec]
    norm_num

/-- On the extensions of super vector spaces by the toric code and of the cyclic group of
order `5` the three notions of a minimal extension hold together: the dimension form of this
file, the form of `TensorCat.IsMinimalModularExtension` with the factor `2` (for super vector
spaces), and the centralizer form `TensorCat.IsMinimalExtension`. -/
theorem isMinimalExtension_models {m : ZMod 25} (hm : m = 1 ∨ m = 2) :
    (IsUnitaryMinimalModularExtension (pushforward (sVecToToric ℂ).toCocycleHom) ∧
        IsMinimalModularExtension (pushforward (sVecToToric ℂ).toCocycleHom) ∧
        IsMinimalExtension (pushforward (sVecToToric ℂ).toCocycleHom)) ∧
      IsUnitaryMinimalModularExtension (pushforward (rep5To25 m).toCocycleHom) ∧
      IsMinimalExtension (pushforward (rep5To25 m).toCocycleHom) :=
  ⟨⟨isUnitaryMinimalModularExtension_sVecToToric,
      MinimalModularExtensionSanity.isMinimalModularExtension_sVecToToric,
      VecG.isMinimalExtension_sVecToToric⟩,
    isUnitaryMinimalModularExtension_rep5To25 hm, isMinimalExtension_rep5To25 hm⟩

/-- The inclusion of vector spaces in the toric code is a braided full embedding in a unitary
modular category, but not a minimal modular extension: vector spaces have dimension `1` and
trivial Müger centre, and the toric code has dimension `4`. -/
theorem not_isUnitaryMinimalModularExtension_vecToToric :
    (pushforward (AbelianCocycleHom.ofSubsingleton (1 : mulAbelianCocycles₃ Unit ℂˣ)
        (toricCocycle ℂ)).toCocycleHom).Full ∧
      ¬ IsUnitaryMinimalModularExtension (pushforward (AbelianCocycleHom.ofSubsingleton
        (1 : mulAbelianCocycles₃ Unit ℂˣ) (toricCocycle ℂ)).toCocycleHom) := by
  refine ⟨pushforward_full_ofSubsingleton _ _, fun h => ?_⟩
  have h1 := h.globalDim_eq
  rw [globalDim_toric, globalDim_unit, globalDim_mugerCenter_one] at h1
  norm_num at h1

/-- Sending the two lines of the `ℤ/2`-graded vector spaces with trivial braiding to the unit
object of the toric code is a faithful braided functor to a unitary modular category of the
right dimension, `4 = 2 · 2`, but not a minimal modular extension: it is not full. -/
theorem not_isUnitaryMinimalModularExtension_twoToToric :
    (pushforward twoToToric.toCocycleHom).Faithful ∧
      globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) =
        globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle
          (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) *
        globalDim ℂ (mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle
          (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))).FullSubcategory ∧
      ¬ IsUnitaryMinimalModularExtension (pushforward twoToToric.toCocycleHom) := by
  refine ⟨inferInstance, ?_, fun h => not_full_pushforward_twoToToric h.full⟩
  rw [globalDim_toric, globalDim_two, globalDim_mugerCenter_one]
  norm_num

/-- The embedding of super vector spaces as the first factor of their product with the
representations of `ℤ/2` is a braided full embedding in a unitary braided fusion category of
the right dimension, `4 = 2 · 2`, but not a minimal modular extension: the larger category is
not modular. -/
theorem not_isUnitaryMinimalModularExtension_sVecToSVecRep :
    (pushforward (sVecToSVecRep ℂ).toCocycleHom).Full ∧
      globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) =
        globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) *
        globalDim ℂ (mugerCenter
          (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))).FullSubcategory ∧
      ¬ IsUnitaryMinimalModularExtension (pushforward (sVecToSVecRep ℂ).toCocycleHom) := by
  refine ⟨pushforward_full _ (sVecToSVecRep_injective ℂ), ?_, fun h =>
    not_hasTrivialMugerCenter_sVecRep h.isUnitaryModular.hasTrivialMugerCenter⟩
  rw [globalDim_sVecRep, globalDim_sVec, globalDim_mugerCenter_sVec]
  norm_num

/-- The model of super vector spaces is not a minimal modular extension of itself: its
dimension is `2`, and the bound `dim C · dim Z₂(C)` is `4`. -/
theorem not_isUnitaryMinimalModularExtension_id_sVec :
    ¬ IsUnitaryMinimalModularExtension
      (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))) := by
  intro h
  have h1 := h.globalDim_eq
  rw [globalDim_sVec, globalDim_mugerCenter_sVec] at h1
  norm_num at h1

end Models

end UnitaryMinimalModularExtensionSanity

end TensorCat
