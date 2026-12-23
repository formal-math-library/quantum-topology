/-
The Drinfeld centres of two fusion categories inside the centre of their Deligne product.
-/
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.Lemmas.TensorCat.WittRelation.CenterProduct

/-!
# The centre of a Deligne product of fusion categories

Let `T : A × B ⥤ E` exhibit `E` as the Deligne product of two fusion categories over an
algebraically closed field of characteristic zero.

* `TensorCat.DrinfeldCenter.fstEmbedding hT`, `TensorCat.DrinfeldCenter.sndEmbedding hT`: the
  braided functors `X ↦ T (X, 𝟙)` and `Y ↦ T (𝟙, Y)` from `Z(A)` and `Z(B)` to `Z(E)`, with
  centralizing images;
* `TensorCat.DrinfeldCenter.exists_isDeligneProduct_center`: they exhibit `Z(E)` as the braided
  Deligne product `Z(A) ⊠ Z(B)`;
* `TensorCat.exists_fusion_center_isDeligneProduct`: the same with a constructed product.
-/

noncomputable section

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DrinfeldCenter

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] {T : A × B ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T)

/-- The functor `X ↦ T (X, 𝟙)` between the centres. -/
def fstEmbedding : DrinfeldCenter A ⥤ DrinfeldCenter E :=
  fstFunctor (pairFunctor hT)

/-- The functor `Y ↦ T (𝟙, Y)` between the centres. -/
def sndEmbedding : DrinfeldCenter B ⥤ DrinfeldCenter E :=
  sndFunctor (pairFunctor hT)

/-- The first embedding is braided. -/
instance fstEmbeddingBraided : (fstEmbedding hT).Braided :=
  haveI : Fact (IsProdBraided (pairFunctor hT)) := ⟨isProdBraided_pairFunctor hT⟩
  inferInstanceAs (fstFunctor (pairFunctor hT)).Braided

/-- The second embedding is braided. -/
instance sndEmbeddingBraided : (sndEmbedding hT).Braided :=
  haveI : Fact (IsProdBraided (pairFunctor hT)) := ⟨isProdBraided_pairFunctor hT⟩
  inferInstanceAs (sndFunctor (pairFunctor hT)).Braided

/-- The images of the two embeddings centralize each other. -/
theorem centralize_fstEmbedding_sndEmbedding (X : DrinfeldCenter A) (Y : DrinfeldCenter B) :
    Centralize ((fstEmbedding hT).obj X) ((sndEmbedding hT).obj Y) :=
  (isProdBraided_pairFunctor hT).centralize_map_prod (centralize_unit_right X)
    (centralize_unit_left Y)

section Linear

variable [MonoidalPreadditive A] [MonoidalPreadditive B]

omit [MonoidalPreadditive B] in
/-- The first embedding is additive. -/
instance fstEmbedding_additive : (fstEmbedding hT).Additive where
  map_add {_ _ f g} := pairFunctor_map_add_left hT f g (𝟙 (𝟙_ (DrinfeldCenter B)))

omit [MonoidalPreadditive A] in
/-- The second embedding is additive. -/
instance sndEmbedding_additive : (sndEmbedding hT).Additive where
  map_add {_ _ f g} := pairFunctor_map_add_right hT (𝟙 (𝟙_ (DrinfeldCenter A))) f g

variable [MonoidalLinear k A] [MonoidalLinear k B] [MonoidalLinear k E]

omit [MonoidalPreadditive B] [MonoidalLinear k B] in
/-- The first embedding is linear. -/
instance fstEmbedding_linear : (fstEmbedding hT).Linear k where
  map_smul {X X'} f r := hom_ext <| by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((forget A).obj X) ((forget A).obj X') (𝟙_ B) (𝟙_ B)
    exact map_smul_left_of_tmul e.toLinearMap he r ((forget A).map f) (𝟙 (𝟙_ B))

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The second embedding is linear. -/
instance sndEmbedding_linear : (sndEmbedding hT).Linear k where
  map_smul {Y Y'} f r := hom_ext <| by
    obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ A) (𝟙_ A) ((forget B).obj Y) ((forget B).obj Y')
    exact map_smul_right_of_tmul e.toLinearMap he r (𝟙 (𝟙_ A)) ((forget B).map f)

variable [IsAlgClosed k] [CharZero k] [IsFusion k A] [IsFusion k B]

include hT in
/-- **The centre of a Deligne product is the Deligne product of the centres.** -/
theorem exists_isDeligneProduct_center :
    ∃ (P : DrinfeldCenter A × DrinfeldCenter B ⥤ DrinfeldCenter E) (_ : P.Monoidal),
      IsDeligneProduct k P ∧ IsProdBraided P := by
  have hE : IsFusion k E := hT.isFusion
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory B := IsMultitensor.rigidCategory k B
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  have : IsFusion k (DrinfeldCenter A) := isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter B) := isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter E) := isFusion_of_isFusion_of_charZero k
  have hd : FPdimCat k (DrinfeldCenter E) =
      FPdimCat k (DrinfeldCenter A) * FPdimCat k (DrinfeldCenter B) := by
    rw [FPdimCat_eq_sq, FPdimCat_eq_sq, FPdimCat_eq_sq, hT.FPdimCat_eq_mul, mul_pow]
  obtain ⟨h1, h2, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k (fstEmbedding hT) (sndEmbedding hT)
    (hasTrivialMugerCenter_of_isFusion k inferInstance)
    (hasTrivialMugerCenter_of_isFusion k inferInstance)
    (centralize_fstEmbedding_sndEmbedding hT) hd
  exact ⟨_, inferInstance, h1, h2⟩

end Linear

end DrinfeldCenter

attribute [local instance] matCompletionLinear

/-- For fusion categories `A` and `B` there is a fusion category `E` with
`FPdim E = FPdim A * FPdim B` whose Drinfeld centre is the braided Deligne product of those of
`A` and `B`. -/
theorem exists_fusion_center_isDeligneProduct (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    (B : Type (v + 1)) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [MonoidalPreadditive B] [MonoidalLinear k B] [IsFusion k B] :
    ∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : MonoidalPreadditive E) (_ : MonoidalLinear k E)
      (_ : IsFusion k E)
      (P : DrinfeldCenter A × DrinfeldCenter B ⥤ DrinfeldCenter E) (_ : P.Monoidal),
      IsDeligneProduct k P ∧ IsProdBraided P ∧
        FPdimCat k E = FPdimCat k A * FPdimCat k B := by
  have hT := DeligneProduct.isDeligneProduct_box k A B
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory B := IsMultitensor.rigidCategory k B
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := IsLocallyFinite.hasFiniteBiproducts k B
  have hF : IsFusion k (DeligneProduct k A B) := hT.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DeligneProduct k A B)
  have := IsMultitensor.monoidalLinear (k := k) (C := DeligneProduct k A B)
  obtain ⟨P, hPm, hP, hPb⟩ := DrinfeldCenter.exists_isDeligneProduct_center hT
  exact ⟨DeligneProduct k A B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hF, P, hPm, hP, hPb, hT.FPdimCat_eq_mul⟩

end TensorCat
