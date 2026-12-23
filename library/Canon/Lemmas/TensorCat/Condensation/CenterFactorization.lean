/-
The factorization of the centre of the retracts of free modules over a connected étale algebra.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.FreeMod.CentralFull
import Canon.Lemmas.TensorCat.LocalBridge.Equivalence
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.TensorCat.Subcategory

/-!
# The centre of the modules over a connected étale algebra, without a twist

Let `A` be a condensable algebra of a braided fusion category `C` with trivial Müger centre over
an algebraically closed field of characteristic zero. No twist and no positivity is assumed.

* `TensorCat.ProjMod.isFusion_drinfeldCenter`: the Drinfeld centre of the category `ProjMod A` of
  retracts of free modules is a fusion category with trivial Müger centre.
* `TensorCat.ProjMod.factorization_central`: that centre is the Deligne product of `C` and the
  centralizer `K'` of the image of the central functor, and `K'` is a fusion category with
  trivial Müger centre (Müger's factorization, DMNO Theorem 3.6).
* `TensorCat.LocalMod.isFusion_of_isNondegenerate`,
  `TensorCat.LocalMod.hasTrivialMugerCenter`: the local modules, equivalent to `K'`, form a fusion
  category with trivial Müger centre.
* `TensorCat.LocalMod.isDeligneProduct_central_prod_centerLift`: the centre is the Deligne product
  of `C` and the local modules, through the central functor and `centerLift`, braided for the
  reverse braiding of the local modules (DMNO Corollary 3.30).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ u u₁

namespace TensorCat

/-- A linear braided full embedding of a braided fusion category has a fusion subcategory as
essential image, braided equivalent to its source. -/
theorem exists_isBraidedEquivalent_essImage (k : Type w) [Field k]
    {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion k B]
    {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E]
    (α : B ⥤ E) [α.Braided] [α.Additive] [α.Linear k] [α.Full] [α.Faithful] :
    ∃ _ : IsThickMonoidal α.essImage, ∃ (I : B ⥤ α.essImage.FullSubcategory) (_ : I.Braided)
      (_ : I.Additive) (_ : I.Linear k), I.IsEquivalence ∧
        I ⋙ α.essImage.ι = α := by
  have hbi : HasBinaryBiproducts B := by
    have := IsLocallyFinite.hasFiniteBiproducts k B
    exact hasBinaryBiproducts_of_finite_biproducts B
  have hic : IsIdempotentComplete B :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hK : IsThickMonoidal α.essImage := isThickMonoidal_essImage α
  refine ⟨hK, ?_⟩
  let I₀ : B ⥤ α.essImage.FullSubcategory := α.essImage.lift α α.obj_mem_essImage
  let hI₀m : I₀.Monoidal := SubcategoryLift.monoidal α.essImage α _
  let hI₀b : I₀.Braided :=
    { hI₀m with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := α) X Y }
  have : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨α.essImage.isoMk W.property.getIso⟩⟩⟩
  exact ⟨I₀, hI₀b, SubcategoryLift.additive α.essImage α _,
    SubcategoryLift.linear α.essImage α _, { }, rfl⟩

/-- **A non-degenerate fusion subcategory splits off its centralizer**, from the lemmas on
loops: the tensor product exhibits the category as the Deligne product of the subcategory and its
centralizer, and the category is non-degenerate exactly when the centralizer is. -/
theorem isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    {k : Type w} [Field k] [IsAlgClosed k] {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E] (K : ObjectProperty E)
    [IsThickMonoidal K] (hK : IsNondegenerate k K.FullSubcategory) :
    IsDeligneProduct k ((K.ι.prod (centralizer K).ι) ⋙ tensor E) ∧
      (IsNondegenerate k E ↔ IsNondegenerate k (centralizer K).FullSubcategory) := by
  classical
  have hsplit : ∀ X : E, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hfin : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian k E
  let _ : Fintype (SimpleClass E) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ E) := simple_unit_of_isSemisimple k
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  let X' : SimpleClass E → E := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass E, ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass E =>
    hsplit v.out inferInstance (Pivotal.encircle i.out (X' i) v.out)
  choose dR hdR using fun i : SimpleClass E =>
    hsplit (𝟙_ E) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  let Kf : Finset (SimpleClass E) := Finset.univ.filter fun a => K a.out
  have hKf : ∀ a, a ∈ Kf ↔ K a.out := fun a => by simp [Kf]
  obtain ⟨hT, φ, hφ⟩ := isDeligneProduct_tensor_centralizer_of_encircle k hsplit K Kf hKf X' m
    hm dR hdR ((isNondegenerate_fullSubcategory_iff_isUnit_det k K X' m hm dR hdR Kf hKf).mp hK)
  exact ⟨hT, isNondegenerate_iff_isNondegenerate_centralizer k K hK φ hφ⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {A : C} [MonObj A] [IsCommMonObj A]

namespace ProjMod

/-- The Drinfeld centre of the category of modules over a condensable algebra of a braided fusion
category is a fusion category with trivial Müger centre. -/
theorem isFusion_drinfeldCenter (hA : IsCondensable k A) :
    IsFusion k (DrinfeldCenter (ProjMod A)) ∧
      HasTrivialMugerCenter (DrinfeldCenter (ProjMod A)) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hP : IsFusion k (ProjMod A) := isFusion k hA
  exact ⟨DrinfeldCenter.isFusion_of_isFusion_of_charZero k,
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hP⟩

/-- **The centre of the modules over a connected étale algebra factorizes.** For a condensable
algebra `A` of a braided fusion category `C` with trivial Müger centre the functor
`(X, Y) ↦ central X ⊗ Y`, on the product of `C` and the centralizer `K'` of the image of the
central functor, exhibits the Drinfeld centre of `ProjMod A` as their Deligne product, and `K'`
is a fusion category with trivial Müger centre. -/
theorem factorization_central (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    IsDeligneProduct k (((central A).prod (centralizer (central A).essImage).ι) ⋙
        tensor (DrinfeldCenter (ProjMod A))) ∧
      IsFusion k (centralizer (central A).essImage).FullSubcategory ∧
      HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory := by
  obtain ⟨hZ, hZM⟩ := isFusion_drinfeldCenter k hA
  have := central_full hM hA.2.2
  have := central_faithful_of_finrank_eq_one hA.2.2
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter (ProjMod A))
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, -⟩ := exists_isBraidedEquivalent_essImage k (central A)
  have hKF : IsFusion k (central A).essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (central A).essImage
  have hKM : HasTrivialMugerCenter (central A).essImage.FullSubcategory := by
    have h : IsBraidedEquivalent k C (central A).essImage.FullSubcategory :=
      ⟨I, hIb, IsTensorFunctor.of_isEquivalence I, hIe⟩
    exact h.hasTrivialMugerCenter_iff.mp hM
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    (central A).essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hKM)
  have hK'F : IsFusion k (centralizer (central A).essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  refine ⟨?_, hK'F, (isNondegenerate_iff_hasTrivialMugerCenter k).mp
    (hiff.mp ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hZM))⟩
  let I₀ : C ⥤ (central A).essImage.FullSubcategory :=
    (central A).essImage.lift (central A) (central A).obj_mem_essImage
  have hI₀a : I₀.Additive := SubcategoryLift.additive _ (central A) _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear _ (central A) _
  have hI₀e : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨(central A).essImage.isoMk W.property.getIso⟩⟩⟩
  exact hT.prod_comp k I₀ (𝟭 _)

end ProjMod

namespace LocalMod

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The local modules over a condensable algebra of a braided fusion category with trivial Müger
centre form a fusion category. -/
theorem isFusion_of_isNondegenerate (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    IsFusion k (LocalMod A) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  obtain ⟨-, hF, -⟩ := ProjMod.factorization_central k hM hA
  exact IsTensorEquivalent.isFusion (IsTensorEquivalent.symm
    ⟨toCentralizer hA.2.1, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩)

/-- The local modules over a condensable algebra of a braided fusion category with trivial Müger
centre have trivial Müger centre. -/
theorem hasTrivialMugerCenter (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    HasTrivialMugerCenter (LocalMod A) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  obtain ⟨-, -, hK⟩ := ProjMod.factorization_central k hM hA
  exact HasTrivialMugerCenter.of_essSurj (toCentralizer hA.2.1)
    (RevBraided.hasTrivialMugerCenter_iff.mpr hK)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- **The centre of the modules is the product of the category and the local modules.** For a
condensable algebra `A` of a braided fusion category `C` with trivial Müger centre, the functor
`(X, M) ↦ central X ⊗ centerLift M` exhibits the Drinfeld centre of `ProjMod A` as the Deligne
product of `C` and the category of local modules. -/
theorem isDeligneProduct_central_prod_centerLift (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) :
    IsDeligneProduct k (((ProjMod.central A).prod (centerLift hA.2.1)) ⋙
      MonoidalCategory.tensor (DrinfeldCenter (ProjMod A))) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  obtain ⟨hT, -, -⟩ := ProjMod.factorization_central k hM hA
  let L : LocalMod A ⥤ (centralizer (ProjMod.central A).essImage).FullSubcategory :=
    (centralizer (ProjMod.central A).essImage).lift (centerLift hA.2.1)
      (centralizer_centerLift hA.2.1)
  have : L.Additive := toCentralizer_additive hA.2.1
  have : L.Linear k := toCentralizer_linear k hA.2.1
  have : L.EssSurj := toCentralizer_essSurj hA.2.1
  have : L.Full := toCentralizer_full hA.2.1
  have : L.Faithful := toCentralizer_faithful hA.2.1
  exact hT.prod_comp k (𝟭 C) L

omit [CharZero k] [IsAlgClosed k] [IsFusion k C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The functor `(X, M) ↦ central X ⊗ centerLift M` is braided when the local modules carry the
reverse braiding. -/
theorem isProdBraided_central_prod_centerLift (hs : IsSeparableAlgebra A) :
    @IsProdBraided C _ _ _ (LocalMod A) _ _ (reverseBraiding (LocalMod A))
      (DrinfeldCenter (ProjMod A)) _ _ _
      (((ProjMod.central A).prod (centerLift hs)) ⋙ MonoidalCategory.tensor (DrinfeldCenter (ProjMod A))) _ := by
  let _ : BraidedCategory (LocalMod A) := reverseBraiding (LocalMod A)
  let _ : (centerLift hs).Braided := centerLiftBraided hs
  exact isProdBraided_prod_comp_tensor (ProjMod.central A) (centerLift hs) fun X Y =>
    (centralizer_centerLift hs Y _ ((ProjMod.central A).obj_mem_essImage X)).symm

end LocalMod

end TensorCat
