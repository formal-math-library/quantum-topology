/-
Recognition of braided Deligne products by Frobenius–Perron dimensions.
-/
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.DrinfeldCenter.BraidedEquivalentFPdim
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful

/-!
# Braided Deligne products of non-degenerate braided fusion categories

* `TensorCat.FPdimCat_le_of_fullyFaithful`: a fully faithful linear monoidal functor does not
  lower the dimension of a fusion category.
* `TensorCat.isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful`,
  `TensorCat.isDeligneProduct_of_FPdimCat_eq_mul`: two braided functors with centralizing images
  exhibit a product as soon as the dimensions multiply, one source being non-degenerate and the
  other functor fully faithful, as it is when its source is non-degenerate.
* `TensorCat.exists_braided_pair_of_isDeligneProduct`: conversely, a braided Deligne product is
  given by such a pair, with multiplying dimensions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [IsFusion k P]

include k in
/-- A fully faithful linear monoidal functor goes to a category of at least the same
Frobenius–Perron dimension. -/
theorem FPdimCat_le_of_fullyFaithful (F : C ⥤ P) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] : FPdimCat k C ≤ FPdimCat k P := by
  classical
  have hfin : Finite (SimpleClass P) := SimpleClass.finite_of_isFiniteAbelian k P
  let _ : Fintype (SimpleClass P) := Fintype.ofFinite _
  rw [FPdimCat_eq_sum_essImage k F, FPdimCat, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun a _ _ => sq_nonneg _

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory P] [CharZero k]

/-- **Recognition of a braided Deligne product.**  Let `i` be a braided linear functor to a
braided fusion category `P` out of a non-degenerate braided fusion category `C`, and `j` a fully
faithful one out of a braided fusion category `D`, with centralizing images.  If the
Frobenius–Perron dimension of `P` is the product of those of `C` and `D`, then
`(X, Y) ↦ i X ⊗ j Y` exhibits `P` as their Deligne product, compatibly with the braidings, and
`P` is non-degenerate if `D` is. -/
theorem isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful (i : C ⥤ P) (j : D ⥤ P) [i.Braided]
    [i.Additive] [i.Linear k] [j.Braided] [j.Additive] [j.Linear k] [j.Full] [j.Faithful]
    (hC : HasTrivialMugerCenter C) (h : ∀ X Y, Centralize (i.obj X) (j.obj Y))
    (hd : FPdimCat k P = FPdimCat k C * FPdimCat k D) :
    IsDeligneProduct k (i.prod j ⋙ tensor P) ∧ IsProdBraided (i.prod j ⋙ tensor P) ∧
      (HasTrivialMugerCenter D → HasTrivialMugerCenter P) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have hP1 : 𝟙 (𝟙_ P) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := P)
    exact id_nonzero _
  have hsc := (IsTensor.unit_end (k := k) (C := P)).2
  have := faithful_of_monoidal k i hP1
  have := full_of_hasTrivialMugerCenter k i hC hsc
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, -⟩ := exists_isBraidedEquivalent_essImage k i
  have hKF : IsFusion k i.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k i.essImage
  have hCK : IsBraidedEquivalent k C i.essImage.FullSubcategory :=
    ⟨I, hIb, IsTensorFunctor.of_isEquivalence I, hIe⟩
  have hKM : HasTrivialMugerCenter i.essImage.FullSubcategory :=
    hCK.hasTrivialMugerCenter_iff.mp hC
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    i.essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hKM)
  have hLF : IsFusion k (centralizer i.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  have hmem : ∀ Y, centralizer i.essImage (j.obj Y) := by
    rintro Y W ⟨X, ⟨e⟩⟩
    exact Centralize.of_iso_right e (h X Y).symm
  let I₀ : C ⥤ i.essImage.FullSubcategory := i.essImage.lift i i.obj_mem_essImage
  let J₀ : D ⥤ (centralizer i.essImage).FullSubcategory := (centralizer i.essImage).lift j hmem
  let hJm : J₀.Monoidal := SubcategoryLift.monoidal _ j hmem
  have hI₀a : I₀.Additive := SubcategoryLift.additive _ i _
  have hI₀l : I₀.Linear k := SubcategoryLift.linear _ i _
  have hI₀e : I₀.EssSurj :=
    ⟨fun W => ⟨W.property.witness, ⟨i.essImage.isoMk W.property.getIso⟩⟩⟩
  have hJa : J₀.Additive := SubcategoryLift.additive _ j _
  have hJl : J₀.Linear k := SubcategoryLift.linear _ j _
  have hdims : FPdimCat k P =
      FPdimCat k C * FPdimCat k (centralizer i.essImage).FullSubcategory := by
    rw [FPdimCat_eq_of_isTensorEquivalent k hCK.isTensorEquivalent]
    exact hT.FPdimCat_eq_mul
  have hJe : J₀.EssSurj := essSurj_of_FPdimCat_le k J₀
    (mul_left_cancel₀ (FPdimCat_pos k C).ne' (hdims.symm.trans hd)).le
  refine ⟨hT.prod_comp k I₀ J₀, isProdBraided_prod_comp_tensor i j h, fun hD => ?_⟩
  refine (isNondegenerate_iff_hasTrivialMugerCenter k).mp (hiff.mpr ?_)
  have : J₀.IsEquivalence := { }
  let hJb : J₀.Braided :=
    { hJm with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := j) X Y }
  exact (isNondegenerate_iff_hasTrivialMugerCenter k).mpr
    ((IsBraidedEquivalent.hasTrivialMugerCenter_iff
      ⟨J₀, hJb, IsTensorFunctor.of_isEquivalence (k := k) J₀, inferInstance⟩).mp hD)

/-- Two braided linear functors with centralizing images out of non-degenerate braided fusion
categories exhibit a product, which is then non-degenerate, as soon as the Frobenius–Perron
dimensions multiply. -/
theorem isDeligneProduct_of_FPdimCat_eq_mul (i : C ⥤ P) (j : D ⥤ P) [i.Braided] [i.Additive]
    [i.Linear k] [j.Braided] [j.Additive] [j.Linear k] (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) (h : ∀ X Y, Centralize (i.obj X) (j.obj Y))
    (hd : FPdimCat k P = FPdimCat k C * FPdimCat k D) :
    IsDeligneProduct k (i.prod j ⋙ tensor P) ∧ IsProdBraided (i.prod j ⋙ tensor P) ∧
      HasTrivialMugerCenter P := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have hP1 : 𝟙 (𝟙_ P) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := P)
    exact id_nonzero _
  have := faithful_of_monoidal k j hP1
  have := full_of_hasTrivialMugerCenter k j hD (IsTensor.unit_end (k := k) (C := P)).2
  obtain ⟨hT, hb, hP⟩ := isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k i j hC h hd
  exact ⟨hT, hb, hP hD⟩

omit [CharZero k] in
/-- **A braided Deligne product comes from a pair of braided functors.**  The restrictions of a
product functor to the factors are braided linear functors with centralizing images, and the
Frobenius–Perron dimensions multiply. -/
theorem exists_braided_pair_of_isDeligneProduct {T : C × D ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    ∃ (i : C ⥤ P) (_ : i.Braided) (_ : i.Additive) (_ : i.Linear k)
      (j : D ⥤ P) (_ : j.Braided) (_ : j.Additive) (_ : j.Linear k),
      (∀ X Y, Centralize (i.obj X) (j.obj Y)) ∧
      FPdimCat k P = FPdimCat k C * FPdimCat k D := by
  have : Fact (IsProdBraided T) := ⟨hb⟩
  refine ⟨fstFunctor T, inferInstance, hT.additive_fstFunctor, hT.linear_fstFunctor,
    sndFunctor T, inferInstance, hT.additive_sndFunctor, hT.linear_sndFunctor,
    fun X Y => PrTensorLemmas.centralize_sectL_sectR hb X Y, hT.FPdimCat_eq_mul⟩

end Braided

end TensorCat
