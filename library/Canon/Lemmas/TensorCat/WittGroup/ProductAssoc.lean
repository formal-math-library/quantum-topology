/-
Associativity of braided Deligne products when the last factor may be degenerate.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.TensorCat.WittGroup.Products
import Canon.Lemmas.TensorCat.WittGroup.Superization

/-!
# Associativity of braided Deligne products

* `TensorCat.exists_isDeligneProduct_assoc_of_pairs`: let braided functors with centralizing images
  exhibit `X` as the product of two non-degenerate braided fusion categories `C` and `D`, and
  `W` as that of `X` and a braided fusion category `E`, embedded fully.  Then `W` is the braided
  Deligne product of `C` and every braided Deligne product of `D` and `E`.
* `TensorCat.exists_isDeligneProduct_assoc`: the same for three products given by their functors:
  a product of `C ⊠ D` and `E` is one of `C` and `D ⊠ E`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u₁ u₂ u₃ u₄ u₅ u₆

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {X : Type u₃} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
  [BraidedCategory X] [IsFusion k X]
  {E : Type u₄} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [IsFusion k E]
  {W : Type u₅} [Category.{v} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
  [BraidedCategory W] [IsFusion k W]
  {Z : Type u₆} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion k Z]

/-- **Associativity of braided Deligne products**, for non-degenerate first two factors: if
`i`, `j` exhibit `X` as the product of `C` and `D`, and `a`, `b` exhibit `W` as that of `X` and
`E`, then `W` is a braided Deligne product of `C` and every one of `D` and `E`. -/
theorem exists_isDeligneProduct_assoc_of_pairs (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) (i : C ⥤ X) [i.Braided] [i.Additive] [i.Linear k]
    (j : D ⥤ X) [j.Braided] [j.Additive] [j.Linear k]
    (hij : ∀ x y, Centralize (i.obj x) (j.obj y))
    (hdX : FPdimCat k X = FPdimCat k C * FPdimCat k D)
    (a : X ⥤ W) [a.Braided] [a.Additive] [a.Linear k]
    (b : E ⥤ W) [b.Braided] [b.Additive] [b.Linear k] [b.Full] [b.Faithful]
    (hab : ∀ x y, Centralize (a.obj x) (b.obj y))
    (hdW : FPdimCat k W = FPdimCat k X * FPdimCat k E)
    {T : D × E ⥤ Z} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    ∃ (T' : C × Z ⥤ W) (_ : T'.Monoidal), IsDeligneProduct k T' ∧ IsProdBraided T' := by
  let c : C ⥤ W := i ⋙ a
  -- the centralizer of the image of `C` in `W`
  let K : ObjectProperty W := centralizer c.essImage
  have hW1 : 𝟙 (𝟙_ W) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := W)
    exact id_nonzero _
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := W)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Z)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have := faithful_of_monoidal k c hW1
  have := full_of_hasTrivialMugerCenter k c hC (IsTensor.unit_end (k := k) (C := W)).2
  obtain ⟨hcK, I, _, _, _, _, -⟩ := exists_isBraidedEquivalent_essImage k c
  have hI : IsFusion k c.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k c.essImage
  have hCI : IsBraidedEquivalent k C c.essImage.FullSubcategory :=
    ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩
  obtain ⟨hS, -⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    c.essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr
      (hCI.hasTrivialMugerCenter_iff.mp hC))
  have hKF : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  have hdK : FPdimCat k K.FullSubcategory = FPdimCat k D * FPdimCat k E := by
    have h1 := hS.FPdimCat_eq_mul
    rw [← FPdimCat_eq_of_isTensorEquivalent k hCI.isTensorEquivalent, hdW, hdX, mul_assoc] at h1
    exact (mul_left_cancel₀ (FPdimCat_pos k C).ne' h1).symm
  have hj : ∀ Y, K ((j ⋙ a).obj Y) := fun Y _ ⟨x, ⟨e⟩⟩ =>
    Centralize.of_iso_right e ((hij x Y).map a).symm
  have hbK : ∀ Y, K (b.obj Y) := fun Y _ ⟨x, ⟨e⟩⟩ =>
    Centralize.of_iso_right e (hab (i.obj x) Y).symm
  let J : D ⥤ K.FullSubcategory := K.lift (j ⋙ a) hj
  let B : E ⥤ K.FullSubcategory := K.lift b hbK
  let hJm : J.Monoidal := SubcategoryLift.monoidal _ _ hj
  let hJb : J.Braided :=
    { hJm with
      braided := fun x y => by
        ext
        exact Functor.Braided.braided (F := j ⋙ a) x y }
  let hBm : B.Monoidal := SubcategoryLift.monoidal _ _ hbK
  let hBb : B.Braided :=
    { hBm with
      braided := fun x y => by
        ext
        exact Functor.Braided.braided (F := b) x y }
  have : J.Additive := SubcategoryLift.additive _ (j ⋙ a) _
  have : J.Linear k := SubcategoryLift.linear _ (j ⋙ a) _
  have : B.Additive := SubcategoryLift.additive _ b _
  have : B.Linear k := SubcategoryLift.linear _ b _
  have : B.Full := ⟨fun f => ⟨b.preimage f.hom, by ext; simp [B]⟩⟩
  have : B.Faithful := ⟨fun h => b.map_injective (congrArg (fun m => m.hom) h)⟩
  obtain ⟨hJB, hJBb, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k J B hD
    (fun x y => Centralize.of_map K.ι (hab (j.obj x) y)) hdK
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := K.FullSubcategory)
  obtain ⟨F, _, hF, _⟩ := hT.isBraidedEquivalent hb hJB hJBb
  have := hF.additive
  have := hF.linear
  have hdZ : FPdimCat k W = FPdimCat k C * FPdimCat k Z := by
    rw [hdW, hdX, mul_assoc, hT.FPdimCat_eq_mul]
  obtain ⟨hP, hPb, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k c (F ⋙ K.ι) hC
    (fun x z => ((F.obj z).property _ (c.obj_mem_essImage x)).symm) hdZ
  exact ⟨_, inferInstance, hP, hPb⟩

/-- **A product of `C ⊠ D` and `E` is one of `C` and `D ⊠ E`**, for non-degenerate `C`
and `D` and an arbitrary braided fusion category `E`. -/
theorem exists_isDeligneProduct_assoc (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) {S : C × D ⥤ X} [S.Monoidal] (hS : IsDeligneProduct k S)
    (hSb : IsProdBraided S) {U : X × E ⥤ W} [U.Monoidal] (hU : IsDeligneProduct k U)
    (hUb : IsProdBraided U) {T : D × E ⥤ Z} [T.Monoidal] (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) :
    ∃ (T' : C × Z ⥤ W) (_ : T'.Monoidal), IsDeligneProduct k T' ∧ IsProdBraided T' := by
  obtain ⟨i, _, _, _, j, _, _, _, hij, hdX⟩ := exists_braided_pair_of_isDeligneProduct k hS hSb
  have : Fact (IsProdBraided U) := ⟨hUb⟩
  have := hU.additive_fstFunctor
  have := hU.linear_fstFunctor
  have := hU.additive_sndFunctor
  have := hU.linear_sndFunctor
  have := hU.full_sndFunctor
  have := hU.faithful_sndFunctor
  exact exists_isDeligneProduct_assoc_of_pairs k hC hD i j hij hdX (fstFunctor U) (sndFunctor U)
    (fun x y => PrTensorLemmas.centralize_sectL_sectR hUb x y) hU.FPdimCat_eq_mul hT hb

end TensorCat
