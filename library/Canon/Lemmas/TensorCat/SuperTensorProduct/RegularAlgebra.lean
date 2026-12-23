import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.ModularExtension.Minimal.DiagonalAlgebra
import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.SuperTensorProduct.TannakianPart
import Canon.TensorCat.SuperTensorProduct

/-!
# Tensor products over super vector spaces, by the regular algebra

The tensor product over super vector spaces of two braided fusion categories consists of the modules
over the regular algebra of the largest Tannakian subcategory of the products of super vector
spaces.

* `TensorCat.isSuperTensorProduct_iff_isRegularAlgebra`
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C₁ : Type u₁} [Category.{v} C₁] [Preadditive C₁] [Linear k C₁] [MonoidalCategory C₁]
  [BraidedCategory C₁] [IsFusion k C₁]
  {C₂ : Type u₂} [Category.{v} C₂] [Preadditive C₂] [Linear k C₂] [MonoidalCategory C₂]
  [BraidedCategory C₂] [IsFusion k C₂]
  {e₁ : (SuperVec k).1 ⥤ C₁} [e₁.Braided] [e₁.Additive] [e₁.Linear k] [e₁.Full] [e₁.Faithful]
  {e₂ : (SuperVec k).1 ⥤ C₂} [e₂.Braided] [e₂.Additive] [e₂.Linear k] [e₂.Full] [e₂.Faithful]

section Transparent

variable {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] {T : C₁ × C₂ ⥤ P} [T.Monoidal]

omit [IsAlgClosed k] [CharZero k] [IsFusion k C₁] [IsFusion k C₂] in
/-- Products of transparent objects are transparent. -/
theorem IsDeligneProduct.centralize_obj (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    {X : C₁} {Y : C₂} (hX : mugerCenter C₁ X) (hY : mugerCenter C₂ Y) (V : P) :
    Centralize V (T.obj (X, Y)) := by
  obtain ⟨n, A, B, b, ⟨hbil⟩, ⟨i⟩⟩ := hT.exists_biproduct V
  refine Centralize.of_iso_left i (Centralize.of_isBilimit hbil fun j => ?_)
  exact hb.centralize_obj_obj (hX (A j) trivial).symm (hY (B j) trivial).symm

end Transparent

omit [IsAlgClosed k] [CharZero k] in
/-- A condensable algebra may be replaced by an isomorphic one. -/
theorem IsCondensable.of_isMonHom {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] {A B : C} [hA : MonObj A] [hB : MonObj B]
    (h : IsCondensable k A) (e : A ≅ B) [IsMonHom e.hom] : IsCondensable k B := by
  have h' := h.monObjOfIso k e
  have : hB = MonObj.ofIso e := by
    refine MonObj.ext_iff.2 ?_
    rw [MonObj.ofIso_mul, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
    simp
  rwa [this]

variable {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- **The tensor product over super vector spaces.** Let `C₁` and `C₂` be braided fusion categories
with super vector spaces embedded in their Müger centres. The braided category `Z` is their tensor
product over super vector spaces exactly when it is equivalent to the category of modules over the
regular algebra `A` of the largest Tannakian fusion subcategory `S` of `sVec ⊠ sVec` in the Deligne
product `P` of `C₁` and `C₂`. The double braiding with `A` does not change any action of `A`, so
that all modules are local. -/
theorem isSuperTensorProduct_iff_isRegularAlgebra :
    IsSuperTensorProduct k e₁ e₂ Z ↔ e₁.essImage ≤ mugerCenter C₁ ∧ e₂.essImage ≤ mugerCenter C₂ ∧
      ∃ (P : Type (max u₁ u₂)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
        (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
        (_ : MonoidalLinear k P) (_ : IsFusion k P) (_ : HasCoequalizers P)
        (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
        (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
        (T : C₁ × C₂ ⥤ P) (_ : T.Monoidal) (S : ObjectProperty P) (A : P) (_ : MonObj A)
        (_ : IsCommMonObj A),
        IsDeligneProduct k T ∧ IsProdBraided T ∧
          IsGreatest {K | IsTannakianWithin k (superProducts e₁ e₂ T) K} S ∧
          IsRegularAlgebra k S A ∧
          (∀ (X : P) (a : X ⊗ A ⟶ X), (β_ X A).hom ≫ (β_ A X).hom ≫ a = a) ∧
          ∃ (H : Z ⥤ LocalMod A) (_ : H.Braided), H.IsEquivalence ∧ H.Additive ∧ H.Linear k := by
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ⟨?_, ?_⟩
  · rintro ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hsum, H⟩
    have hP : IsFusion k P := hT.isFusion
    obtain ⟨S, hS, hSA⟩ := hT.exists_isGreatest_isRegularAlgebra_iff e₁ e₂ hb
    refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hP, inferInstance, inferInstance, inferInstance, T,
      inferInstance, S, A, inferInstance, inferInstance, hT, hb, hS, (hSA A).2 hsum,
      fun X a => ?_, H⟩
    obtain ⟨b, i, ⟨hbil⟩, -⟩ := hsum
    have hX : Centralize b.pt X :=
      Centralize.of_isBilimit (b := b.toBicone) (b.toBiconeIsBilimit.symm hbil) fun j => by
        rcases j with _ | _
        · exact centralize_unit_left X
        · exact (hT.centralize_obj hb (h₁ _ (e₁.obj_mem_essImage _))
            (h₂ _ (e₂.obj_mem_essImage _)) X).symm
    rw [← Category.assoc, show (β_ X A).hom ≫ (β_ A X).hom = 𝟙 _ from
      (hX.of_iso_left i.symm).symm, Category.id_comp]
  · rintro ⟨P, _, _, _, _, _, _, _, _, _, _, _, T, _, S, A, _, _, hT, hb, hS, hA, -, H⟩
    obtain ⟨S', hS', hSA⟩ := hT.exists_isGreatest_isRegularAlgebra_iff e₁ e₂ hb
    obtain rfl := hS.unique hS'
    refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T,
      inferInstance, hT, hb, A, inferInstance, inferInstance, ?_, (hSA A).1 hA, H⟩
    obtain ⟨S₀, hS₀⟩ := exists_isBosonSubcategory_oddProduct e₁ e₂ hT hb
    obtain ⟨φ⟩ := hS₀.square
    have h1 := IsFusion.simple_unit k P
    have := simple_of_tensor_self_iso_unit k φ
    have := IsLocallyFinite.hasFiniteBiproducts k P
    have := IsLocallyFinite.hasKernels k P
    have hU (c : 𝟙_ P ⟶ 𝟙_ P) := IsLocallyFinite.exists_eq_smul_id_of_simple k _ h1 c
    obtain ⟨E, _, _, hE, b, i, hbil, hη, hμ⟩ := exists_isCondensable_of_boson k two_ne_zero
      (oddProduct e₁ e₂ T) φ hS₀.braiding hU (id_nonzero _) fun g => by
        by_contra hg
        have := isIso_of_hom_simple hg
        exact hS₀.isEmpty_iso.false (asIso g).symm
    obtain ⟨s⟩ := UnitPlus.nonempty_iff.2 ⟨b, i, hbil, hη, φ, hμ⟩
    obtain ⟨s'⟩ := UnitPlus.nonempty_iff.2 ((hSA A).1 hA)
    obtain ⟨f, _⟩ := s'.exists_iso hU (id_nonzero _) s (.refl _)
    exact hE.of_isMonHom f

end TensorCat
