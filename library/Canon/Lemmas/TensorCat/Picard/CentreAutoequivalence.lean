/-
Braided autoequivalences of the centre that extend those of the category.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare
import Canon.PrTensor.Central

/-!
# Braided autoequivalences of the centre that extend those of the category

Let `C` be a non-degenerate braided fusion category, so that its centre is the product of `C`
and of `C` reversed. A braided autoequivalence `ℓ` of `C` extends to the centre, the identity
being taken on the second factor.

* `TensorCat.DrinfeldCenter.squareFunctor C`,
  `TensorCat.DrinfeldCenter.twistedSquareFunctor C ℓ`: the two functors of two variables;
* `TensorCat.DrinfeldCenter.exists_twist_autoequivalence`: the extension, with its restrictions
  to the two factors.
-/

noncomputable section

namespace TensorCat.DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

variable (C) in
/-- The product of the two embeddings. -/
abbrev squareFunctor : C × C ⥤ DrinfeldCenter C :=
  (ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)

variable (C) in
/-- The product of the two embeddings, twisted on the first factor. -/
abbrev twistedSquareFunctor (ℓ : C ⥤ C) : C × C ⥤ DrinfeldCenter C :=
  (ℓ ⋙ ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)

/-- The twisted product is braided. -/
theorem isProdBraided_twistedSquareFunctor (ℓ : C ⥤ C) [ℓ.Braided] :
    @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _
      (twistedSquareFunctor C ℓ) _ :=
  @isProdBraided_prod_comp_tensor (DrinfeldCenter C) _ _ _ C _ _ _ C _ _ (reverseBraiding C)
    (ℓ ⋙ ofBraided C) (ofReverseBraided C) inferInstance
    (@Functor.Braided.mk C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _
      (ofReverseBraided C) (ofReverseBraidedMonoidal C) μ_comp_map_braiding_ofReverseBraided)
    fun X Y => centralize_ofBraided_ofReverseBraided (ℓ.obj X) Y

variable [IsAlgClosed k] [CharZero k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

variable (k) in
/-- **A braided autoequivalence of a non-degenerate category extends to the centre**, by the
identity on the reversed factor. -/
theorem exists_twist_autoequivalence (hC : HasTrivialMugerCenter C) (ℓ : C ⥤ C) [ℓ.Braided]
    [ℓ.Additive] [ℓ.Linear k] [ℓ.IsEquivalence] :
    ∃ (Ψ : DrinfeldCenter C ⥤ DrinfeldCenter C) (_ : Ψ.Braided)
      (e : squareFunctor C ⋙ Ψ ≅ twistedSquareFunctor C ℓ)
      (eL : ofBraided C ⋙ Ψ ≅ ℓ ⋙ ofBraided C)
      (eR : ofReverseBraided C ⋙ Ψ ≅ ofReverseBraided C),
      IsDeligneProduct k (squareFunctor C) ∧ Ψ.IsEquivalence ∧ Ψ.Additive ∧ Ψ.Linear k ∧
        NatTrans.IsMonoidal e.hom ∧ NatTrans.IsMonoidal eL.hom ∧ NatTrans.IsMonoidal eR.hom := by
  have h := isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter (k := k) hC
  have h' : IsDeligneProduct k (twistedSquareFunctor C ℓ) := h.prod_comp k ℓ (𝟭 C)
  obtain ⟨Ψ, hΨ, e, hΨe, hΨa, hΨl, he⟩ :=
    @IsDeligneProduct.exists_monoidal_equivalence k _ C _ _ _ C _ _ _ (DrinfeldCenter C) _ _ _
      (squareFunctor C) _ _ _ (reverseBraiding C) _ _ _ _ (DrinfeldCenter C) _ _ _ _ _ _
      (twistedSquareFunctor C ℓ) _ h isProdBraided_ofBraided_ofReverseBraided h'
      (isProdBraided_twistedSquareFunctor ℓ)
  let _ := PrTensor.sectLMonoidal C C
  let _ := PrTensor.sectRMonoidal C C
  let iL := PrTensorLemmas.sectLCompProdCompTensorIso (D := C) (ofBraided C) (ofReverseBraided C)
  have : NatTrans.IsMonoidal iL.hom :=
    PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let iR := PrTensorLemmas.sectRCompProdCompTensorIso (C := C) (ofBraided C) (ofReverseBraided C)
  have : NatTrans.IsMonoidal iR.hom :=
    PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let jL := PrTensorLemmas.sectLCompProdCompTensorIso (D := C) (ℓ ⋙ ofBraided C)
    (ofReverseBraided C)
  have : NatTrans.IsMonoidal jL.hom :=
    PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let jR := PrTensorLemmas.sectRCompProdCompTensorIso (C := C) (ℓ ⋙ ofBraided C)
    (ofReverseBraided C)
  have : NatTrans.IsMonoidal jR.hom :=
    PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  refine ⟨Ψ, hΨ, e,
    Functor.isoWhiskerRight iL.symm Ψ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e ≪≫ jL,
    Functor.isoWhiskerRight iR.symm Ψ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e ≪≫ jR, h, hΨe, hΨa, hΨl, he, ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance

end TensorCat.DrinfeldCenter
