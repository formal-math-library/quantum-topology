/-
The centre of a closed bimodule over two centres, compared with the centre of the product.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreProduct
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison

/-!
# Transport to the centre of `C ⊠ Dᵐᵒᵖ`

Let `P` present `A` as `C ⊠ Dᵐᵒᵖ` for indecomposable multifusion `C` and `D`.

* `TensorCat.FinTensorCat.Product.isFusion_centre`: `Z(A)` is a fusion category, so its unit
  has scalar endomorphisms (`TensorCat.FinTensorCat.Product.exists_eq_smul_id_centre`).
* `TensorCat.FinTensorCat.Product.exists_centre_equivalence`: a functor exhibiting the centre of
  a monoidal category `X` as the Deligne product of `Z(C)` and `Z(D)`, braided for the reversed
  braiding of `Z(D)`, gives a braided equivalence `Z(X) ≌ Z(A)` over it, so that the unit of
  `Z(X)` has scalar endomorphisms too.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

noncomputable section

universe w v u

namespace TensorCat.FinTensorCat.Product

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}
  [IsSemisimple C.carrier] [IsSemisimple D.carrier]
  {A : FinTensorCat.{w, v, v + 1} k} (P : Product C.ulift D.ulift.mop A)

include P in
/-- The centre of `C ⊠ Dᵐᵒᵖ` is a fusion category. -/
theorem isFusion_centre (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) :
    IsFusion k (DrinfeldCenter A.carrier) := by
  have := C.isMultifusion_of_isSemisimple
  have := D.isMultifusion_of_isSemisimple
  have := D.isSemisimple_mop
  have := D.mop.isMultifusion_of_isSemisimple
  have hT := P.isDeligneProduct_smallFunctor
  have := hT.isMultifusion
  have hDm : MonoidalCategory.IsIndecomposable D.mop.carrier := hD.mop
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
  obtain ⟨V, S, hV⟩ := exists_simple_retract_unit k hDm.1
  have : Simple (P.smallFunctor.obj (U, V)) := hT.simple_obj_multifusion
  exact Column.isFusion_center k (prodRetract P.smallFunctor R S)
    (hT.exists_mem_prodRetract R S (Column.exists_mem_of_isIndecomposable k R hC)
      (Column.exists_mem_of_isIndecomposable k S hDm))

include P in
/-- The unit of the centre of `C ⊠ Dᵐᵒᵖ` has scalar endomorphisms. -/
theorem exists_eq_smul_id_centre (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier)
    (f : 𝟙_ (DrinfeldCenter A.carrier) ⟶ 𝟙_ (DrinfeldCenter A.carrier)) :
    ∃ t : k, f = t • 𝟙 _ :=
  have := P.isFusion_centre hC hD
  IsLocallyFinite.exists_eq_smul_id_of_simple k _ (IsFusion.simple_unit k _) f

/-- **The centre over which the Deligne product lives is that of `C ⊠ Dᵐᵒᵖ`.** -/
theorem exists_centre_equivalence (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier)
    {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
    [MonoidalPreadditive X] [MonoidalLinear k X]
    {φ : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter X} [φ.Monoidal]
    (hb : letI := reverseBraiding (DrinfeldCenter D.carrier); IsProdBraided φ)
    (hφ : IsDeligneProduct k φ) :
    ∃ (Ψ : DrinfeldCenter X ⥤ DrinfeldCenter A.carrier) (_ : Ψ.Braided)
      (e : φ ⋙ Ψ ≅ P.centreFunctor), Ψ.IsEquivalence ∧ Ψ.Additive ∧ Ψ.Linear k ∧
        NatTrans.IsMonoidal e.hom ∧
          ∀ f : 𝟙_ (DrinfeldCenter X) ⟶ 𝟙_ (DrinfeldCenter X), ∃ t : k, f = t • 𝟙 _ := by
  let _ := reverseBraiding (DrinfeldCenter D.carrier)
  obtain ⟨Ψ, hΨ, e, hΨe, hΨa, hΨl, he⟩ := hφ.exists_monoidal_equivalence hb
    (P.isDeligneProduct_centreFunctor hC hD) P.isProdBraided_centreFunctor
  refine ⟨Ψ, hΨ, e, hΨe, hΨa, hΨl, he, fun f => ?_⟩
  let i := Functor.Monoidal.εIso Ψ
  obtain ⟨t, ht⟩ := P.exists_eq_smul_id_centre hC hD (i.hom ≫ Ψ.map f ≫ i.inv)
  refine ⟨t, Ψ.map_injective ?_⟩
  rw [Ψ.map_smul, Ψ.map_id, ← cancel_epi i.hom, ← cancel_mono i.inv, Category.assoc, ht]
  simp

end TensorCat.FinTensorCat.Product
