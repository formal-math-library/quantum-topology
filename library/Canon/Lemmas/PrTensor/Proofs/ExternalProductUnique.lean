/-
Two bimodule categories have exactly one external product, up to equivalence.
-/
import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.ProductFunctorExistence

/-!
# Existence and uniqueness of external products of bimodule categories

* `PrTensor.BimodCatB.ExternalProduct.exists_hom_isEquivalence`: two external products are related
  by a bimodule functor that is an equivalence and carries `m ⊠ n` to `m ⊠ n`.
* `PrTensor.BimodCatB.exists_externalProduct_forall_equivalence`: any two bimodule categories have
  an external product, and only one up to such equivalences.
-/

universe u

namespace PrTensor.BimodCatB

open CategoryTheory

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁}
  {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
  {P P' : BimodCatB A B}

/-- Products of the identities in opposite directions are inverse to each other. -/
private theorem IsProductFunctor.nonempty_comp_iso {E : ExternalProduct M N TA TB P}
    {E' : ExternalProduct M N TA TB P'} {H : P ⟶ P'} {K : P' ⟶ P}
    (hH : IsProductFunctor E E' (𝟙 M) (𝟙 N) H) (hK : IsProductFunctor E' E (𝟙 M) (𝟙 N) K) :
    Nonempty (𝟭 P.carrier ≅ H.toBimoduleFunctor.toFunctor ⋙ K.toBimoduleFunctor.toFunctor) := by
  obtain ⟨e, he, -⟩ := hH
  obtain ⟨e', he', -⟩ := hK
  have := P.isLocallyPresentable
  have hc {X Y : BimodCatB A B} (G : X ⟶ Y) :
      IsCocontinuousLinear k G.toBimoduleFunctor.toFunctor :=
    ⟨G.toBimoduleFunctor.isRightExactLinear.1, G.toBimoduleFunctor.isRightExactLinear.2.1,
      G.preservesColimits⟩
  obtain ⟨i⟩ := E.isDeligneKellyProduct.nonempty_iso ((hc H).comp k (hc K)) (hc (𝟙 P))
    (fun m n => K.toBimoduleFunctor.toFunctor.mapIso (e m n) ≪≫ e' m n)
    fun {m m' n n'} f g => by
      have h := (K.toBimoduleFunctor.toFunctor.map_comp _ _).symm.trans
        ((congrArg K.toBimoduleFunctor.toFunctor.map (he f g)).trans
          (K.toBimoduleFunctor.toFunctor.map_comp _ _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e' m' n').hom) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he' f g)).trans
          (Category.assoc _ _ _).symm)))
  exact ⟨i.symm⟩

/-- Two external products of the same bimodule categories are related by an equivalence of bimodule
categories that is the product of the identities. -/
theorem ExternalProduct.exists_hom_isEquivalence (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M N TA TB P') :
    ∃ H : P ⟶ P', IsProductFunctor E E' (𝟙 M) (𝟙 N) H ∧
      H.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨H, hH⟩ := exists_isProductVia E E' (𝟙 M) (𝟙 N)
  obtain ⟨K, hK⟩ := exists_isProductVia E' E (𝟙 M) (𝟙 N)
  obtain ⟨i⟩ := IsProductFunctor.nonempty_comp_iso hH hK
  obtain ⟨j⟩ := IsProductFunctor.nonempty_comp_iso hK hH
  exact ⟨H, hH, (CategoryTheory.Equivalence.mk _ _ i j.symm).isEquivalence_functor⟩

variable (M N TA TB) in
/-- Any two bimodule categories have an external product, and it is unique up to the equivalences of
bimodule categories that are products of the identities. -/
theorem exists_externalProduct_forall_equivalence :
    ∃ (P : BimodCatB A B) (E : ExternalProduct M N TA TB P),
      ∀ (P' : BimodCatB A B) (E' : ExternalProduct M N TA TB P'),
        ∃ H : P ⟶ P', IsProductFunctor E E' (𝟙 M) (𝟙 N) H ∧
          H.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨P, ⟨E⟩⟩ := BraidedDualizability.exists_externalProduct M N TA TB
  exact ⟨P, E, fun _ E' => E.exists_hom_isEquivalence E'⟩

end PrTensor.BimodCatB
