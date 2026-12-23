/-
Uniqueness of the external product of two finite bimodule categories.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductFunctor
import Canon.Lemmas.TensorCat.DeligneUnique
import Canon.Lemmas.TensorCat.Dual.ExternalProduct

/-!
# Uniqueness of the external product of finite bimodule categories

* `TensorCat.FinBimodCat.ExternalProduct.exists_isEquivalence_isProductFunctor`: two external
  products of the same finite bimodule categories are equivalent as finite bimodule categories, by
  an equivalence that is compatible with the functors `(m, n) ↦ m ⊠ n`.
* `TensorCat.FinBimodCat.exists_externalProduct_unique`: every two finite bimodule categories have
  an external product, unique in this sense.
-/

namespace TensorCat

open CategoryTheory

universe w v

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, v + 1} k}

/-- The external product of two finite bimodule categories is unique up to equivalence: between
two presentations of external products of `M` and `N` over the same presentations of the acting
tensor categories, there is a bimodule functor that is an equivalence and that carries `m ⊠ n` to
`m ⊠ n`, naturally in `m` and `n` and compatibly with the isomorphisms of the two presentations. -/
theorem FinBimodCat.ExternalProduct.exists_isEquivalence_isProductFunctor {M : FinBimodCat k A₁ B₁}
    {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P P' : FinBimodCat k A B}
    (E : FinBimodCat.ExternalProduct M N TA TB P) (E' : FinBimodCat.ExternalProduct M N TA TB P') :
    ∃ H : P ⟶ P', H.toFunctor.IsEquivalence ∧ SubThreeCat.IsProductFunctor E E' (𝟙 M) (𝟙 N) H := by
  have hA : IsRexDense k TA.functor := by
    have h := TA.isDeligneTensorProduct.isRexDense
    rwa [Functor.uncurry_obj_curry_obj] at h
  have hB : IsRexDense k TB.functor := by
    have h := TB.isDeligneTensorProduct.isRexDense
    rwa [Functor.uncurry_obj_curry_obj] at h
  obtain ⟨H, e, he⟩ := FurtherTheorems.CentreMonoidality.exists_isProductFunctor hA hB E
    E.isDeligneTensorProduct.isRexDense E' (𝟙 M) (𝟙 N)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((E.functor.obj m).obj n) ≅ (E'.functor.obj m).obj n,
      ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
        H.toFunctor.map ((E.functor.map f).app n ≫ (E.functor.obj m').map g) ≫ (ψ m' n').hom =
          (ψ m n).hom ≫ (E'.functor.map f).app n ≫ (E'.functor.obj m').map g :=
    ⟨e, fun f g => he.1 f g⟩
  let φ : E.functor ⋙ (Functor.whiskeringRight _ _ _).obj H.toFunctor ≅ E'.functor :=
    NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => ψ m n)
      fun {n n'} g => by simpa using hψ (𝟙 m) g) fun {m m'} f => by
        ext n
        simpa using hψ f (𝟙 n)
  exact ⟨H, E.isDeligneTensorProduct.isEquivalence_of_postcomp H.toFunctor H.isRightExactLinear
    (E'.isDeligneTensorProduct.of_iso φ.symm), e, he⟩

/-- Every two finite bimodule categories have an external product over given presentations of the
acting tensor categories, and it is unique up to an equivalence of bimodule categories that carries
`m ⊠ n` to `m ⊠ n`. -/
theorem FinBimodCat.exists_externalProduct_unique (M : FinBimodCat k A₁ B₁)
    (N : FinBimodCat k A₂ B₂) (TA : FinTensorCat.Product A₁ A₂ A)
    (TB : FinTensorCat.Product B₁ B₂ B) :
    ∃ (P : FinBimodCat k A B) (E : FinBimodCat.ExternalProduct M N TA TB P),
      ∀ (P' : FinBimodCat k A B) (E' : FinBimodCat.ExternalProduct M N TA TB P'),
        ∃ H : P ⟶ P', H.toFunctor.IsEquivalence ∧
          SubThreeCat.IsProductFunctor E E' (𝟙 M) (𝟙 N) H := by
  obtain ⟨P, ⟨E⟩⟩ := FinBimodCat.exists_externalProduct M N TA TB
  exact ⟨P, E, fun _ E' => E.exists_isEquivalence_isProductFunctor E'⟩

end TensorCat
