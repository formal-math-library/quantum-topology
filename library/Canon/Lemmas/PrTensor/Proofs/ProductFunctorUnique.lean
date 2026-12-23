/-
Two bimodule functors have exactly one product, up to isomorphism.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductTransformation
import Canon.Lemmas.PrTensor.ProductFunctorExistence

/-!
# Existence and uniqueness of products of bimodule functors

* `PrTensor.BimodCatB.exists_isProductFunctor`: two bimodule functors have a product, and only one
  up to isomorphism.
-/

universe u

namespace PrTensor.BimodCatB

open CategoryTheory

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {M M' : BimodCatB A₁ B₁}
  {N N' : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
  {P P' : BimodCatB A B}

/-- **Two bimodule functors have exactly one product, up to isomorphism**, for given external
products of their sources and of their targets. -/
theorem exists_isProductFunctor (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : P ⟶ P', IsProductFunctor E E' F G H ∧
      ∀ H' : P ⟶ P', IsProductFunctor E E' F G H' → Nonempty (H' ≅ H) := by
  obtain ⟨H, e, he⟩ := exists_isProductVia E E' F G
  refine ⟨H, ⟨e, he⟩, fun H' ⟨e', he'⟩ => ?_⟩
  obtain ⟨γ, -, -, hγ⟩ := BraidedDualizability.exists_productTransformation he' he (𝟙 F) (𝟙 G)
  have := P'.isLocallyPresentable
  have h : IsIso γ.1 := E.isDeligneKellyProduct.isIso_of_isIso_app
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H')
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H) γ.1 fun m n => by
      have h' : γ.1.app ((E.functor.obj m).obj n) ≫ (e m n).hom = (e' m n).hom := by
        refine (hγ m n).trans ?_
        change _ ≫ (E'.functor.map (𝟙 _)).app _ ≫ (E'.functor.obj _).map (𝟙 _) = _
        simp
      rw [← Iso.eq_comp_inv] at h'
      rw [h']
      infer_instance
  obtain ⟨δ, h₁, h₂⟩ := (TensorCat.BimoduleFunctor.isIso_of_isIso_val
    (F := H'.toBimoduleFunctor) (G := H.toBimoduleFunctor) γ h).out
  exact ⟨⟨γ, δ, h₁, h₂⟩⟩

end PrTensor.BimodCatB
