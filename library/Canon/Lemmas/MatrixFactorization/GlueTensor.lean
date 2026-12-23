/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ExclusionTwoRows

/-!
# Gluing to a tensor product, in two stages

Let `B` be a graded factorization isomorphic to a tensor product `R ⊗ K`.  The tensor product
`M ⊗ B`, restricted to the variables `κ` along a composite `f₂ ∘ f₁` of two injections of
variable sets, is isomorphic to `(M ⊗ R) ⊗ K` restricted along `f₂` and then along `f₁`: the
isomorphism of `B` with `R ⊗ K`, the associator, and the restriction in stages.  The
isomorphism is natural in `M` and in the pair `(B, R)`.

## Main definitions

* `MatrixFactorization.GradedFactorization.restrictTensorSplitIso`: the isomorphism.

## Main results

* `MatrixFactorization.GradedFactorization.restrictTensorSplitIso_hom_naturality`: naturality in
  `M`.
* `MatrixFactorization.GradedFactorization.restrictTensorSplitIso_hom_comm`: naturality in the
  pair `(B, R)`.
-/

open CategoryTheory

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ κ' : Type} {n : ℕ} {v u₀ u₁ u₂ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}

namespace GradedFactorization

/-- The tensor product `M ⊗ B`, where `B` is isomorphic to `R ⊗ K`, restricted along the
composite `f₂ ∘ f₁` of two injections of variable sets, is isomorphic to `(M ⊗ R) ⊗ K`
restricted along `f₂` and then along `f₁`. -/
noncomputable def restrictTensorSplitIso {f₁ : κ → κ'} {f₂ : κ' → ι}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {B : GradedFactorization ι n u₀} {R : GradedFactorization ι n u₁}
    (K : GradedFactorization ι n u₂) (hRK : u₁ + u₂ = u₀) (e : B ≅ (R.tensor K).ofEq hRK)
    (hB : v + u₀ = MvPolynomial.rename (f₂ ∘ f₁) w)
    (h : v + u₁ + u₂ = MvPolynomial.rename f₂ (MvPolynomial.rename f₁ w))
    (M : GradedFactorization ι n v) :
    ((M.tensor B).ofEq hB).restrict (f₂ ∘ f₁) (hf₂.comp hf₁) ≅
      ((((M.tensor R).tensor K).ofEq h).restrict f₂ hf₂).restrict f₁ hf₁ :=
  (restrictFunctor (f₂ ∘ f₁) (hf₂.comp hf₁) n w).mapIso
      ((ofEqFunctor hB).mapIso (M.tensorLeftIso e) ≪≫
        (tensorAssoc M R K (h.trans (MvPolynomial.rename_rename f₁ f₂ w))
          ((congrArg (v + ·) hRK).trans hB)).symm) ≪≫
    restrictCompIso hf₂ hf₁ (((M.tensor R).tensor K).ofEq h)

/-- The isomorphism `restrictTensorSplitIso` on the underlying modules: the isomorphism of `B`
with `R ⊗ K` in the second factor, followed by the inverse of the associator. -/
theorem restrictTensorSplitIso_hom_apply {f₁ : κ → κ'} {f₂ : κ' → ι}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {B : GradedFactorization ι n u₀} {R : GradedFactorization ι n u₁}
    (K : GradedFactorization ι n u₂) (hRK : u₁ + u₂ = u₀) (e : B ≅ (R.tensor K).ofEq hRK)
    (hB : v + u₀ = MvPolynomial.rename (f₂ ∘ f₁) w)
    (h : v + u₁ + u₂ = MvPolynomial.rename f₂ (MvPolynomial.rename f₁ w))
    (M : GradedFactorization ι n v) (t : M.carrier ⊗[MvPolynomial ι ℚ] B.carrier) :
    (restrictTensorSplitIso hf₁ hf₂ K hRK e hB h M).hom.1 t
      = (TensorProduct.assoc (MvPolynomial ι ℚ) M.carrier R.carrier K.carrier).symm
          (TensorProduct.map LinearMap.id e.hom.1 t) :=
  restrictCompIso_hom_apply hf₂ hf₁ (((M.tensor R).tensor K).ofEq h) _

/-- The isomorphism `restrictTensorSplitIso` is natural in `M`. -/
theorem restrictTensorSplitIso_hom_naturality {f₁ : κ → κ'} {f₂ : κ' → ι}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {B : GradedFactorization ι n u₀} {R : GradedFactorization ι n u₁}
    (K : GradedFactorization ι n u₂) (hRK : u₁ + u₂ = u₀) (e : B ≅ (R.tensor K).ofEq hRK)
    (hB : v + u₀ = MvPolynomial.rename (f₂ ∘ f₁) w)
    (h : v + u₁ + u₂ = MvPolynomial.rename f₂ (MvPolynomial.rename f₁ w))
    {M M' : GradedFactorization ι n v} (φ : M ⟶ M') :
    (restrictFunctor (f₂ ∘ f₁) (hf₂.comp hf₁) n w).map ((ofEqFunctor hB).map
        (GradedFactorization.tensorMap φ (𝟙 B)))
        ≫ (restrictTensorSplitIso hf₁ hf₂ K hRK e hB h M').hom
      = (restrictTensorSplitIso hf₁ hf₂ K hRK e hB h M).hom
        ≫ (restrictFunctor f₁ hf₁ n w).map
          ((restrictFunctor f₂ hf₂ n (MvPolynomial.rename f₁ w)).map ((ofEqFunctor h).map
            (GradedFactorization.tensorMap (GradedFactorization.tensorMap φ (𝟙 R)) (𝟙 K)))) := by
  have h4 : ∀ (g : B.carrier →ₗ[MvPolynomial ι ℚ] R.carrier ⊗[MvPolynomial ι ℚ] K.carrier)
      (t : M.carrier ⊗[MvPolynomial ι ℚ] B.carrier),
      TensorProduct.map φ.1 (TensorProduct.map (LinearMap.id : R.carrier →ₗ[_] R.carrier)
        (LinearMap.id : K.carrier →ₗ[_] K.carrier)) (TensorProduct.map LinearMap.id g t) =
      TensorProduct.map LinearMap.id g (TensorProduct.map φ.1 LinearMap.id t) := by
    intro g t
    rw [TensorProduct.map_id]
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul x y => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have h1 := restrictTensorSplitIso_hom_apply hf₁ hf₂ K hRK e hB h M'
    (TensorProduct.map φ.1 LinearMap.id t)
  have h2 := restrictTensorSplitIso_hom_apply hf₁ hf₂ K hRK e hB h M t
  have h3 := TensorProduct.map_map_assoc_symm φ.1 (LinearMap.id : R.carrier →ₗ[_] R.carrier)
    (LinearMap.id : K.carrier →ₗ[_] K.carrier) (TensorProduct.map LinearMap.id e.hom.1 t)
  exact h1.trans ((congrArg _ (h4 e.hom.1 t).symm).trans (h3.symm.trans (congrArg _ h2.symm)))

/-- The isomorphism `restrictTensorSplitIso` is natural in the pair `(B, R)`: a homomorphism
`ψ : B ⟶ B'` which corresponds to `ρ ⊗ 1` under the isomorphisms of `B`, `B'` with `R ⊗ K`,
`R' ⊗ K` goes to `(1 ⊗ ρ) ⊗ 1`. -/
theorem restrictTensorSplitIso_hom_comm {f₁ : κ → κ'} {f₂ : κ' → ι}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {B B' : GradedFactorization ι n u₀} {R R' : GradedFactorization ι n u₁}
    (K : GradedFactorization ι n u₂) (hRK : u₁ + u₂ = u₀) (e : B ≅ (R.tensor K).ofEq hRK)
    (e' : B' ≅ (R'.tensor K).ofEq hRK)
    (hB : v + u₀ = MvPolynomial.rename (f₂ ∘ f₁) w)
    (h : v + u₁ + u₂ = MvPolynomial.rename f₂ (MvPolynomial.rename f₁ w))
    (ψ : B ⟶ B') (ρ : R ⟶ R')
    (hψ : ψ ≫ e'.hom = e.hom ≫ (ofEqFunctor hRK).map (GradedFactorization.tensorMap ρ (𝟙 K)))
    (M : GradedFactorization ι n v) :
    (restrictFunctor (f₂ ∘ f₁) (hf₂.comp hf₁) n w).map ((ofEqFunctor hB).map
        (GradedFactorization.tensorMap (𝟙 M) ψ))
        ≫ (restrictTensorSplitIso hf₁ hf₂ K hRK e' hB h M).hom
      = (restrictTensorSplitIso hf₁ hf₂ K hRK e hB h M).hom
        ≫ (restrictFunctor f₁ hf₁ n w).map
          ((restrictFunctor f₂ hf₂ n (MvPolynomial.rename f₁ w)).map ((ofEqFunctor h).map
            (GradedFactorization.tensorMap (GradedFactorization.tensorMap (𝟙 M) ρ) (𝟙 K)))) := by
  have hψ' : ∀ y : B.carrier, e'.hom.1 (ψ.1 y) =
      TensorProduct.map ρ.1 (LinearMap.id : K.carrier →ₗ[_] K.carrier) (e.hom.1 y) := fun y =>
    LinearMap.congr_fun (congrArg Subtype.val hψ) y
  have h4 : ∀ (g : B.carrier →ₗ[MvPolynomial ι ℚ] R.carrier ⊗[MvPolynomial ι ℚ] K.carrier)
      (g' : B'.carrier →ₗ[MvPolynomial ι ℚ] R'.carrier ⊗[MvPolynomial ι ℚ] K.carrier),
      (∀ y : B.carrier, g' (ψ.1 y) =
        TensorProduct.map ρ.1 (LinearMap.id : K.carrier →ₗ[_] K.carrier) (g y)) →
      ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] B.carrier,
      TensorProduct.map (LinearMap.id : M.carrier →ₗ[_] M.carrier)
        (TensorProduct.map ρ.1 (LinearMap.id : K.carrier →ₗ[_] K.carrier))
        (TensorProduct.map LinearMap.id g t) =
      TensorProduct.map LinearMap.id g' (TensorProduct.map LinearMap.id ψ.1 t) := by
    intro g g' hg t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul x y => exact congrArg (fun z => x ⊗ₜ[MvPolynomial ι ℚ] z) (hg y).symm
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have h1 := restrictTensorSplitIso_hom_apply hf₁ hf₂ K hRK e' hB h M
    (TensorProduct.map LinearMap.id ψ.1 t)
  have h2 := restrictTensorSplitIso_hom_apply hf₁ hf₂ K hRK e hB h M t
  have h3 := TensorProduct.map_map_assoc_symm (LinearMap.id : M.carrier →ₗ[_] M.carrier) ρ.1
    (LinearMap.id : K.carrier →ₗ[_] K.carrier) (TensorProduct.map LinearMap.id e.hom.1 t)
  exact h1.trans ((congrArg _ (h4 e.hom.1 e'.hom.1 hψ' t).symm).trans
    (h3.symm.trans (congrArg _ h2.symm)))

end GradedFactorization

end MatrixFactorization
