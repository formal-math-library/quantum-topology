/-
A Connes fusion pulled back along an isomorphism of the middle algebras.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# Connes fusions pulled back along an isomorphism of the middle algebras

Let an isomorphism `σ : N' → N` and unitaries of two bimodules over `N'` with two over `N` respect
all four actions. A fusion of the latter is, on the same space and with the same outer actions, a
fusion of the former over the standard form pulled back along `σ`.

## Main definitions

* `VonNeumannAlgebra.RelativeTensorProduct.pullMiddle`: the fusion over `N'`.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

variable {H K K' L : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {N' : VonNeumannAlgebra K'}
  {P : VonNeumannAlgebra L} {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
  {X' : Bimodule M N'} {Y' : Bimodule N' P}

/-- A unitary that respects the right actions along `σ` carries bounded vectors over the
pulled back standard form to bounded vectors. -/
theorem comp_mem_boundedVectors_pullback (σ : NormalStarAlgHom N' N)
    (hσ : Function.Bijective σ.toStarAlgHom) (U : X'.space ≃ₗᵢ[ℂ] X.space)
    (hU : ∀ y v, U ((X'.right y).unop v) = (X.right (σ y)).unop (U v))
    (ξ : (S.pullback σ hσ).boundedVectors X') :
    (U : X'.space →L[ℂ] X.space) ∘L ξ.1 ∈ S.boundedVectors X :=
  mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => by
    obtain ⟨n, rfl⟩ := hσ.2 y
    show U (ξ.1 ((S.right (σ n)).unop v)) = (X.right (σ n)).unop (U (ξ.1 v))
    rw [← hU]
    exact congrArg U (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 n) v)

/-- **A fusion pulled back along an isomorphism of the middle algebras.** -/
def pullMiddle (R : RelativeTensorProduct S X Y) (σ : NormalStarAlgHom N' N)
    (hσ : Function.Bijective σ.toStarAlgHom) (U : X'.space ≃ₗᵢ[ℂ] X.space)
    (hUl : ∀ x v, U (X'.left x v) = X.left x (U v))
    (hUr : ∀ y v, U ((X'.right y).unop v) = (X.right (σ y)).unop (U v))
    (V : Y'.space ≃ₗᵢ[ℂ] Y.space) (hVl : ∀ y v, V (Y'.left y v) = Y.left (σ y) (V v))
    (hVr : ∀ z v, V ((Y'.right z).unop v) = (Y.right z).unop (V v)) :
    RelativeTensorProduct (S.pullback σ hσ) X' Y' where
  toBimodule := R.toBimodule
  tmul ξ η := R.tmul ⟨_, comp_mem_boundedVectors_pullback σ hσ U hUr ξ⟩ (V η)
  inner_tmul ξ ξ' η η' := by
    have hN : σ (innerN ξ ξ') =
        innerN (S := S) (X := X) ⟨_, comp_mem_boundedVectors_pullback σ hσ U hUr ξ⟩
          ⟨_, comp_mem_boundedVectors_pullback σ hσ U hUr ξ'⟩ :=
      S.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
        refine Eq.trans ?_ (inner_rep_innerN (S := S) (X := X) _ _ w v).symm
        exact (inner_rep_innerN (S := S.pullback σ hσ) ξ ξ' w v).trans (U.inner_map_map _ _).symm
    rw [R.inner_tmul, ← hN, ← hVl, V.inner_map_map]
  dense_span := R.dense_span.mono <| Submodule.span_mono <| by
    rintro _ ⟨⟨ξ, y⟩, rfl⟩
    refine ⟨(⟨(U.symm : X.space →L[ℂ] X'.space) ∘L ξ.1, mem_boundedVectors.2 fun n =>
      ContinuousLinearMap.ext fun v => U.injective ?_⟩, V.symm y), congr_arg₂ R.tmul
        (Subtype.ext (ContinuousLinearMap.ext fun v => U.apply_symm_apply _))
        (V.apply_symm_apply y)⟩
    show U (U.symm (ξ.1 ((S.right (σ n)).unop v))) = U ((X'.right n).unop (U.symm (ξ.1 v)))
    rw [U.apply_symm_apply, hUr, U.apply_symm_apply]
    exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 (σ n)) v
  left_tmul x ξ ξ' η h := R.left_tmul x _ _ _ <| ContinuousLinearMap.ext fun v => by
    show U (ξ'.1 v) = X.left x (U (ξ.1 v))
    rw [h]
    exact hUl x _
  tmul_right z ξ η := by rw [R.tmul_right, hVr]

end VonNeumannAlgebra.RelativeTensorProduct
