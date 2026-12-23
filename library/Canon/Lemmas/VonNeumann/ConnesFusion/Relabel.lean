import Canon.Lemmas.VonNeumann.ConnesFusion.ChangeStandard
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# Connes fusions along an isomorphism of the middle algebras

Let an isomorphism `σ : N → N'` and unitaries of the two factors of a fusion over `N` with those
of a fusion over `N'` respect the middle actions. Then the two fusions are unitarily the same, and
the unitary respects every pair of outer elements that those of the factors respect.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_unitary_relabel`: the unitary.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

variable {H H' K K' L L' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {N' : VonNeumannAlgebra K'} {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}
  {S : StandardForm N} {S' : StandardForm N'} {X : Bimodule M N} {Y : Bimodule N P}
  {X' : Bimodule M' N'} {Y' : Bimodule N' P'}

/-- **Fusions along an isomorphism of the middle algebras.** -/
theorem exists_unitary_relabel (R : RelativeTensorProduct S X Y)
    (R' : RelativeTensorProduct S' X' Y') (σ : NormalStarAlgHom N N')
    (hσ : Function.Bijective σ.toStarAlgHom) (U : X.space ≃ₗᵢ[ℂ] X'.space)
    (hU : ∀ n v, U ((X.right n).unop v) = (X'.right (σ n)).unop (U v))
    (V : Y.space ≃ₗᵢ[ℂ] Y'.space) (hV : ∀ n v, V (Y.left n v) = Y'.left (σ n) (V v)) :
    ∃ e : R.toBimodule.space ≃ₗᵢ[ℂ] R'.toBimodule.space,
      (∀ m m', (∀ v, U (X.left m v) = X'.left m' (U v)) →
        ∀ v, e (R.toBimodule.left m v) = R'.toBimodule.left m' (e v)) ∧
      ∀ z z', (∀ v, V ((Y.right z).unop v) = (Y'.right z').unop (V v)) →
        ∀ v, e ((R.toBimodule.right z).unop v) = (R'.toBimodule.right z').unop (e v) := by
  let S₁ : StandardForm N := S'.pullback σ hσ
  obtain ⟨R₁⟩ := S₁.nonempty_relativeTensorProduct X Y
  obtain ⟨e₁, hl₁, hr₁⟩ := R.exists_unitary_change R₁
  have hmem : ∀ ξ : S₁.boundedVectors X,
      (U : X.space →L[ℂ] X'.space) ∘L ξ.1 ∈ S'.boundedVectors X' := fun ξ =>
    mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => by
      obtain ⟨n, rfl⟩ := hσ.2 y
      show U (ξ.1 ((S'.right (σ n)).unop v)) = (X'.right (σ n)).unop (U (ξ.1 v))
      rw [← hU]
      exact congrArg U (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 n) v)
  let c : S₁.boundedVectors X → S'.boundedVectors X' := fun ξ => ⟨_, hmem ξ⟩
  have hN : ∀ ξ ξ', σ (innerN ξ ξ') = innerN (c ξ) (c ξ') := fun ξ ξ' =>
    S'.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      refine Eq.trans ?_ (inner_rep_innerN (S := S') (c ξ) (c ξ') w v).symm
      exact (inner_rep_innerN (S := S₁) ξ ξ' w v).trans (U.inner_map_map _ _).symm
  obtain ⟨e₂, he⟩ := exists_unitary_of_inner_eq
    (fun p : S₁.boundedVectors X × Y.space => R₁.tmul p.1 p.2)
    (fun p : S₁.boundedVectors X × Y.space => R'.tmul (c p.1) (V p.2))
    (fun p q => by rw [R₁.inner_tmul, R'.inner_tmul, ← hN, ← hV, V.inner_map_map])
    R₁.dense_span <| by
      refine R'.dense_span.mono (Submodule.span_mono ?_)
      rintro _ ⟨⟨ξ, y⟩, rfl⟩
      refine ⟨(⟨(U.symm : X'.space →L[ℂ] X.space) ∘L ξ.1, mem_boundedVectors.2 fun n =>
        ContinuousLinearMap.ext fun v => U.injective ?_⟩, V.symm y), congr_arg₂ R'.tmul
          (Subtype.ext (ContinuousLinearMap.ext fun v => U.apply_symm_apply _))
          (V.apply_symm_apply y)⟩
      show U (U.symm (ξ.1 ((S'.right (σ n)).unop v))) = U ((X.right n).unop (U.symm (ξ.1 v)))
      rw [U.apply_symm_apply, hU, U.apply_symm_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 (σ n)) v
  refine ⟨e₁.trans e₂, fun m m' hm v => ?_, fun z z' hz v => ?_⟩
  · show e₂ (e₁ (R.toBimodule.left m v)) = R'.toBimodule.left m' (e₂ (e₁ v))
    rw [hl₁]
    refine DFunLike.congr_fun (R₁.ext_tmul
      (A := (e₂ : R₁.toBimodule.space →L[ℂ] R'.toBimodule.space) ∘L R₁.toBimodule.left m)
      (B := R'.toBimodule.left m' ∘L (e₂ : R₁.toBimodule.space →L[ℂ] R'.toBimodule.space))
      fun ξ η => ?_) (e₁ v)
    show e₂ (R₁.toBimodule.left m (R₁.tmul ξ η)) = R'.toBimodule.left m' (e₂ (R₁.tmul ξ η))
    rw [R₁.left_tmul_comp, he (_, η), he (ξ, η), R'.left_tmul_comp]
    exact congrArg (fun t => R'.tmul t (V η))
      (Subtype.ext (ContinuousLinearMap.ext fun w => hm (ξ.1 w)))
  · show e₂ (e₁ ((R.toBimodule.right z).unop v)) = (R'.toBimodule.right z').unop (e₂ (e₁ v))
    rw [hr₁]
    refine DFunLike.congr_fun (R₁.ext_tmul
      (A := (e₂ : R₁.toBimodule.space →L[ℂ] R'.toBimodule.space) ∘L (R₁.toBimodule.right z).unop)
      (B := (R'.toBimodule.right z').unop ∘L (e₂ : R₁.toBimodule.space →L[ℂ] R'.toBimodule.space))
      fun ξ η => ?_) (e₁ v)
    show e₂ ((R₁.toBimodule.right z).unop (R₁.tmul ξ η)) =
      (R'.toBimodule.right z').unop (e₂ (R₁.tmul ξ η))
    rw [R₁.tmul_right, he (ξ, _), he (ξ, η), R'.tmul_right]
    exact congrArg (R'.tmul (c ξ)) (hz η)

end VonNeumannAlgebra.RelativeTensorProduct
