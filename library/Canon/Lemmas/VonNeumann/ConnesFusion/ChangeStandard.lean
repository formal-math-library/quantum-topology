/-
Connes fusions over two standard forms.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Connes fusions over two standard forms

The unitary between two standard forms of the middle algebra carries bounded vectors to bounded
vectors, so a Connes fusion does not depend on the standard form used to form it.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_unitary_change`: the unitary of bimodules.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S S' : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- **Fusions do not depend on the standard form.** -/
theorem exists_unitary_change (R : RelativeTensorProduct S X Y)
    (R' : RelativeTensorProduct S' X Y) :
    ∃ e : R.toBimodule.space ≃ₗᵢ[ℂ] R'.toBimodule.space,
      (∀ x v, e (R.toBimodule.left x v) = R'.toBimodule.left x (e v)) ∧
        ∀ z v, e ((R.toBimodule.right z).unop v) = (R'.toBimodule.right z).unop (e v) := by
  obtain ⟨W, hW, -, hWr, -⟩ := S.exists_unitary S'
  have hmem : ∀ ξ : S.boundedVectors X,
      ξ.1 ∘L (W.symm : S'.space →L[ℂ] S.space) ∈ S'.boundedVectors X := fun ξ =>
    mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => by
      show ξ.1 (W.symm ((S'.right y).unop v)) = (X.right y).unop (ξ.1 (W.symm v))
      obtain ⟨w, rfl⟩ := W.surjective v
      rw [← hWr, W.symm_apply_apply, W.symm_apply_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) w
  let c : S.boundedVectors X → S'.boundedVectors X := fun ξ => ⟨_, hmem ξ⟩
  have hc : ∀ ξ w, (c ξ).1 (W w) = ξ.1 w := fun ξ w => congrArg ξ.1 (W.symm_apply_apply w)
  have hN : ∀ ξ ξ', innerN (c ξ) (c ξ') = innerN ξ ξ' := fun ξ ξ' =>
    S'.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      obtain ⟨v, rfl⟩ := W.surjective v
      obtain ⟨w, rfl⟩ := W.surjective w
      rw [inner_rep_innerN, hc, hc, ← hW, W.inner_map_map, inner_rep_innerN]
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq
    (fun p : S.boundedVectors X × Y.space => R.tmul p.1 p.2)
    (fun p : S.boundedVectors X × Y.space => R'.tmul (c p.1) p.2)
    (fun p q => by rw [R.inner_tmul, R'.inner_tmul, hN]) R.dense_span <| by
      refine R'.dense_span.mono (Submodule.span_mono ?_)
      rintro _ ⟨⟨ξ, y⟩, rfl⟩
      have hξ : ξ.1 ∘L (W : S.space →L[ℂ] S'.space) ∈ S.boundedVectors X :=
        mem_boundedVectors.2 fun z => ContinuousLinearMap.ext fun v => by
          show ξ.1 (W ((S.right z).unop v)) = (X.right z).unop (ξ.1 (W v))
          rw [hWr]
          exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 z) (W v)
      exact ⟨(⟨_, hξ⟩, y), congrArg (R'.tmul · y)
        (Subtype.ext (ContinuousLinearMap.ext fun v => congrArg ξ.1 (W.apply_symm_apply v)))⟩
  have he' : ∀ ξ η, e (R.tmul ξ η) = R'.tmul (c ξ) η := fun ξ η => he (ξ, η)
  refine ⟨e, fun x v => ?_, fun z v => ?_⟩
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L R.toBimodule.left x =
        R'.toBimodule.left x ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      R.ext_tmul fun ξ η => by
        show e (R.toBimodule.left x (R.tmul ξ η)) = R'.toBimodule.left x (e (R.tmul ξ η))
        rw [R.left_tmul_comp, he', he', R'.left_tmul_comp]
        rfl
    exact DFunLike.congr_fun h v
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (R.toBimodule.right z).unop =
        (R'.toBimodule.right z).unop ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      R.ext_tmul fun ξ η => by
        show e ((R.toBimodule.right z).unop (R.tmul ξ η)) =
          (R'.toBimodule.right z).unop (e (R.tmul ξ η))
        rw [R.tmul_right, he', he', R'.tmul_right]
    exact DFunLike.congr_fun h v

end VonNeumannAlgebra.RelativeTensorProduct
