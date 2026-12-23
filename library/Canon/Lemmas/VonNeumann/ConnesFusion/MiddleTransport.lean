/-
Connes fusions of bimodules with the same middle actions.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct

/-!
# Connes fusions with the same middle actions

The space of a fusion over `N` only depends on the actions of `N` on the two factors.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_unitary_of_middle`: the unitary.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H H' K L L' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

namespace RelativeTensorProduct

/-- **Only the middle actions matter.** Unitaries of the factors that commute with the actions of
the middle algebra give one of the fusions. -/
theorem exists_unitary_of_middle (R : RelativeTensorProduct S X Y) {X' : Bimodule M' N}
    {Y' : Bimodule N P'} (R' : RelativeTensorProduct S X' Y') (U : X'.space ≃ₗᵢ[ℂ] X.space)
    (hU : ∀ y v, U ((X'.right y).unop v) = (X.right y).unop (U v))
    (V : Y'.space ≃ₗᵢ[ℂ] Y.space) (hV : ∀ y v, V (Y'.left y v) = Y.left y (V v)) :
    ∃ e : R'.toBimodule.space ≃ₗᵢ[ℂ] R.toBimodule.space,
      ∀ (η : S.boundedVectors X') (ξ : S.boundedVectors X) x, (∀ v, ξ.1 v = U (η.1 v)) →
        e (R'.tmul η x) = R.tmul ξ (V x) := by
  let c : S.boundedVectors X' → S.boundedVectors X := fun η =>
    S.boundedVectorsComp U.toContinuousLinearEquiv.toContinuousLinearMap
      (fun y => ContinuousLinearMap.ext fun v => hU y v) η
  have hc : ∀ η v, (c η).1 v = U (η.1 v) := fun η v => rfl
  have hN : ∀ η η', innerN (c η) (c η') = innerN η η' := fun η η' =>
    S.rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      rw [inner_rep_innerN, inner_rep_innerN, hc, hc, U.inner_map_map]
  obtain ⟨e, he⟩ := exists_unitary_of_inner_eq
    (fun p : S.boundedVectors X' × Y'.space => R'.tmul p.1 p.2)
    (fun p : S.boundedVectors X' × Y'.space => R.tmul (c p.1) (V p.2))
    (fun p q => by rw [R'.inner_tmul, R.inner_tmul, hN, ← hV, V.inner_map_map]) R'.dense_span <| by
      refine R.dense_span.mono (Submodule.span_mono ?_)
      rintro _ ⟨⟨ξ, y⟩, rfl⟩
      refine ⟨(⟨U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L ξ.1,
        mem_boundedVectors.2 fun z => ContinuousLinearMap.ext fun v => U.injective ?_⟩,
          V.symm y), congr_arg₂ R.tmul (Subtype.ext (ContinuousLinearMap.ext fun v =>
            U.apply_symm_apply _)) (V.apply_symm_apply y)⟩
      show U (U.symm (ξ.1 ((S.right z).unop v))) = U ((X'.right z).unop (U.symm (ξ.1 v)))
      rw [U.apply_symm_apply, hU, U.apply_symm_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 z) v
  refine ⟨e, fun η ξ x h => (he (η, x)).trans ?_⟩
  rw [show c η = ξ from Subtype.ext (ContinuousLinearMap.ext fun v => (h v).symm)]

end RelativeTensorProduct

end VonNeumannAlgebra
