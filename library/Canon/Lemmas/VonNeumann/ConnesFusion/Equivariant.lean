import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality

/-!
# Fusions of equivariantly identified bimodules

A fusion of bimodules sees only the action of the middle algebra. So bimodules identified by
unitaries that commute with that action have unitarily equivalent fusions, whatever the outer
algebras are.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_unitary_of_equivariant`: the unitary.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

variable {H K L H' L' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {M' : VonNeumannAlgebra H'} {P' : VonNeumannAlgebra L'}
  {S : StandardForm N} {X : Bimodule M N} {X' : Bimodule M' N} {Y : Bimodule N P}
  {Y' : Bimodule N P'}

/-- **Fusions see only the middle algebra.** -/
theorem exists_unitary_of_equivariant (F : RelativeTensorProduct S X Y)
    (F' : RelativeTensorProduct S X' Y') (V : X.space ≃ₗᵢ[ℂ] X'.space)
    (hV : ∀ y, (V : X.space →L[ℂ] X'.space) ∘L (X.right y).unop =
      (X'.right y).unop ∘L (V : X.space →L[ℂ] X'.space))
    (W : Y.space ≃ₗᵢ[ℂ] Y'.space) (hW : ∀ n v, W (Y.left n v) = Y'.left n (W v)) :
    ∃ e : F.toBimodule.space ≃ₗᵢ[ℂ] F'.toBimodule.space,
      ∀ ξ η, e (F.tmul ξ η) =
        F'.tmul (S.boundedVectorsComp (V : X.space →L[ℂ] X'.space) hV ξ) (W η) := by
  let c := S.boundedVectorsComp (V : X.space →L[ℂ] X'.space) hV
  let f : S.boundedVectors X →ₗ[ℂ] Y.space →ₗ[ℂ] F'.toBimodule.space :=
    (F'.tmulₗ ∘ₗ c).compl₂ W.toLinearEquiv.toLinearMap
  have hf : ∀ ξ η, f ξ η = F'.tmul (c ξ) (W η) := fun _ _ => rfl
  have hinner : ∀ ξ ξ', innerN (c ξ) (c ξ') = innerN ξ ξ' := fun ξ ξ' => by
    refine S.rep_injective (ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_)
    rw [inner_rep_innerN, inner_rep_innerN]
    exact V.inner_map_map _ _
  obtain ⟨Φ, hΦ⟩ := F.exists_lift f fun ξ ξ' η η' => by
    rw [hf, hf, F'.inner_tmul, hinner, ← hW, W.inner_map_map]
  have hsurj : Function.Surjective Φ := by
    have hc : IsClosed (Set.range Φ) := Φ.isometry.isClosedEmbedding.isClosed_range
    have hd : Dense (Set.range Φ) := by
      refine F'.dense_span.mono ?_
      show _ ≤ LinearMap.range Φ.toLinearMap
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨ξ', η'⟩, rfl⟩
      have hV' : ∀ y, (V.symm : X'.space →L[ℂ] X.space) ∘L (X'.right y).unop =
          (X.right y).unop ∘L (V.symm : X'.space →L[ℂ] X.space) := fun y =>
        ContinuousLinearMap.ext fun v => V.injective <| by
          show V (V.symm ((X'.right y).unop v)) = V ((X.right y).unop (V.symm v))
          rw [V.apply_symm_apply]
          exact (congrArg (X'.right y).unop (V.apply_symm_apply v)).symm.trans
            (DFunLike.congr_fun (hV y) (V.symm v)).symm
      refine ⟨F.tmul (S.boundedVectorsComp _ hV' ξ') (W.symm η'), ?_⟩
      show Φ _ = _
      rw [hΦ, hf, W.apply_symm_apply]
      exact congrArg (fun ζ => F'.tmul ζ η') (Subtype.ext (ContinuousLinearMap.ext fun v =>
        V.apply_symm_apply _))
    exact fun v => (hc.closure_eq ▸ hd.closure_eq ▸ Set.mem_univ v : v ∈ Set.range Φ)
  exact ⟨LinearIsometryEquiv.ofSurjective Φ hsurj, fun ξ η => hΦ ξ η⟩

end VonNeumannAlgebra.RelativeTensorProduct
