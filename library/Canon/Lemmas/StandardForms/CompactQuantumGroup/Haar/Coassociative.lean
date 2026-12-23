import Canon.Analysis.CStarAlgebra.MinTensorMap
import Canon.Lemmas.QuantumGroup.Haar.Convolution

/-!
# Convolution along a coassociative comultiplication

For a comultiplication `Δ : A → A ⊗ A` whose two iterates into `A ⊗ (A ⊗ A)` agree, the maps
`(id ⊗ φ) Δ` of states compose by convolution of the states, and this convolution is associative.
The iterate `Δ ⊗ id` is any continuous linear map with its values on elementary tensors.

The cancellation conditions may be written with `Δ a` on either side, the involution exchanging
the two forms.

## Main results

* `rightConv_rightConv_of_coassoc`, `conv_assoc_of_coassoc`.
* `dense_span_mul_comul_of_comul_mul`: the change of side in a cancellation condition.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- `id ⊗ g` as a continuous linear map. -/
def mapRightCLM {B C : Type u} [CStarAlgebra B] [CStarAlgebra C] (g : B →⋆ₐ[ℂ] C) :
    CStarMinTensor A B →L[ℂ] CStarMinTensor A C :=
  ⟨{ toFun := mapRight A g, map_add' := map_add _, map_smul' := map_smul _ },
    continuous_mapRight A g⟩

variable {L : CStarMinTensor A A →L[ℂ] CStarMinTensor A (CStarMinTensor A A)}
  {φ ψ χ : StrongDual ℂ A}

/-- For a coassociative comultiplication `(id ⊗ φ) Δ ∘ (id ⊗ ψ) Δ = (id ⊗ φ * ψ) Δ`. -/
theorem rightConv_rightConv_of_coassoc
    (hL : ∀ a b, L (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
    (hco : ∀ a, L (Δ a) = mapRight A Δ (Δ a))
    (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) (a : A) :
    rightConv Δ φ (rightConv Δ ψ a) = rightConv Δ (conv Δ φ ψ) a := by
  have hP : IsState (prodState φ ψ).toLinearMap := isState_prodState hφ hψ
  have h1 : ∀ b, (rightSlice (prodState φ ψ)).comp
      (((ContinuousLinearMap.mul ℂ _).flip (tmul (1 : A) (tmul (1 : A) b))).comp
        (mapRightCLM (A := A) (inl A A))) = ψ b • rightSlice φ := fun b =>
    clm_ext fun c d => by
      simp [mapRightCLM, mapRight_tmul, inl_apply, tmul_mul_tmul, rightSlice_tmul hP,
        rightSlice_tmul hφ, prodState_tmul hφ, smul_smul, mul_comm]
  have h2 : (rightSlice (prodState φ ψ)).comp L = (rightConv Δ φ).comp (rightSlice ψ) :=
    clm_ext fun c b => by
      simpa [rightSlice_tmul hψ, hL, rightConv, comulCLM_apply, mapRightCLM] using
        DFunLike.congr_fun (h1 b) (Δ c)
  have h3 : (rightSlice (prodState φ ψ)).comp (mapRightCLM (A := A) Δ) =
      rightSlice (conv Δ φ ψ) :=
    clm_ext fun c b => by
      rw [rightSlice_tmul (isState_conv hφ hψ)]
      simp [mapRightCLM, mapRight_tmul, rightSlice_tmul hP, conv, comulCLM_apply]
  have e2 := DFunLike.congr_fun h2 (Δ a)
  have e3 := DFunLike.congr_fun h3 (Δ a)
  simp only [ContinuousLinearMap.comp_apply, hco, mapRightCLM] at e2 e3
  exact e2.symm.trans e3

/-- Convolution of states along a coassociative comultiplication is associative. -/
theorem conv_assoc_of_coassoc
    (hL : ∀ a b, L (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
    (hco : ∀ a, L (Δ a) = mapRight A Δ (Δ a))
    (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) (hχ : IsState χ.toLinearMap) :
    conv Δ (conv Δ φ ψ) χ = conv Δ φ (conv Δ ψ χ) :=
  ContinuousLinearMap.ext fun a => by
    rw [conv_apply' (isState_conv hφ hψ) hχ, conv_apply' hφ hψ,
      rightConv_rightConv_of_coassoc hL hco hψ hχ, ← conv_apply' hφ (isState_conv hψ hχ)]

/-- If the products `Δ a * θ b` span a dense subspace then so do the products `θ b * Δ a`. -/
theorem dense_span_mul_comul_of_comul_mul (θ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (h : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * θ p.2) :
      Set (CStarMinTensor A A))) :
    Dense (Submodule.span ℂ (Set.range fun p : A × A => θ p.1 * Δ p.2) :
      Set (CStarMinTensor A A)) := by
  intro z
  refine star_star z ▸ map_mem_closure continuous_star (h (star z)) fun x hx => ?_
  refine Submodule.span_induction (p := fun x _ => star x ∈
    Submodule.span ℂ (Set.range fun p : A × A => θ p.1 * Δ p.2)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.subset_span ⟨(star b, star a), by
      simp only [star_mul, StarHomClass.map_star θ, StarHomClass.map_star Δ]⟩
  · simp
  · intro x y _ _ hx hy
    rw [star_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

end StandardForms.CompactQuantumGroup

end
