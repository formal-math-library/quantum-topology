import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Unitary transport of Connes fusion

A unitary of the first factors that intertwines the right actions of the middle algebra induces,
together with the unitary between the standard forms, a unitary of the fusions; the algebras
acting from the left need not agree.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_transportFirst`: the induced unitary.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H H' K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L}
  {S S' : StandardForm N} {X : Bimodule M N} {X' : Bimodule M' N} {Y : Bimodule N P}

/-- **Transport along the first factor.** A unitary `V : X' → X` intertwining the right actions
induces a unitary of the fusions with `Y`, `η ⊠ x ↦ ξ ⊠ x` whenever `ξ ∘ J₀ = V ∘ η`, for a
unitary `J₀` between the standard spaces. -/
theorem RelativeTensorProduct.exists_transportFirst (XY : RelativeTensorProduct S X Y)
    (XY' : RelativeTensorProduct S' X' Y) (V : X'.space ≃ₗᵢ[ℂ] X.space)
    (hV : ∀ y v, V ((X'.right y).unop v) = (X.right y).unop (V v)) :
    ∃ (J₀ : S'.space ≃ₗᵢ[ℂ] S.space) (W : XY'.toBimodule.space ≃ₗᵢ[ℂ] XY.toBimodule.space),
      (∀ (η : S'.boundedVectors X') (ξ : S.boundedVectors X) (x : Y.space),
        (∀ v, ξ.1 (J₀ v) = V (η.1 v)) → W (XY'.tmul η x) = XY.tmul ξ x) ∧
      ∀ ξ : S.boundedVectors X, ∃ η : S'.boundedVectors X', ∀ v, ξ.1 (J₀ v) = V (η.1 v) := by
  obtain ⟨J₀, hrep, -, hright, -⟩ := S'.exists_unitary S
  have hex : ∀ η : S'.boundedVectors X', ∃ ξ : S.boundedVectors X,
      ∀ v, ξ.1 (J₀ v) = V (η.1 v) := fun η => by
    refine ⟨⟨(V : X'.space →L[ℂ] X.space) ∘L η.1 ∘L (J₀.symm : S.space →L[ℂ] S'.space),
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun w => ?_⟩, fun v => ?_⟩
    · obtain ⟨v, rfl⟩ := J₀.surjective w
      show V (η.1 (J₀.symm ((S.right y).unop (J₀ v)))) =
        (X.right y).unop (V (η.1 (J₀.symm (J₀ v))))
      rw [← hright, J₀.symm_apply_apply, J₀.symm_apply_apply, ← hV]
      exact congrArg V (DFunLike.congr_fun (mem_boundedVectors.1 η.2 y) v)
    · show V (η.1 (J₀.symm (J₀ v))) = _
      rw [J₀.symm_apply_apply]
  choose c hc using hex
  have huniq : ∀ η ξ, (∀ v, ξ.1 (J₀ v) = V (η.1 v)) → ξ = c η := fun η ξ h =>
    Subtype.ext <| ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := J₀.surjective w
      rw [h, hc]
  have hsurj : ∀ ξ : S.boundedVectors X, ∃ η : S'.boundedVectors X',
      ∀ v, ξ.1 (J₀ v) = V (η.1 v) := fun ξ => by
    refine ⟨⟨(V.symm : X.space →L[ℂ] X'.space) ∘L ξ.1 ∘L (J₀ : S'.space →L[ℂ] S.space),
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => V.injective ?_⟩,
      fun v => (V.apply_symm_apply _).symm⟩
    show V (V.symm (ξ.1 (J₀ ((S'.right y).unop v)))) =
      V ((X'.right y).unop (V.symm (ξ.1 (J₀ v))))
    rw [V.apply_symm_apply, hV, V.apply_symm_apply, hright]
    exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) (J₀ v)
  have hinner : ∀ η η' : S'.boundedVectors X', innerN η η' = innerN (c η) (c η') := fun η η' => by
    refine S.rep_injective (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := J₀.surjective w
    refine ext_inner_left ℂ fun u => ?_
    obtain ⟨u, rfl⟩ := J₀.surjective u
    rw [← hrep, rep_innerN, rep_innerN, J₀.inner_map_map, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hc, hc, V.inner_map_map]
  obtain ⟨W, hW⟩ := exists_unitary_of_inner_eq
    (fun p : S'.boundedVectors X' × Y.space => XY'.tmul p.1 p.2)
    (fun p : S'.boundedVectors X' × Y.space => XY.tmul (c p.1) p.2)
    (fun p q => by rw [XY'.inner_tmul, XY.inner_tmul, hinner]) XY'.dense_span
    (XY.dense_span.mono (Submodule.span_mono (by
      rintro _ ⟨⟨ξ, x⟩, rfl⟩
      obtain ⟨η, hη⟩ := hsurj ξ
      exact ⟨(η, x), by rw [huniq η ξ hη]⟩)))
  exact ⟨J₀, W, fun η ξ x h => (hW (η, x)).trans (by rw [huniq η ξ h]), hsurj⟩

end VonNeumannAlgebra
