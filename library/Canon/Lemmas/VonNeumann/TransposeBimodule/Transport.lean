import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Antiunitary transport of Connes fusion

Antiunitary maps of the standard space and of the two factors that intertwine the actions of the
middle algebra along one map of it induce an antiunitary map of the fusions.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_antiunitary`: the induced map.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

/-- An antiunitary map reverses inner products. -/
private theorem inner_antiunitary_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : E ≃ₗᵢ⋆[ℂ] F) (x y : E) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hre : ∀ a b : E, (⟪J a, J b⟫_ℂ).re = (⟪a, b⟫_ℂ).re := fun a b => by
    have h₁ : ‖J a + J b‖ ^ 2 = ‖J a‖ ^ 2 + 2 * (⟪J a, J b⟫_ℂ).re + ‖J b‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) _ _
    have h₂ : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) _ _
    rw [← map_add J, J.norm_map, J.norm_map, J.norm_map] at h₁
    linarith
  have h := hre x (Complex.I • y)
  rw [map_smulₛₗ, inner_smul_right, inner_smul_right, Complex.conj_I] at h
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h
  rw [← inner_conj_symm (𝕜 := ℂ) y x]
  exact Complex.ext ((hre x y).trans (Complex.conj_re _).symm)
    (h.trans (Complex.conj_im _).symm)

/-- A Hilbert space has an antiunitary involution. -/
private theorem exists_antiunitary_involution (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : ∃ m : E ≃ₗᵢ⋆[ℂ] E, ∀ x, m (m x) = x := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  refine ⟨(b.repr.trans (starₗᵢ ℂ)).trans b.repr.symm, fun x => ?_⟩
  show b.repr.symm (star (b.repr (b.repr.symm (star (b.repr x))))) = x
  rw [b.repr.apply_symm_apply, star_star, b.repr.symm_apply_apply]

variable {H H' K L L' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {M' : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'}
  {S S' : StandardForm N} {X : Bimodule M N} {X' : Bimodule M' N}
  {Y : Bimodule N P} {Y' : Bimodule N P'}

namespace RelativeTensorProduct

/-- **Antiunitary transport of a fusion.** Antiunitary maps of the standard spaces and of the two
factors over a surjection `θ` of the middle algebra induce one of the fusions. -/
theorem exists_antiunitary (XY : RelativeTensorProduct S X Y)
    (XY' : RelativeTensorProduct S' X' Y') (θ : N.toStarSubalgebra → N.toStarSubalgebra)
    (hθ : Function.Surjective θ) (J₀ : S'.space ≃ₗᵢ⋆[ℂ] S.space)
    (hrep : ∀ y v, J₀ (S'.rep y v) = S.rep (θ y) (J₀ v))
    (hright : ∀ y v, J₀ ((S'.right y).unop v) = (S.right (θ y)).unop (J₀ v))
    (i : X'.space ≃ₗᵢ⋆[ℂ] X.space)
    (hX : ∀ y v, i ((X'.right y).unop v) = (X.right (θ y)).unop (i v))
    (k : Y'.space ≃ₗᵢ⋆[ℂ] Y.space) (hY : ∀ y v, k (Y'.left y v) = Y.left (θ y) (k v)) :
    ∃ e : XY'.toBimodule.space ≃ₗᵢ⋆[ℂ] XY.toBimodule.space,
      ∀ (η : S'.boundedVectors X') (ξ : S.boundedVectors X) (x : Y'.space),
        (∀ v, ξ.1 (J₀ v) = i (η.1 v)) → e (XY'.tmul η x) = XY.tmul ξ (k x) := by
  have hex : ∀ η : S'.boundedVectors X', ∃ ξ : S.boundedVectors X,
      ∀ v, ξ.1 (J₀ v) = i (η.1 v) := fun η => by
    refine ⟨⟨i.toContinuousLinearEquiv.toContinuousLinearMap ∘SL η.1 ∘SL
      J₀.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun w => ?_⟩, fun v => ?_⟩
    · obtain ⟨y, rfl⟩ := hθ y
      obtain ⟨v, rfl⟩ := J₀.surjective w
      show i (η.1 (J₀.symm ((S.right (θ y)).unop (J₀ v)))) =
        (X.right (θ y)).unop (i (η.1 (J₀.symm (J₀ v))))
      rw [← hright, J₀.symm_apply_apply, J₀.symm_apply_apply, ← hX]
      exact congrArg i (DFunLike.congr_fun (mem_boundedVectors.1 η.2 y) v)
    · show i (η.1 (J₀.symm (J₀ v))) = _
      rw [J₀.symm_apply_apply]
  choose c hc using hex
  have huniq : ∀ η ξ, (∀ v, ξ.1 (J₀ v) = i (η.1 v)) → ξ = c η := fun η ξ h =>
    Subtype.ext <| ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := J₀.surjective w
      rw [h, hc]
  have hinner : ∀ η η' : S'.boundedVectors X', θ (innerN η η') = innerN (c η) (c η') := by
    intro η η'
    refine S.rep_injective (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := J₀.surjective w
    refine ext_inner_left ℂ fun u => ?_
    obtain ⟨u, rfl⟩ := J₀.surjective u
    rw [← hrep, rep_innerN, rep_innerN, inner_antiunitary_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hc, hc,
      inner_antiunitary_apply, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨m, hm⟩ := exists_antiunitary_involution XY.toBimodule.space
  have hadd : ∀ a b, c (a + b) = c a + c b := fun a b => (huniq _ _ fun v => by
    show (c a).1 (J₀ v) + (c b).1 (J₀ v) = i (a.1 v + b.1 v)
    rw [hc, hc, map_add]).symm
  have hsmul : ∀ (z : ℂ) a, c (z • a) = conj z • c a := fun z a => (huniq _ _ fun v => by
    show conj z • (c a).1 (J₀ v) = i (z • a.1 v)
    rw [hc, map_smulₛₗ]).symm
  let f : S'.boundedVectors X' →ₗ[ℂ] Y'.space →ₗ[ℂ] XY.toBimodule.space :=
    LinearMap.mk₂ ℂ (fun η x => m (XY.tmul (c η) (k x)))
      (fun a b x => by rw [hadd, XY.add_tmul, map_add])
      (fun z a x => by rw [hsmul, XY.smul_tmul, map_smulₛₗ, Complex.conj_conj])
      (fun a x y => by rw [map_add, XY.tmul_add, map_add])
      (fun z a x => by rw [map_smulₛₗ, XY.tmul_smul, map_smulₛₗ, Complex.conj_conj])
  obtain ⟨Φ, hΦ⟩ := XY'.exists_lift f fun η η' x x' => by
    show ⟪m (XY.tmul (c η) (k x)), m (XY.tmul (c η') (k x'))⟫_ℂ = _
    rw [inner_antiunitary_apply, XY.inner_tmul, ← inner_antiunitary_apply k,
      hY, hinner, ← ContinuousLinearMap.adjoint_inner_left, StandardForm.adjoint_left]
    congr 3
    refine S.rep_injective ?_
    rw [map_star, rep_innerN, rep_innerN, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hsurj : Function.Surjective Φ := Set.range_eq_univ.1 <|
      Φ.isometry.isClosedEmbedding.isClosed_range.closure_eq.symm.trans <| Dense.closure_eq <| by
    refine Dense.mono (s₁ := m '' (Submodule.span ℂ (Set.range fun p : S.boundedVectors X ×
      Y.space => XY.tmul p.1 p.2) : Set XY.toBimodule.space)) ?_
      (m.surjective.denseRange.dense_image m.continuous XY.dense_span)
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨ξ, y⟩, rfl⟩ := hz
      let η : S'.boundedVectors X' := ⟨i.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘SL
        ξ.1 ∘SL J₀.toContinuousLinearEquiv.toContinuousLinearMap,
        mem_boundedVectors.2 fun y' => ContinuousLinearMap.ext fun v => i.injective <| by
          show i (i.symm (ξ.1 (J₀ ((S'.right y').unop v)))) =
            i ((X'.right y').unop (i.symm (ξ.1 (J₀ v))))
          rw [i.apply_symm_apply, hX, i.apply_symm_apply, hright]
          exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 (θ y')) (J₀ v)⟩
      refine ⟨XY'.tmul η (k.symm y), ?_⟩
      rw [hΦ]
      show m (XY.tmul (c η) (k (k.symm y))) = _
      rw [k.apply_symm_apply, ← huniq η ξ fun v => (i.apply_symm_apply _).symm]
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨u, hu⟩, v, hv⟩ := ha, hb
      exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
    | smul z a _ ha =>
      obtain ⟨u, hu⟩ := ha
      exact ⟨conj z • u, by rw [map_smul, hu, map_smulₛₗ]⟩
  refine ⟨(LinearIsometryEquiv.ofSurjective Φ hsurj).trans m, fun η ξ x h => ?_⟩
  show m (Φ (XY'.tmul η x)) = _
  rw [hΦ, huniq η ξ h]
  exact hm _

end RelativeTensorProduct

end VonNeumannAlgebra
