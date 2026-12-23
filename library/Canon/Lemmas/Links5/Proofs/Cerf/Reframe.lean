/-
Framed cores in other parameters.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.SameCores

/-!
# Framed cores in other parameters

The velocity of the core of a tube and the direction into which the tube pushes it off, read in
another parameter of the circle and in another normal coordinate.

## Main results

* `Links5.Cerf.mfderiv_eq_comp`: the differential in other coordinates.
* `Links5.Cerf.isFramed_comp_iff`: the framed directions in other parameters.
* `Links5.Cerf.IsFramed.symm`: tubes with the same core.
-/

open Set Filter Function HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T P : ℝ × ℂ → M} {s t : ℝ} {v : EuclideanSpace ℝ (Fin 4)}

/-- The differential at its core of a tube read in other coordinates which keep the core. -/
theorem mfderiv_eq_comp (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) {Ψ : ℝ × ℂ → ℝ × ℂ}
    {D : ℝ × ℂ →L[ℝ] ℝ × ℂ} (hΨ : HasFDerivAt Ψ D (t, 0)) (h0 : Ψ (t, 0) = (s, 0))
    (he : P =ᶠ[𝓝 (t, 0)] T ∘ Ψ) :
    ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) P (t, 0)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (s, 0) ∘ D := by
  have h1 := ((contMDiff_prod_iff.1 hT).mdifferentiable (by simp) (Ψ (t, 0))).hasMFDerivAt
  rw [mfderiv_prod_eq, mfderiv_prod_eq, he.mfderiv_eq,
    (HasMFDerivAt.comp (t, 0) h1 hΨ.hasMFDerivAt).mfderiv, h0]
  rfl

/-- The velocity and the framing of a tube in another parameter of the circle and another normal
coordinate. -/
theorem coreVec_frameVec_comp (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) {θ : ℝ → ℝ} {α : ℝ}
    (hθ : HasDerivAt θ α t) {g : ℂ → ℂ} {β : ℝ}
    (hg : HasFDerivAt g (β • ContinuousLinearMap.id ℝ ℂ) 0) (hg0 : g 0 = 0)
    (he : P =ᶠ[𝓝 (t, 0)] fun p => T (θ p.1, g p.2)) :
    coreVec P t = α • coreVec T (θ t) ∧ frameVec P t = β • frameVec T (θ t) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => (θ p.1, g p.2)) ((α • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((β • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, 0) :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := θ) ((t, 0) : ℝ × ℂ) hθ hasFDerivAt_fst).prodMk
      (HasFDerivAt.comp (g := g) ((t, 0) : ℝ × ℂ) hg hasFDerivAt_snd)
  have h2 := mfderiv_eq_comp hT h1 (s := θ t) (by rw [hg0]) he
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (θ t, 0)
  have e1 : ((α • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((β • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (1, 0) =
      α • (1, 0) := by simp
  have e2 : ((α • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((β • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (0, 1) =
      β • (0, 1) := by simp
  exact ⟨(congrFun h2 (1, 0)).trans ((congrArg D e1).trans (map_smul D _ _)),
    (congrFun h2 (0, 1)).trans ((congrArg D e2).trans (map_smul D _ _))⟩

/-- The velocity and the framing of a tube are periodic. -/
theorem coreVec_frameVec_add_int (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hp : ∀ t w, T (t + 2 * π, w) = T (t, w)) (n : ℤ) (t : ℝ) :
    coreVec T (t + n * (2 * π)) = coreVec T t ∧ frameVec T (t + n * (2 * π)) = frameVec T t := by
  have h := coreVec_frameVec_comp (P := T) (t := t + n * (2 * π)) hT
    (θ := fun s => s - n * (2 * π)) (α := 1) ((hasDerivAt_id _).sub_const _) (g := id) (β := 1)
    (by simpa using hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)) rfl (Eventually.of_forall fun p => by
      have h := apply_add_int hp n (p.1 - n * (2 * π)) p.2
      rwa [sub_add_cancel] at h)
  simpa using h

/-- Tubes which agree near a point of the core have the same velocity and framing there. -/
theorem coreVec_frameVec_congr (he : P =ᶠ[𝓝 (t, 0)] T) :
    coreVec P t = coreVec T t ∧ frameVec P t = frameVec T t := by
  rw [coreVec, frameVec, he.mfderiv_eq]
  exact ⟨rfl, rfl⟩

/-- The directions to the side of the framing do not depend on the parameter of the circle and the
normal coordinate. -/
theorem isFramed_comp_iff (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) {θ : ℝ → ℝ} {α : ℝ}
    (hα : α ≠ 0) (hθ : HasDerivAt θ α t) {g : ℂ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hg : HasFDerivAt g (β • ContinuousLinearMap.id ℝ ℂ) 0) (hg0 : g 0 = 0)
    (he : P =ᶠ[𝓝 (t, 0)] fun p => T (θ p.1, g p.2)) : IsFramed P t v ↔ IsFramed T (θ t) v := by
  obtain ⟨h1, h2⟩ := coreVec_frameVec_comp hT hθ hg hg0 he
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨a * β, b * α, mul_pos ha hβ, by rw [h1, h2, smul_smul, smul_smul]⟩
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨a / β, b / α, div_pos ha hβ, by
      rw [h1, h2, smul_smul, smul_smul, div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ hα]⟩

/-- The directions to the side of the framing do not depend on the parameter of the circle. -/
theorem isFramed_retime_iff (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T) {θ : ℝ → ℝ} {α : ℝ}
    (hα : α ≠ 0) (hθ : HasDerivAt θ α t) :
    IsFramed (fun p => T (θ p.1, p.2)) t v ↔ IsFramed T (θ t) v :=
  isFramed_comp_iff hT hα hθ one_pos (g := id) (by simpa using hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)) rfl
    .rfl

/-- A direction of which the framing is a positive multiple is framed. -/
theorem isFramed_of_frameVec_eq {a : ℝ} (ha : 0 < a) (h : frameVec T t = a • v) : IsFramed T t v :=
  ⟨a⁻¹, 0, inv_pos.2 ha, by rw [h, inv_smul_smul₀ ha.ne', zero_smul, add_zero]⟩

/-- Tubes with the same core have the same velocity of the core. -/
theorem coreVec_congr (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ P) (h : ∀ s, P (s, 0) = T (s, 0)) :
    coreVec P t = coreVec T t := by
  simpa using coreVec_param hT hP contDiff_id h t

/-- If one tube pushes the common core of two tubes off to the side of the other, then so does the
other tube. -/
theorem IsFramed.symm (h : IsFramed T t (frameVec P t)) (hc : coreVec P t = coreVec T t) :
    IsFramed P t (frameVec T t) := by
  obtain ⟨a, b, ha, e⟩ := h
  refine ⟨a⁻¹, -(a⁻¹ * b), inv_pos.2 ha, ?_⟩
  rw [e, hc, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne']
  module

end Links5.Cerf
