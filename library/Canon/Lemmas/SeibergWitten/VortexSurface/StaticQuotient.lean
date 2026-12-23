/-
A static section near a simple zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOffSurface

/-!
# A static section as a complex function

The section of a surface that does not move is a complex function near each of its simple zeros. The
derivative of this function is complex linear and zero along the field.

## Main result

* `SeibergWitten.VortexSurface.IsSectionAt.exists_quotient`
-/

open Complex Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine Set Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {k : ι → ℕ} {Z : Set Y} {s : Y → ℍ[ℝ]} {y : Y}

/-- **A static section as a complex function** near a simple zero. -/
theorem IsSectionAt.exists_quotient
    (h : IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (0, y))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v z ∧ v z ⬝ᵥ v z = 1)
    (hk : ∀ i t, k i ≠ 0 → y ≠ T i (t, 0)) :
    ∃ (τ : Y → ℍ[ℝ]) (f : Y → ℂ), ∀ᶠ z in 𝓝 y, ContinuousAt τ z ∧ ‖τ z‖ = 1 ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f z ∧ s z = spinorSMul (direction he u z) (f z) (τ z) ∧
      (f z = 0 → ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) f z L ∧
        Function.Surjective L ∧ L (∑ k, v z k • e k z) = 0 ∧
          ∀ w, L (leftMul he v z w).2 = I * L w.2) := by
  -- the field near the point is part of a global one
  obtain ⟨g, hg, hgv⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (hv.mono fun z hz => hz.1)
  obtain ⟨v', hv', hv1', hvg⟩ := HeegaardPlug.exists_unit_field_eventuallyEq hg (x := y) (by
    filter_upwards [hgv, hv] with z hz hz'
    rw [hz, hz'.2])
  have hvv : v' =ᶠ[𝓝 y] v := hvg.trans hgv
  have h1 := (h.congr_field (v' := fun _ => v') (C' := univ ×ˢ Z) (by
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y)).eventually hvv] with q hq
      using ⟨hq, .rfl⟩)).eventually_simple hk
  obtain ⟨s₀, hs₀⟩ := exists_unit_spinor (v' y) (direction he u y)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞ fun z => (v' z, direction he u z) :=
    hv'.prodMk_space hn
  let τ (z : Y) : ℍ[ℝ] := s₀ (v' z, direction he u z)
  have hp (z : Y) : ContinuousAt (fun z : Y => ((0 : ℝ), z)) z := by fun_prop
  refine ⟨τ, fun z => spinorQuotient (direction he u z) (τ z) (s z), ?_⟩
  filter_upwards [(hp y).eventually (eventually_eventually_nhds.2 h1),
    hw.continuous.continuousAt.eventually hs₀, hvv] with z h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := h2.self_of_nhds
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s z :=
    h5.comp (f := fun z : Y => ((0 : ℝ), z)) z (contMDiffAt_const.prodMk contMDiffAt_id)
  have hτ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ τ z := h3.1.comp_contMDiffAt
    (f := fun z => (v' z, direction he u z)) (hw z)
  have hτv := h3.2.2 (hv1' z) (hn1 z)
  refine ⟨hτ.continuousAt, h3.2.1, ?_, (spinorSMul_spinorQuotient (hn1 z) hτv h6 h3.2.1).symm,
    fun h8 => ?_⟩
  · simp only [← quotientCLM_apply]
    have h8 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℂ) ∞
        (fun z : Y => quotientCLM (direction he u z) (τ z)) z :=
      contDiff_quotientCLM.contDiffAt.comp_contMDiffAt (f := fun z : Y =>
        (direction he u z, τ z)) (hn.contMDiffAt.prodMk_space hτ)
    exact h8.clm_apply hs
  · have h9 : s z = 0 := by
      rw [← norm_eq_zero, ← norm_spinorQuotient (hn1 z) hτv h6 h3.2.1, norm_eq_zero]
      exact h8
    obtain ⟨L, hL, hJL, hL0⟩ := hasComplexDeriv_spinorQuotient (he := he) (v := fun _ => v') hn hn1
      (hv'.comp contMDiff_snd) (σ := fun _ => s) (p := (0, z)) (h5.mdifferentiableAt (by simp))
      (h2.mono fun q hq => hq.2.1) h9 (h7 h9).1 (h7 h9).2 (s := fun q => τ q.2)
      (ContinuousAt.comp (g := τ) (x := ((0 : ℝ), z)) hτ.continuousAt continuousAt_snd) h3.2.1 hτv
    let f (z : Y) : ℂ := spinorQuotient (direction he u z) (τ z) (s z)
    obtain ⟨L', hL'⟩ : ∃ L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ, L' = L.comp (.inr ℝ ℝ _) :=
      ⟨_, rfl⟩
    have e1 : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z : Y => ((0 : ℝ), z)) z
      (.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id z)
    have e2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) f z L' := hL' ▸ HasMFDerivAt.comp z hL e1
    have e3 : L = L'.comp (.snd ℝ ℝ _) :=
      hasMFDerivAt_unique hL (HasMFDerivAt.comp (g := f) ((0 : ℝ), z) e2 (hasMFDerivAt_snd _))
    have e4 (w : ℝ × EuclideanSpace ℝ (Fin 3)) : L' (leftMul he v z w).2 = I * L' w.2 := by
      rw [show leftMul he v z = leftMul he v' z by simp only [leftMul, h4]]
      have e4 := hJL w
      rw [e3] at e4
      exact e4
    refine ⟨L', e2, fun ζ => ?_, ?_, e4⟩
    · obtain ⟨w, hw⟩ : ∃ w, L' w ≠ 0 := by
        by_contra! h
        exact hL0 (by rw [e3, show L' = 0 from ContinuousLinearMap.ext h,
          ContinuousLinearMap.zero_comp])
      refine ⟨(ζ / L' w).re • w + (ζ / L' w).im • (leftMul he v z (0, w)).2, ?_⟩
      rw [map_add, map_smul, map_smul, e4, real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im,
        div_mul_cancel₀ _ hw]
    · have e5 := congrArg Prod.snd (leftMul_tangentVector (he := he) (p := ((0 : ℝ), z)) (v := v) 1)
      have e6 := e4 (tangentVector e ((0 : ℝ), z) 1)
      rw [e5, mul_one] at e6
      refine .trans (congrArg L' (Fin.sum_univ_three _)) (e6.trans ?_)
      have e7 : (tangentVector e ((0 : ℝ), z) 1).2 = 0 := by simp [tangentVector]; rfl
      rw [e7]
      exact (congrArg (I * ·) (map_zero L')).trans (mul_zero I)

end SeibergWitten.VortexSurface
