/-
Gauge transformations between two pairs near an approximate solution over a part.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StartPhases

/-!
# Paths between two pairs near a start

Let two static pairs be near an approximate solution with thin vortices over a part of a
three-manifold, and let a gauge transformation carry one to the other there. Then the gauge
transformation is the exponential of a small function and the fractions of this function carry the
first pair to pairs near the approximate solution.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_isNearbyOver`
-/

open Complex FarTopology.InstantonClosed Filter Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot (SpinorPair)
open scoped ContDiff Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Two pairs near a start** that are gauge equivalent over an open set are joined over smaller
sets by gauge transforms near the start. -/
theorem exists_forall_isNearbyOver
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (K : ℝ) {B O : Set Y} (hB : IsClosed B)
    (hO : IsOpen O) (hBO : B ⊆ O) {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 2 * τ < τ') (hτ1 : τ' ≤ 1 / 4) :
    ∃ ρ₀ : ℝ, ∀ (ρ τ₀ : ℝ) (w v m : Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ]) (V₀ V₁ : Y → SpinorPair)
      (z₀ z₁ : MonopoleFloer.Field Y) (g : Y → ℂ), ρ₀ ≤ ρ →
      IsMovingStart he u (fun _ => w) (fun _ => v) (fun _ => m) K τ₀ ρ χ W (fun _ => A)
        (fun _ => φ) →
      IsNearbyOver he u v m τ ρ A φ O V₀ z₀ → IsNearbyOver he u v m τ ρ A φ O V₁ z₁ →
      (∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1 ∧
        (gaugeField he u g z₀).1 y = z₁.1 y ∧ (gaugeField he u g z₀).2 y = z₁.2 y) →
      ∃ (f : Y → ℝ) (V : ℝ → Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ y, |f y| ≤ ρ ^ (τ' - 1 / 2)) ∧ (∀ y ∈ B, g y = exp (f y * I)) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsNearbyOver he u v m τ' ρ A φ B (V t)
          (gaugeField he u (fun y => exp (t * f y * I)) z₀) := by
  obtain ⟨O', hO'O, hO', hBO', H₁⟩ :=
    exists_phase_of_isMovingStart he u K hB hO hBO hτ (by linarith)
  obtain ⟨C, ρ₁, H₁⟩ := H₁ 2
  obtain ⟨ρ₂, H₂⟩ := exists_isNearbyOver_of_phase hu hu1 hB hO' hBO' C hτ hτ' hτ1
  obtain ⟨ρ₃, H₃⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (by linarith : 0 < τ' - τ)).eventually_ge_atTop C)
  refine ⟨max 1 (max ρ₁ (max ρ₂ ρ₃)),
    fun ρ τ₀ w v m χ k W A φ V₀ V₁ z₀ z₁ g hρ hstart h₀ h₁ hg => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂, hρ₃⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hc : Continuous fun y : Y => ((0 : ℝ), y) := continuous_const.prodMk continuous_id
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ :=
    hstart.contMDiff_spinor.comp (contMDiff_const.prodMk contMDiff_id :
      ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y))
  obtain ⟨b, hb⟩ : ∃ b : Y → ℝ, b = fun y => ‖V₀ y‖ + ‖V₁ y‖ := ⟨_, rfl⟩
  have hV₀ := h₀.contMDiff.continuous
  have hV₁ := h₁.contMDiff.continuous
  have hbc : Continuous b := hb ▸ hV₀.norm.add hV₁.norm
  have hb0 (y : Y) : 0 ≤ b y := by
    rw [hb]
    positivity
  have hb4 : l4Norm e b ≤ 2 * ρ ^ (τ - 1 / 2) := by
    have h6 := windowFour_le_add he (f := fun _ => V₀) (g := fun _ => V₁) (h := fun _ => b)
      (hV₀.comp continuous_snd) (hV₁.comp continuous_snd) (hbc.comp continuous_snd) zero_le_one
        zero_le_one (fun _ y => by rw [one_mul, one_mul, Real.norm_of_nonneg (hb0 y), hb]) 0
    rw [windowFour_const he hbc] at h6
    linarith [(h₀.isSlowlySmall 0).1, (h₁.isSlowlySmall 0).1]
  obtain ⟨f, hf, hfC, hfg⟩ := H₁ hρ₁ hstart (fun y hy => ⟨(hg y hy).1, (hg y hy).2.1,
    hb ▸ norm_frameDeriv_le_of_gaugeField hu1 hO (fun y hy => ⟨h₀.form_eq y hy, h₀.spinor_eq y hy⟩)
      (fun y hy => ⟨h₁.form_eq y hy, h₁.spinor_eq y hy⟩) hg hy⟩) hbc hb0 hb4
  have hexp (y : Y) (hy : y ∈ O') : (gaugeField he u (fun y => exp (f y * I)) z₀).1 y = z₁.1 y ∧
      (gaugeField he u (fun y => exp (f y * I)) z₀).2 y = z₁.2 y := by
    have h6 : (fun y => exp (f y * I)) =ᶠ[𝓝 y] g :=
      eventually_of_mem (hO'.mem_nhds hy) fun p hp => (hfg p hp).symm
    rw [← (hg y (hO'O hy)).2.2.1, ← (hg y (hO'O hy)).2.2.2]
    simp only [gaugeField, h6.self_of_nhds, frameDeriv_eq_of_eventuallyEq h6, and_self]
  obtain ⟨V, hV, hVt⟩ := H₂ hρ₂ (hstart.contMDiff_unit.continuous.comp hc)
    (hstart.dotProduct_unit 0) (hstart.isUniformlyOnto.continuous_plane.comp hc)
      (hstart.isUniformlyOnto.dotProduct_plane_le 0) hφ (h₀.mono hρ1 le_rfl hO'O)
        (h₁.mono hρ1 le_rfl hO'O) hf hfC hexp
  refine ⟨f, V, hf, fun y => (hfC y).trans ?_, fun y hy => hfg y (hBO' hy), hV, hVt⟩
  have h6 := mul_le_mul_of_nonneg_right (H₃ ρ hρ₃) (by positivity : 0 ≤ ρ ^ (τ - 1 / 2))
  rwa [← Real.rpow_add hρ0, sub_add_sub_cancel] at h6

end SeibergWitten.VortexSurface
