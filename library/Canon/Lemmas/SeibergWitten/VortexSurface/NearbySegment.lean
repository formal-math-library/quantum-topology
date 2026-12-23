/-
The linearised Seiberg-Witten equations between approximate solutions and nearby solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingSolution

/-!
# From approximate solutions to solutions

An approximate solution of the Seiberg-Witten equations on the product of the line with a
three-manifold and a solution near it are the ends of a segment of connections and spinors. On this
segment the linearised equations are onto. If the products with some fields control their kernel at
the approximate solution, then they do so on the whole segment.

## Main results

* `SeibergWitten.VortexSurface.exists_isUniformlyOnto_segment`: the equations are onto.
* `SeibergWitten.VortexSurface.exists_pathMean_le_segment`: **their kernel**.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y]

/-- Multiples of small variations are small. -/
private theorem IsSlowlySmall.smul {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair} (h : IsSlowlySmall he u v m τ ρ χ V)
    (hn : Continuous (direction he u)) (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSlowlySmall he u v m τ ρ χ fun t y => s • V t y := by
  have h1 {f : ℝ → Y → SpinorPair} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (t : ℝ) :
      windowFour e (fun t y => s • f t y) t ≤ windowFour e f t := by
    have h2 := windowFour_le_add he hf hf (h := fun t y => s • f t y) (hf.const_smul s) zero_le_one
      le_rfl (fun t y => by
        rw [norm_smul, Real.norm_of_nonneg hs.1, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) t
    linarith
  refine fun t => ⟨(h1 hV t).trans (h t).1, ?_⟩
  have h2 : fastVariation he u v m χ (fun t y => s • V t y) =
      fun t y => s • fastVariation he u v m χ V t y := by
    funext t y
    rw [fastVariation, fastVariation, (isLinearMap_slowPart _ _ _).map_smul, smul_sub, smul_comm]
  rw [h2]
  exact (h1 (continuous_fastVariation hn hv hm hχ hV) t).trans (h t).2

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **The linearised equations are onto** between an approximate solution and a solution near it. -/
theorem exists_isUniformlyOnto_segment : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ : ℝ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ K τ₀ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
      (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ → τ₀ ≤ τ →
      IsMovingStart he u w v m K τ₀ ρ χ W A φ → IsNearbyLine he u v m τ ρ χ w A φ V z →
      ∀ s ∈ Icc (0 : ℝ) 1, IsUniformlyOnto he u v m (N * τ) ρ χ
        (fun t y => A t y - 2 * star (s • V t y).fst) fun t y => φ t y + (s • V t y).snd := by
  obtain ⟨N, hN, H⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  refine ⟨N, hN, fun τ hτ hNτ => ?_⟩
  obtain ⟨ρ₀, H⟩ := H τ hτ hNτ
  refine ⟨max 1 ρ₀, fun ρ K τ₀ v m w χ k W A φ V z hρ hτ₀ h hz s hs => ?_⟩
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  have hV := hz.contMDiff
  refine H ρ v m χ A φ (fun t y => s • V t y) hρ h.contMDiff_unit h.dotProduct_unit
    h.contMDiff_form h.contMDiff_spinor ((contDiff_const_smul s).contMDiff.comp hV) (fun l => ?_)
    (h.isUniformlyOnto.mono hτ₀ hρ1) (hz.isSlowlySmall.smul
      (contMDiff_direction he u hu hu0).continuous h.contMDiff_unit.continuous
      h.isUniformlyOnto.continuous_plane h.isUniformlyOnto.continuous_cutoff hV.continuous hs)
  obtain ⟨B₁, hB₁⟩ := exists_norm_pathDerivs_le he h.contMDiff_form
    (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.1 y) l
  obtain ⟨B₂, hB₂⟩ := exists_norm_pathDerivs_le he h.contMDiff_spinor
    (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.2 y) l
  obtain ⟨B₃, hB₃⟩ := hz.exists_norm_pathDerivs_le l
  refine ⟨max B₁ (max B₂ B₃), fun t y => ⟨(hB₁ t y).trans (le_max_left _ _),
    (hB₂ t y).trans (le_max_of_le_right (le_max_left _ _)), ?_⟩⟩
  have h1 := congrFun₂ (pathDerivs_clm he (s • ContinuousLinearMap.id ℝ SpinorPair) hV l) t y
  refine (congrArg norm h1).trans_le ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
    ((hB₃ t y).trans (le_max_of_le_right (le_max_right _ _)))

/-- **The kernel of the linearised equations** between an approximate solution and a solution near
it is controlled by the products with the fields `W i`. -/
theorem exists_pathMean_le_segment (K : ℝ) {τ : ℝ} (hτ : 0 < τ) (hτ' : 128 * τ ≤ 1) : ∃ ρ₀ : ℝ,
    ∀ (ρ τ₀ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
      (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ → τ₀ ≤ τ →
      IsMovingStart he u w v m K τ₀ ρ χ W A φ → IsNearbyLine he u v m τ ρ χ w A φ V z →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ F : ℝ → Y → SpinorPair, IsTestField univ F →
        pathMean e F ≤ C * (pathMean e (pathHessian he u 1
          (fun t y => A t y - 2 * star (s • V t y).fst) (fun t y => φ t y + (s • V t y).snd) F) +
            ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖) := by
  obtain ⟨ρ₀, H⟩ := exists_pathMean_le_add (he := he) hu hu0 K hτ hτ'
  refine ⟨ρ₀, fun ρ τ₀ v m w χ k W A φ V z hρ hτ₀ h hz s hs => ?_⟩
  have hV := hz.contMDiff
  have hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => s • V p.1 p.2 :=
    (contDiff_const_smul s).contMDiff.comp hV
  refine H ρ τ₀ v m w χ W A φ _ hρ hτ₀ h hV' (fun t => ?_)
    (hz.isSlowlySmall.smul (contMDiff_direction he u hu hu0).continuous h.contMDiff_unit.continuous
      h.isUniformlyOnto.continuous_plane h.isUniformlyOnto.continuous_cutoff hV.continuous hs)
  have h1 := windowMean_le_add he hV.continuous hV.continuous (h := fun t y => s • V t y)
    hV'.continuous zero_le_one le_rfl (fun t y => by
      rw [norm_smul, Real.norm_of_nonneg hs.1, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) t
  linarith [hz.windowMean_le t]

end SeibergWitten.VortexSurface
