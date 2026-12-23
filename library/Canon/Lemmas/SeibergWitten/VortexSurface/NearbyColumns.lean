/-
Columns of the linearised Seiberg-Witten equations at exact solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.PathColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.TransferredColumns

/-!
# Columns at exact solutions

Near an approximate solution of the Seiberg-Witten equations for a moving perturbation there is an
exact one. If the formal adjoint of the linearised equations is bounded below together with some
columns at the approximate solution, then it is so at the exact one, with other columns.

## Main result

* `SeibergWitten.VortexSurface.exists_hasColumns`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Small

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ}
  {V : ℝ → Y → SpinorPair}

/-- Parts of small variations are small. -/
theorem IsSlowlySmall.smul (h : IsSlowlySmall he u v m τ ρ χ V) (hn : Continuous (direction he u))
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hm : Continuous fun p : ℝ × Y => m p.1 p.2)
    (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2) (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
    {s : ℝ} (hs : |s| ≤ 1) : IsSlowlySmall he u v m τ ρ χ fun t y => s • V t y := by
  have h1 {f : ℝ → Y → SpinorPair} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (t : ℝ) :
      windowFour e (fun t y => s • f t y) t ≤ windowFour e f t := by
    have h2 := windowFour_le_add he (h := fun t y => s • f t y) hf hf (hf.const_smul s) zero_le_one
      le_rfl (fun t y => by
        rw [one_mul, zero_mul, add_zero, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hs) t
    simpa using h2
  have h2 : fastVariation he u v m χ (fun t y => s • V t y) =
      fun t y => s • fastVariation he u v m χ V t y := by
    funext t y
    rw [fastVariation, (isLinearMap_slowPart _ _ _).map_smul, smul_comm, ← smul_sub]
    rfl
  exact fun t => ⟨(h1 hV t).trans (h t).1, h2 ▸ (h1 (continuous_fastVariation hn hv hm hχ hV)
    t).trans (h t).2⟩

end Small

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Columns at exact solutions.** -/
theorem exists_hasColumns : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ {ρ K τ' : ℝ} {v m w : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {k n : ℕ}
      {W : Fin k → ℝ → Y → SpinorPair} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
      {z : ℝ → MonopoleFloer.Field Y}, ρ₀ ≤ ρ → τ' ≤ τ →
      IsMovingStart he u w v m K τ' ρ χ W A φ → IsNearbyLine he u v m τ ρ χ w A φ V z →
      HasColumns he u n A φ → HasColumns he u n (fun t y => imQ ((z t).1 y)) fun t => (z t).2 := by
  obtain ⟨N, hN, H⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  refine ⟨N, hN, fun τ hτ hNτ => ?_⟩
  obtain ⟨ρ₀, H⟩ := H τ hτ hNτ
  refine ⟨max 1 ρ₀, fun {ρ K τ' v m w χ k n W A φ V z} hρ hτ' h hz h₀ => ?_⟩
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨θ, g, hg, hθ, hθA, hzg⟩ := hz.exists_gauge
  obtain ⟨B, hB⟩ := hz.exists_norm_pathDerivs_le []
  borelize Y
  let D : SliceDatum :=
    { Slice := Y
      frame := e
      isLocalFrameOn := he
      field := u
      contMDiff_field := hu
      field_ne_zero := hu0
      perturbation := 0
      isTame := isTame_zero_of_frame hu hu0 }
  refine HasColumns.temporal (A := fun t y => A t y - 2 * star (V t y).fst)
    (φ := fun t y => φ t y + (V t y).snd) hu hu0 hg ?_ hθ hθA hzg
  refine SliceDatum.hasColumns_of_segment (D := D) h.contMDiff_form h.contMDiff_spinor hz.contMDiff
    hB (K := ρ ^ (N * τ) * (1 + ρ ^ (-1 / 4 : ℝ))) (fun s hs U hU => ?_) h₀
  have hVs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => s • V p.1 p.2 := (contDiff_const_smul s).contMDiff.comp hz.contMDiff
  refine (H ρ v m χ A φ (fun t y => s • V t y) hρ h.contMDiff_unit h.dotProduct_unit
    h.contMDiff_form h.contMDiff_spinor hVs (fun l => ?_) (h.isUniformlyOnto.mono hτ' hρ1)
      (hz.isSlowlySmall.smul hn.continuous h.contMDiff_unit.continuous
        h.isUniformlyOnto.continuous_plane h.isUniformlyOnto.continuous_cutoff
          hz.contMDiff.continuous (abs_le.2 ⟨by linarith [hs.1], hs.2⟩))).pathMean_le hu0
            h.dotProduct_unit (one_pos.trans_le hρ1) hU
  obtain ⟨B₁, hB₁⟩ := exists_norm_pathDerivs_le he h.contMDiff_form
    (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.1 y) l
  obtain ⟨B₂, hB₂⟩ := exists_norm_pathDerivs_le he h.contMDiff_spinor
    (fun s hs t ht y => congrFun (h.eq_end s hs t ht).2.2.2.2.2 y) l
  obtain ⟨B₃, hB₃⟩ := hz.exists_norm_pathDerivs_le l
  refine ⟨max B₁ (max B₂ B₃), fun t y => ⟨(hB₁ t y).trans (le_max_left _ _),
    (hB₂ t y).trans (le_max_of_le_right (le_max_left _ _)), le_max_of_le_right
      (le_max_of_le_right ((?_ : _ ≤ _).trans (hB₃ t y)))⟩⟩
  have h1 := pathDerivs_clm he (s • ContinuousLinearMap.id ℝ SpinorPair) hz.contMDiff l
  refine (congrArg norm (congrFun₂ h1 t y)).trans_le ?_
  exact (norm_smul s _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
    (abs_le.2 ⟨by linarith [hs.1], hs.2⟩))

end SeibergWitten.VortexSurface
