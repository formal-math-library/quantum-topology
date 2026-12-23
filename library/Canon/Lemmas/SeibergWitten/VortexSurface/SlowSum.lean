/-
Sums of small variations of vortices along surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndCorrection
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms

/-!
# Sums of small variations

Variations of vortices along a surface that move them by less than their width, with a small fast
part, can be added. They can also be switched on for large times.

## Main results

* `SeibergWitten.VortexSurface.IsSlowlySmall.add`: sums.
* `SeibergWitten.VortexSurface.IsSlowlySmall.endVariation`: variations at both ends.
-/

open Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
  {V : ℝ → Y → SpinorPair}

theorem continuous_fastVariation (hn : Continuous (direction he u))
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hm : Continuous fun p : ℝ × Y => m p.1 p.2)
    (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2) (hV : Continuous fun p : ℝ × Y => V p.1 p.2) :
    Continuous fun p : ℝ × Y => fastVariation he u v m χ V p.1 p.2 :=
  hV.sub (hχ.smul (continuous_slowPart hv hm (hn.comp continuous_snd) hV))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {v₁ v₂ m₁ m₂ : ℝ → Y → Fin 3 → ℝ}
  {χ₁ χ₂ : ℝ → Y → ℝ} {V₁ V₂ : ℝ → Y → SpinorPair} {τ τ' ρ : ℝ}
  (hn : Continuous (direction he u)) (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
  (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
  (hρ : 0 < ρ) (hτ : 2 ≤ ρ ^ (τ' - τ))

include hn hv hm hχ hρ hτ

/-- Variations that are bounded by two others. -/
private theorem isSlowlySmall_of_norm_le (hv₁ : Continuous fun p : ℝ × Y => v₁ p.1 p.2)
    (hv₂ : Continuous fun p : ℝ × Y => v₂ p.1 p.2) (hm₁ : Continuous fun p : ℝ × Y => m₁ p.1 p.2)
    (hm₂ : Continuous fun p : ℝ × Y => m₂ p.1 p.2) (hχ₁ : Continuous fun p : ℝ × Y => χ₁ p.1 p.2)
    (hχ₂ : Continuous fun p : ℝ × Y => χ₂ p.1 p.2) (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
    (hV₁ : Continuous fun p : ℝ × Y => V₁ p.1 p.2) (hV₂ : Continuous fun p : ℝ × Y => V₂ p.1 p.2)
    (h₁ : IsSlowlySmall he u v₁ m₁ τ ρ χ₁ V₁) (h₂ : IsSlowlySmall he u v₂ m₂ τ ρ χ₂ V₂)
    (h : ∀ t y, ‖V t y‖ ≤ ‖V₁ t y‖ + ‖V₂ t y‖)
    (h' : ∀ t y, ‖fastVariation he u v m χ V t y‖ ≤
      ‖fastVariation he u v₁ m₁ χ₁ V₁ t y‖ + ‖fastVariation he u v₂ m₂ χ₂ V₂ t y‖) :
    IsSlowlySmall he u v m τ' ρ χ V := by
  have key (a : ℝ) {x y z : ℝ} (hx : x ≤ ρ ^ (τ - a)) (hy : y ≤ ρ ^ (τ - a))
      (hz : z ≤ 1 * x + 1 * y) : z ≤ ρ ^ (τ' - a) := by
    have h1 := mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg hρ.le (τ - a))
    rw [← Real.rpow_add hρ, sub_add_sub_cancel] at h1
    linarith
  refine fun s => ⟨key _ (h₁ s).1 (h₂ s).1 (windowFour_le_add he hV₁ hV₂ hV zero_le_one zero_le_one
    (fun t y => by simpa using h t y) s), key _ (h₁ s).2 (h₂ s).2 (windowFour_le_add he
      (continuous_fastVariation hn hv₁ hm₁ hχ₁ hV₁) (continuous_fastVariation hn hv₂ hm₂ hχ₂ hV₂)
      (continuous_fastVariation hn hv hm hχ hV) zero_le_one zero_le_one
      (fun t y => by simpa using h' t y) s)⟩

/-- **Sums of small variations** are small. -/
theorem IsSlowlySmall.add (hV₁ : Continuous fun p : ℝ × Y => V₁ p.1 p.2)
    (hV₂ : Continuous fun p : ℝ × Y => V₂ p.1 p.2) (h₁ : IsSlowlySmall he u v m τ ρ χ V₁)
    (h₂ : IsSlowlySmall he u v m τ ρ χ V₂) :
    IsSlowlySmall he u v m τ' ρ χ fun t y => V₁ t y + V₂ t y := by
  refine isSlowlySmall_of_norm_le hn hv hm hχ hρ hτ hv hv hm hm hχ hχ (hV₁.add hV₂) hV₁ hV₂ h₁ h₂
    (fun t y => norm_add_le _ _) fun t y => ?_
  have h : fastVariation he u v m χ (fun t y => V₁ t y + V₂ t y) t y =
      fastVariation he u v m χ V₁ t y + fastVariation he u v m χ V₂ t y := by
    rw [fastVariation, (isLinearMap_slowPart _ _ _).map_add, smul_add, add_sub_add_comm]
    rfl
  rw [h]
  exact norm_add_le _ _

/-- **Small variations at both ends** are small. -/
theorem IsSlowlySmall.endVariation {S : ℝ} (hS : 0 ≤ S)
    (hV : ∀ s ∈ ({-1, 1} : Set ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (V s))
    (hend : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, S ≤ t → v (s * t) = v (s * S) ∧ m (s * t) = m (s * S) ∧
      χ (s * t) = χ (s * S))
    (h : ∀ s ∈ ({-1, 1} : Set ℝ), IsSlowlySmall he u (fun _ => v (s * S)) (fun _ => m (s * S)) τ ρ
      (fun _ => χ (s * S)) fun _ => V s) :
    IsSlowlySmall he u v m τ' ρ χ (VortexSurface.endVariation S V) := by
  have h1 (s : ℝ) : Continuous fun p : ℝ × Y => (s * S, p.2) := by fun_prop
  have hV' {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) : Continuous fun p : ℝ × Y => V s p.2 :=
    (hV s hs).continuous.comp continuous_snd
  refine isSlowlySmall_of_norm_le (v₁ := fun _ => v (1 * S)) (v₂ := fun _ => v (-1 * S))
    (m₁ := fun _ => m (1 * S)) (m₂ := fun _ => m (-1 * S)) (χ₁ := fun _ => χ (1 * S))
    (χ₂ := fun _ => χ (-1 * S)) (V₁ := fun _ => V 1) (V₂ := fun _ => V (-1)) hn hv hm hχ hρ hτ
    (hv.comp (h1 1)) (hv.comp (h1 (-1))) (hm.comp (h1 1)) (hm.comp (h1 (-1))) (hχ.comp (h1 1))
    (hχ.comp (h1 (-1))) (contMDiff_endVariation hV).continuous (hV' (by simp)) (hV' (by simp))
    (h 1 (by simp)) (h (-1) (by simp)) norm_endVariation_le fun t y => ?_
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ ({-1, 1} : Set ℝ), 0 ≤ s * t := by
    rcases le_total 0 t with h | h
    · exact ⟨1, by simp, by rwa [one_mul]⟩
    · exact ⟨-1, by simp, by linarith⟩
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine le_trans (b := ‖fastVariation he u (fun _ => v (s * S)) (fun _ => m (s * S))
    (fun _ => χ (s * S)) (fun _ => V s) t y‖) ?_ ?_
  · rw [fastVariation, endVariation_eq hs (by linarith), (isLinearMap_slowPart _ _ _).map_smul]
    rcases le_or_gt (s * t) S with h2 | h2
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h2)]
      simp
    · have h3 := hend s hs _ h2.le
      rw [← mul_assoc, hs2, one_mul] at h3
      rw [h3.1, h3.2.1, h3.2.2, smul_comm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · rcases hs with rfl | rfl
    · exact le_add_of_nonneg_left (norm_nonneg _)
    · exact le_add_of_nonneg_right (norm_nonneg _)

end SeibergWitten.VortexSurface
