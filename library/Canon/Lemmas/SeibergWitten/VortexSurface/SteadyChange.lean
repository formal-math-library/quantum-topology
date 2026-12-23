/-
Changes of paths that come to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Changes of paths that come to rest

A path of functions on a three-manifold that comes to rest does so after a change, if near each
point at large times the new path is the old one or constant in time.

## Main result

* `SeibergWitten.VortexSurface.IsSteady.of_eventuallyEq`
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {f g : ℝ → Y → F} {A : ℝ}

/-- **Changes of paths that come to rest** which are constant in time where they matter. -/
theorem IsSteady.of_eventuallyEq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsSteady e f) (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => g p.1 p.2)
    (h : ∀ p : ℝ × Y, A < |p.1| → (∀ᶠ q in 𝓝 p, g q.1 q.2 = f q.1 q.2) ∨
      ∃ s, |s| = A ∧ ∀ᶠ q in 𝓝 p, g q.1 q.2 = g s q.2) : IsSteady e g := by
  have hK (G : ℝ → Y → F)
      (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => G p.1 p.2)
      (l : List (Fin 4)) : ∃ C, ∀ t y, |t| ≤ A → ‖pathDerivs e G l t y‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -A) (b := A)).prod
      (isCompact_univ (X := Y))).exists_bound_of_continuousOn
        (contMDiff_pathDerivs he hG l).continuous.continuousOn
    exact ⟨C, fun t y ht => hC (t, y) ⟨abs_le.1 ht, trivial⟩⟩
  have hs (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (g s) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨⟨hg, fun l => ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hK g hg l
    obtain ⟨C₀, hC₀⟩ := hf.exists_norm_le l
    obtain ⟨C₁, hC₁⟩ := exists_norm_pathDerivs_const_le he (hs A) l
    obtain ⟨C₂, hC₂⟩ := exists_norm_pathDerivs_const_le he (hs (-A)) l
    refine ⟨max (max C C₀) (max C₁ C₂), fun t y => ?_⟩
    rcases le_or_gt |t| A with ht | ht
    · exact (hC t y ht).trans ((le_max_left _ _).trans (le_max_left _ _))
    · obtain h1 | ⟨s, hsA, h1⟩ := h (t, y) ht
      · rw [(pathDerivs_congr h1 l).self_of_nhds]
        exact (hC₀ t y).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [(pathDerivs_congr (g := fun _ => g s) h1 l).self_of_nhds]
        obtain rfl | rfl : s = A ∨ s = -A := by
          rcases abs_cases s with h2 | h2
          · exact .inl (h2.1.symm.trans hsA)
          · exact .inr (by linarith [h2.1])
        · exact (hC₁ t y).trans ((le_max_left _ _).trans (le_max_right _ _))
        · exact (hC₂ t y).trans ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨δ, hδ, h0⟩ := hf.exists_velocity
    refine ⟨δ, hδ, fun l => ?_⟩
    obtain ⟨C, hC⟩ := hK (fun t y => VortexSurface.pathDeriv e g t y (unit 0))
      (contMDiff_pathDeriv he hg (unit 0)) l
    obtain ⟨C₀, hC₀⟩ := h0 l
    refine ⟨max (|C| * Real.exp (δ * A)) |C₀|, fun p _ => ?_⟩
    obtain ⟨t, y⟩ := p
    have hmax : 0 ≤ max (|C| * Real.exp (δ * A)) |C₀| := (abs_nonneg C₀).trans (le_max_right _ _)
    rcases le_or_gt |t| A with ht | ht
    · refine (hC t y ht).trans ((le_abs_self C).trans ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (abs_nonneg C) (Real.one_le_exp (by nlinarith))
    · obtain h1 | ⟨s, -, h1⟩ := h (t, y) ht
      · have h2 := (pathDerivs_congr (e := e) h1 [0]).mono fun q hq => hq
        rw [show pathDerivs e (fun t y => VortexSurface.pathDeriv e g t y (unit 0)) l t y = _ from
          (pathDerivs_congr (e := e) h2 l).self_of_nhds]
        exact (hC₀ (t, y) trivial).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self C₀).trans (le_max_right _ _)) (Real.exp_pos _).le)
      · have h2 := (pathDerivs_congr (e := e) (g := fun _ => g s) h1 [0]).mono fun q hq => hq
        have h3 : pathDerivs e (fun _ => g s) [0] = fun _ _ => 0 := by
          funext t y
          simp [pathDerivs, pathDeriv_unit_zero]
        rw [h3] at h2
        rw [show pathDerivs e (fun t y => VortexSurface.pathDeriv e g t y (unit 0)) l t y = _ from
          (pathDerivs_congr (e := e) (g := fun _ _ => 0) h2 l).self_of_nhds, pathDerivs_zero,
          norm_zero]
        positivity

end SeibergWitten.VortexSurface
