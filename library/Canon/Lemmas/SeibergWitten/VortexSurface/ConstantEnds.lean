/-
Paths of functions on a three-manifold that are constant for large times.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Paths with constant ends

On a closed three-manifold all derivatives of a path of functions that is constant for large times
are bounded.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_pathDerivs_le`: these bounds.
-/

open Filter Manifold Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Paths that are constant for large times** have bounded derivatives. -/
theorem exists_norm_pathDerivs_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) {R : ℝ}
    (hR : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, R ≤ t → ∀ y, f (s * t) y = f (s * R) y)
    (l : List (Fin 4)) : ∃ B, ∀ t y, ‖pathDerivs e f l t y‖ ≤ B := by
  obtain ⟨hg, R, hR⟩ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y =>
      pathDerivs e f l p.1 p.2) ∧ ∃ R, ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, R ≤ t →
        pathDerivs e f l (s * t) = pathDerivs e f l (s * R) := by
    induction l with
    | nil => exact ⟨hf, R, fun s hs t ht => funext (hR s hs t ht)⟩
    | cons k l ih =>
      obtain ⟨hg, R, hR⟩ := ih
      refine ⟨contMDiff_pathDeriv he hg (unit k), R + 1, fun s hs t ht => funext fun y => ?_⟩
      have h1 (t : ℝ) (ht : R + 1 ≤ t) : deriv (fun s => pathDerivs e f l s y) (s * t) = 0 := by
        refine (EventuallyEq.deriv_eq (f := fun _ => pathDerivs e f l (s * R) y) ?_).trans
          (deriv_const _ _)
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        have h2 : Tendsto (fun x => s * x) (𝓝 (s * t)) (𝓝 t) :=
          (continuous_const_mul s).tendsto' _ _ (by rw [← mul_assoc, hs2, one_mul])
        filter_upwards [h2.eventually (lt_mem_nhds (by linarith : R < t))] with x hx
        rw [← hR s hs (s * x) hx.le, ← mul_assoc, hs2, one_mul]
      simp only [pathDerivs, pathDeriv, h1 t ht, h1 (R + 1) le_rfl, hR s hs t (by linarith),
        hR s hs (R + 1) (by linarith)]
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-|R|) |R| ×ˢ (univ : Set Y)) hg.continuous.continuousOn
  refine ⟨B, fun t y => ?_⟩
  have hRR : R ∈ Icc (-|R|) |R| := ⟨neg_abs_le R, le_abs_self R⟩
  by_cases h1 : t ∈ Icc (-|R|) |R|
  · exact hB (t, y) ⟨h1, trivial⟩
  obtain ⟨s, hs, h2⟩ : ∃ s ∈ ({-1, 1} : Set ℝ), R ≤ s * t := by
    rw [mem_Icc, ← abs_le, not_le] at h1
    rcases le_total 0 t with h | h
    · exact ⟨1, by simp, by linarith [abs_of_nonneg h, le_abs_self R]⟩
    · exact ⟨-1, by simp, by linarith [abs_of_nonpos h, le_abs_self R]⟩
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 := hR s hs _ h2
  rw [← mul_assoc, hs2, one_mul] at h3
  rw [h3]
  refine hB (s * R, y) ⟨?_, trivial⟩
  rcases hs with rfl | rfl
  · rw [neg_one_mul]
    exact ⟨neg_le_neg hRR.2, by linarith [hRR.1]⟩
  · rwa [one_mul]

end SeibergWitten.VortexSurface
