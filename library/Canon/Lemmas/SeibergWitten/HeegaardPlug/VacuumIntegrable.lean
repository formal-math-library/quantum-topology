/-
The curvature of the vacua of an exact field with mild zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroDilation
import Canon.Lemmas.SeibergWitten.LargeField.VacuumIntegral

/-!
# The curvature of vacua is integrable

Near the zeros of an exact field the curvature of its vacua is large, but if the zeros are mild it
is integrable.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.integrable`: the curvature is integrable.
-/

open Manifold MeasureTheory Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ}

/-- The curvature of the vacua of a field with mild zeros is integrable. -/
theorem ExactField.HasMildZeros.integrable {G : ExactField o} (hG : G.HasMildZeros)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ) :
    Integrable W (frameVolume G.frame) := by
  have hn0 (x : M) : n x ≠ 0 := fun h => by simpa [h] using hn1 x
  borelize M
  obtain ⟨C, k, hk, hC⟩ := hG.exists_volume_le
  obtain ⟨B, hB⟩ := exists_integral_norm_le_of_isVacuumData (W := ℝ) (M := {0})
    (he := fun _ => G.isFrame) (u := fun _ x => G.vector (n x) x) (v := fun _ => G.field)
    (isFrameFamily_const G.isFrame) (G.isSmoothFunctionFamily_direction_vector
      (LargeField.isSmoothFunctionFamily_const hn) fun _ => hn0)
    (fun w x => dotProduct_direction_self G.isFrame _ fun h => hn0 x (by
      rw [← G.coord_vector x (n x), h, map_zero]))
    (LargeField.isSmoothFunctionFamily_const G.contMDiff) (fun _ => G.codifferential_field)
    isCompact_singleton ⟨C, k, hk, fun _ _ => hC⟩
  exact (hB 0 rfl W τ hW).1

end SeibergWitten.HeegaardPlug
