/-
Sequences of trajectories whose zeros converge to a holomorphic current.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickForm
import Canon.Lemmas.SeibergWitten.LargeField.WindingForm
import Canon.Lemmas.SeibergWitten.VortexPosition.Trajectory
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Trajectories near a current

For perturbations `r n` that tend to infinity the zeros of trajectories of bounded mass converge to
holomorphic currents. We consider sequences with only one level.

## Main definition

* `SeibergWitten.VortexPosition.HasThickLimit`: these sequences.
-/

open EmbeddedContact Filter Manifold MonopoleFloer SeibergWitten.LargeField
open SeibergWitten.VortexSurface (leftMul)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The zeros of the trajectories `z n`, moved down by `a n`, converge to the current `𝒞` from the
orbit set `p` to `m`. -/
structure HasThickLimit (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v b : Y → Fin 3 → ℝ)
    (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (E : ℝ) (r a : ℕ → ℝ)
    (z : ℕ → ℝ → MonopoleFloer.Field Y) (p m : Set Y →₀ ℕ) (𝒞 : Set (ℝ × Y) →₀ ℕ) : Prop where
  tendsto_atTop : Tendsto r atTop atTop
  eventually_isThickPath : ∀ᶠ n in atTop, IsThickPath he u v b E (r n) (z n)
  exists_isBrokenLimit : ∃ c : ℕ → (ℂ → ℝ × Y) → ℤ,
    (∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
      ∃ τ, IsWindingForm he u v (z n) τ ∧ IsCountingForm (smallSet he u v (z n)) (c n) τ) ∧
    IsBrokenLimit α (leftMul he v) (fun n => smallSet he u v (z n)) c (k := 1) (fun n _ => a n)
      (fun _ => 𝒞) ![m, p]

end SeibergWitten.VortexPosition
