/-
Subsequences and small moves of sequences of trajectories that converge to a current.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# Subsequences and small moves

## Main results

* `SeibergWitten.VortexPosition.HasThickLimit.comp_add`: if the zeros of trajectories converge to a
  current, so do those of a subsequence, moved in time by numbers that tend to zero.
-/

open EmbeddedContact Filter Manifold
open SeibergWitten.VortexSurface (IsReebFrame)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ} {r a : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}

/-- **Subsequences and small moves** of converging trajectories converge to the same current. -/
theorem HasThickLimit.comp_add (hα : IsReebFrame o he α v)
    (h : HasThickLimit he u v b α E r a z p m 𝒞) {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) :
    HasThickLimit he u v b α E (r ∘ φ) (fun n => a (φ n) + s n) (z ∘ φ) p m 𝒞 := by
  obtain ⟨c, hc, hB⟩ := h.exists_isBrokenLimit
  refine ⟨h.tendsto_atTop.comp hφ.tendsto_atTop,
    hφ.tendsto_atTop.eventually h.eventually_isThickPath, c ∘ φ, fun n => hc (φ n), ?_⟩
  have h1 := (hB.comp hφ).add hα.isContactForm (fun n => (hc (φ n)).1) (b := fun n _ => s n)
    (s := 0) fun _ => hs
  have h2 : translate (-0 : ℝ) 𝒞 = 𝒞 :=
    (congrArg (Finsupp.mapDomain · 𝒞) (funext fun S => by simp)).trans Finsupp.mapDomain_id
  simp only [Pi.zero_apply, h2] at h1
  exact h1

end SeibergWitten.VortexPosition
