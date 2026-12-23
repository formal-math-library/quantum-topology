/-
Sequences of solutions whose curvature follows given functions of the time.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain

/-!
# Sequences that follow functions

The zeros of the solutions for the fields of the plug are compared with curves by the integrals of
the curvature over the pages.

## Main definition

* `SeibergWitten.HeegaardPlug.FollowsMeans F P C s a`: the integrals of the curvature follow the
  function `a` of the time.
-/

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}

/-- The integrals of the curvature of the paths of `P` over the pages, with weights `h` near the
strip, tend to `C h - 4 π a h`, in the mean and uniformly in the time. The times of the path `n` are
moved by `s n`. -/
def FollowsMeans (F : ∀ n, PlugField o ι a b c (thin n) T L) (P : PathSequence o)
    (C : (S × ℝ → ℝ) → ℝ) (s : ℕ → ℝ) (a : (S × ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ h : S × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
    tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2 →
      ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → TendstoUniformly
        (fun n τ => ∫ t, ρ t * (F n).curvature (fun x => (P.field n).vector (P.direction x) x) h
          (P.path n (t + (τ + s n))))
        (fun τ => ∫ t, ρ t * (C h - 4 * π * a h (t + τ))) atTop

end SeibergWitten.HeegaardPlug
