/-
The zeros and the clocks that belong to a rigid surface.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface

/-!
# The zeros and the clocks of rigid surfaces

We look for solutions of the Seiberg-Witten equations whose zeros are near a rigid surface and the
short orbit. The clocks that fix them are those of a holomorphic disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.zeros`: the zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.HasClocks`: the clocks.
-/

open FloerAnalysis.GenericCurves
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.RigidSurface

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)

/-- The surface, the zeros of the field, and the short orbit if the solutions vanish there at early
times. -/
def zeros : Set (ℝ × M) :=
  N.surfaceWith q R.curve σ₀ ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, F.short (t, 0) = p.2}

/-- The clocks of the surface are the clocks `Q` of the disc, read in the strip of the aligned
field, which is a little narrower. -/
def HasClocks {J : Set S} (Q : Fin n → StripClock q J) : Prop :=
  ∀ i, (R.weight i = fun t => (Q i).im (t / (1 - 2 * ε + 2 * μ))) ∧
    ∃ θ : PageFunction c, R.test i = F.pageField θ ∧
      ∀ p s, θ.1 (p, s) = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) *
        (Q i).re ((2 - s - ε + μ) / (1 - 2 * ε + 2 * μ)) * (Q i).weight p

end SeibergWitten.HeegaardPlug.AlignedField.RigidSurface
