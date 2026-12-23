/-
The perturbations of the solutions near surfaces at early and at late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines

/-!
# The ends of the perturbations

The perturbation along a surface moves for a bounded time only. Before and after that it is a
multiple of the exact field of an end.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.perturbation_eq_smul_field`
-/

open Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **The ends of the perturbation**: before and after the time in which it moves it is the `r`-fold
of an exact field. -/
theorem AlignedField.SolvableSurface.perturbation_eq_smul_field
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) {r t : ℝ} (ht : Real.log r ^ 2 + 1 ≤ t) :
    R.perturbation r (-t) = r • G₁.field ∧ R.perturbation r t = r • G₂.field :=
  (stoppedField_of_le (F := R.field) (G := G₁) (G' := G₂) (sq_nonneg (Real.log r)) ht).imp
    (congrArg (r • ·)) (congrArg (r • ·))

end SeibergWitten.HeegaardPlug
