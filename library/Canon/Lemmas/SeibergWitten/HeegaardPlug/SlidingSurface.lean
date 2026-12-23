/-
The surface of the lines of a generator while one of them slides in a neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedHandle
import Canon.Lemmas.SeibergWitten.VortexEnd.EndSection
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface

/-!
# Surfaces of lines that slide

A field of a plug moves one line of a generator in a neck. The lines of the generator at all times
are a surface. We list what is known about this surface if the line moves slowly.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsSliding`: surfaces of lines that slide.
-/

open HeegaardFloer SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ : ℝ}

/-- The surface `R` belongs to the lines of the generator `x` with the lift `x'`, which the maps `Θ`
move from the place `s₁` to the places `c' t`. The fields `Γ s r` belong to the places `s` and the
speeds `r`, and `K₂` is a bound for the inverse of the linearised equation along the surface. -/
structure AlignedField.SolvableSurface.IsSliding (R : N.SolvableSurface he u G₁ G₂ k k 0 δ₁ η₁)
    (Γ : ℝ → ℝ → ExactField o) (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (c' : ℝ → ℝ) (s₁ : ℝ)
    (x : SymmetricProductSpace S g) (x' : Fin g ⊕ Fin g → ℝ) (K₂ : ℝ) : Prop where
  field_eq (t : ℝ) : R.field t = Γ (c' t) (deriv c' t)
  surface_eq : R.surface = {p | p.2 ∈ (fun y => Θ (c' p.1) ((Θ s₁).symm y)) '' N.stillLines x x'}
  exists_isRayChart : ∃ l, 1 / 4 ≤ l ∧ l + 1 / 8 ≤ H.core ∧ ∀ j, IsRayChart (R.still.chart j)
    (N.handle j) H.speed (zeroSign j) μ l (1 / 8)
  nonempty_surface : (R.still.surface R.ends R.surface).Nonempty
  surface_subset : R.still.surface R.ends R.surface ⊆ R.surface
  isRigidSurface : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
    (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test
  isInvertibleWith : R.still.IsInvertibleWith R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
    (fun _ => k) (fun _ => k) R.σ R.weight R.test K₂
  exists_isLabelSection : ∀ q ∈ ({(-1, G₁), (1, G₂)} : Set (ℝ × ExactField o)), ∃ s,
    F.IsLabelSection q.2 (direction he u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ q.1 q.2.field s

end SeibergWitten.HeegaardPlug
