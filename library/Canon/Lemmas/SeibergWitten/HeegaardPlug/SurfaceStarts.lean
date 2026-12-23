/-
Normal sections of solvable surfaces, and approximate solutions along them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart

/-!
# Approximate solutions along solvable surfaces

The solutions of the Seiberg-Witten equations along a solvable surface are found near explicit
approximate solutions. These depend on a normal section of the surface. We say what is asked of such
a section and of the approximate solutions.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsSection`: the normal sections.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreStarts`: the approximate solutions.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **A normal section of the surface `R`** with the sizes `l`, `ε'`, `S` and `r`, and a retraction
to its zeros. -/
structure AlignedField.SolvableSurface.IsSection (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (l ε' S r : ℝ) (σ P B : ℝ → M → ℍ[ℝ]) (d : ℝ) (foot : ℝ × M → ℝ × M)
    (R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  isCurveSetting : IsCurveSetting he u R.unit (simpleRegion (fun _ : Unit => R.tube) (fun _ => k)
    (fun _ => k) (fun _ => m) (S + l) r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier})
      σ P B d foot R'
  isTransverseSection : IsTransverseSection he u R.unit σ
  isSteady (j : Fin 3) : IsSteady e (![σ, P, B] j)
  isPositiveMultiple : IsPositiveMultiple (simpleRegion (fun _ : Unit => R.tube) (fun _ => k)
    (fun _ => k) (fun _ => m) (S + l) r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) ε' R.σ σ
  isJoined : R.still.IsJoined (interior R.still.carrier) R.unit R.length σ P B

/-- **The pairs `(A ρ, φ ρ)` are approximate solutions along the surface `R`** for large `ρ`, with
vortices along the zeros of the section `σ`. Nothing moves after the time `ρ ^ τ`. The errors are at
most `C`, and at most `C / ρ` in the mean. -/
def AlignedField.SolvableSurface.AreStarts (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (f : ℂ → ℝ) (ε l ε' S r K τ C : ℝ) (σ P B : ℝ → M → ℍ[ℝ]) (A φ : ℝ → ℝ → M → ℍ[ℝ]) : Prop :=
  ∀ᶠ ρ in atTop,
    (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → A ρ (s * t) = A ρ (s * ρ ^ τ) ∧
      φ ρ (s * t) = φ ρ (s * ρ ^ τ)) ∧
    IsSurfaceStart R.still R.unit R.length (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) (1 / 2) ρ S l r (C / ρ) ε ε' K f σ P B
      (fun _ _ _ => 0) (fun _ => R.sheet) (A ρ) (φ ρ) ∧
    (∀ t y, ‖A ρ t y‖ ≤ C * ρ ∧ ‖φ ρ t y‖ ≤ C * ρ ∧
      ‖pathError he u (R.perturbation (ρ ^ 2)) (A ρ) (φ ρ) t y‖ ≤ C) ∧
    ∀ s, windowMean e (pathError he u (R.perturbation (ρ ^ 2)) (A ρ) (φ ρ)) s ≤ C / ρ

end SeibergWitten.HeegaardPlug
