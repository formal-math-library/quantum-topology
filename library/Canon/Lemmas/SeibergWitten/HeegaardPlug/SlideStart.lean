/-
Isotopies that lead a still field to the beginning of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide

/-!
# The beginning of a slide

A still field has a line in the neck of a handle. It is carried to the field with which a slide
begins, so that this line becomes the first line of the slide.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.LeadsToSlide`: the isotopy.
-/

open HeegaardFloer Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The isotopy `Ψ` carries the field `G` to the field `K`. In the neck of the handle `j` it leads
the line of the point `x` to the first line of the slide `E`, and near the plane it multiplies the
heights by a function. At its end it rests off the neck, and in the middle of the plane. -/
structure AlignedField.LeadsToSlide (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (E : Slide) (x : ℝ) (G K : ExactField o) (Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  isIsotopy : IsCompactlySupportedIsotopy (𝓡 3) Ψ
  extDeriv_pullback : extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) (Ψ 1) K.form) = extDeriv (𝓡 3) G.form
  exists_isCompact : ∃ C ⊆ ball 0 B, IsCompact C ∧ (∀ p ∈ C,
    √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (d - 1) ∧ (p 2 = 0 → H.radius 1 ≤ ‖p‖)) ∧
      ∀ y ∉ N.handle j '' C, Ψ 1 y = y
  exists_neck_eq : ∃ κ > 0, ∃ m > 0, ∃ l : ℝ × ℝ → ℝ, (∀ p, l p ∈ Icc m m⁻¹) ∧
    ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ → Ψ 1 (N.neck j (z, t)) =
      N.neck j (⟨z.re + E.curve (0, t) - neckCurve d x t, l (z.re, t) * z.im⟩, t)

end SeibergWitten.HeegaardPlug
