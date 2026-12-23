/-
Curves with another retraction keep their plain walls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlainWalls

/-!
# Plain walls of curves with another retraction

A static curve stays wide if the frames change away from the zeros over the strip. Only its
retraction and the places off the strip change. So it keeps its plain walls.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasPlainWalls.refooted`
-/

open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {e e₁ : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u u₁ : (y : M) → TangentSpace (𝓡 3) y} {X : WideCurve M g}

/-- **Curves with another retraction keep their plain walls** if the places over the strip stay the
same, also in other frames in which the unit field has the same components. -/
theorem AlignedField.HasPlainWalls.refooted (h : N.HasPlainWalls s Z he u X) (hX : X.Z = ∅)
    (hn : ∀ y, direction he₁ u₁ y = direction he u y) {π : ℝ × M → ℂ}
    (hπ : ∀ p i, π p ∈ stripPart Z.r ∅ Z.q' i → π p = X.π p) (Ω : Set (ℝ × M)) (d₁ : ℝ)
    (foot : ℝ × M → ℝ × M) (R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (χ : ℝ → M → ℝ) :
    N.HasPlainWalls s Z he₁ u₁
      { X with Ω := Ω, d := d₁, foot := foot, R := R, π := π, w := χ } where
  lift_smul {t} {y} h0 {i} hp b := by
    rw [hn]
    rw [hX] at hp
    refine h.lift_smul h0 (i := i) ?_ b
    rwa [hX, ← hπ _ _ hp]
  wall_eq := h.wall_eq

end SeibergWitten.HeegaardPlug
