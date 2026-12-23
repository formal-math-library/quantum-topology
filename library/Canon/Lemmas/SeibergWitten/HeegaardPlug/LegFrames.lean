/-
The fields at the ends of the resting parts of a turn.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay

/-!
# Ends of the resting parts of a turn

The closed way of one turn about a handle begins at a static field. Its last part is one of the
straight way, which ends at the other static field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.legs_eq`
-/

open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The frames and fields at the ends** of the first part and of the last part of a turn. -/
theorem AlignedField.IsTurnWay.legs_eq {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
    {j : Fin g ⊕ Fin g} {ζ : ℝ} {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K K' : ℝ × ℝ → ExactField o} (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
    (h₀ : G₀.frame = G₁.frame) :
    ((K (0, 0)).frame = G₁.frame ∧ (K (0, 0)).field = G₁.field) ∧
      ((K' (6, 1)).frame = (K (6, 0)).frame ∧ (K' (6, 1)).field = (K (6, 0)).field) ∧
      (K' (7, 1)).frame = G₀.frame ∧ (K' (7, 1)).field = G₀.field := by
  obtain ⟨h1, h2⟩ := h.isCopyWay.finish 0
  have h3 := h.isStraightWay.frame_eq
  exact ⟨h.isCopyWay.start 0, ⟨(h3 _).trans h1.symm, (h.isStraightWay.field_eq 6 le_rfl).trans
    ((h.isCopyWay.finish 1).2.trans h2.symm)⟩, (h3 _).trans h₀.symm, h.isStraightWay.field_finish 1⟩

end SeibergWitten.HeegaardPlug
