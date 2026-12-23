/-
The surfaces of discs and of pages are fit for an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugBuilder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomBounds

/-!
# Surfaces of discs in an exchange

Two copies of a manifold exchange the fields near the rays of the handles. The surface of a disc
that is uniform for a scale has room for its barriers. So nothing moves where something is
exchanged, and elsewhere the moving field is never opposite to the aligned field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsUniform.isPlugSurface`: such a surface is
  fit for an exchange.
-/

open scoped ContDiff Manifold Matrix

namespace SeibergWitten.HeegaardPlug.AlignedField.RigidSurface

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
  {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} {s : FineScale w d}
  {e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}

/-- **The uniform surfaces of discs** are fit for an exchange. -/
theorem IsUniform.isPlugSurface (h : R.IsUniform s e) : R.toSolvable.IsPlugSurface s where
  hasRoom := h.hasRoom
  frame_eq _ _ _ _ := rfl
  field_eq t _ hy := h.hasRoom.field_eq hy t
  exists_le_dotProduct := ⟨1, one_pos, fun t y => by
    rw [ExactField.inFrame_eq_self R.toSolvable.frame_first]
    exact le_add_of_nonneg_right
      (dotProduct_exchangeUnit_nonneg (R.isGuided.dotProduct_nonneg t y))⟩

end SeibergWitten.HeegaardPlug.AlignedField.RigidSurface
