/-
Homotopy of framings is an equivalence relation on framings.
-/
import Canon.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.FramingPath

/-!
# Homotopy of framings is an equivalence relation

The relation `Manifold.FramingHomotopic o` holds between framings for `o` only, and on them it
is reflexive, symmetric and transitive.
-/

open scoped Manifold

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {F F₀ F₁ F₂ : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- The first end of a homotopy of framings is a framing. -/
theorem FramingHomotopic.isFraming_left (h : FramingHomotopic o F₀ F₁) : IsFraming o F₀ := by
  obtain ⟨G, -, hG, h0, -⟩ := h
  exact h0 ▸ hG 0

/-- The second end of a homotopy of framings is a framing. -/
theorem FramingHomotopic.isFraming_right (h : FramingHomotopic o F₀ F₁) : IsFraming o F₁ := by
  obtain ⟨G, -, hG, -, h1⟩ := h
  exact h1 ▸ hG 1

/-- A framing is homotopic to itself. -/
theorem FramingHomotopic.refl (h : IsFraming o F) : FramingHomotopic o F F :=
  exists_framingPath_refl h

/-- Homotopy of framings is symmetric. -/
theorem FramingHomotopic.symm (h : FramingHomotopic o F₀ F₁) : FramingHomotopic o F₁ F₀ :=
  exists_framingPath_symm h

/-- Homotopy of framings is transitive. -/
theorem FramingHomotopic.trans (h : FramingHomotopic o F₀ F₁) (h' : FramingHomotopic o F₁ F₂) :
    FramingHomotopic o F₀ F₂ :=
  exists_framingPath_trans h h'

end Manifold
