/-
The choices made at the start of a crushing step.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.OuterCells
import Canon.Lemmas.Topology.TetrahedralGluing.Iso

/-!
# The choices of a step

The types of the squares of coordinates are a choice of squares for the coordinates with links,
small margins exist, and the crushed gluing is the gluing on the survivors, renumbered.

## Main results

* `NormalSurfaces.isSquareChoice_squareTypes`.
* `NormalSurfaces.exists_isMargin`.
* `NormalSurfaces.nonempty_homeomorph_crush_crushed`.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The types of the squares are a choice for the coordinates with links. -/
theorem isSquareChoice_squareTypes {n : ℕ} (x : Fin n × Fin 10 → ℕ) :
    IsSquareChoice (withLinks x) (squareTypes x) := by
  intro t
  have hsq : ∀ k : Fin 3, squares (withLinks x) t k = x (t, ⟨k.val + 4, by omega⟩) := fun k =>
    withLinks_of_four_le (by simp) t
  rcases hq : squareTypes x t with _ | k
  · exact fun k => (hsq k).trans (squareTypes_eq_none_iff.1 hq k)
  · show squares (withLinks x) t k ≠ 0
    rw [hsq]
    simpa using List.find?_some hq

/-- Margins exist at every height below one half. -/
theorem exists_isMargin {τ : Type} [Finite τ] (x : τ × Fin 10 → ℕ) {η : ℝ} (hη : 0 < η)
    (hη' : η < 1 / 2) : ∃ ε : ℝ, 0 < ε ∧ IsMargin x η (2 * ε) := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : τ × Fin 4 × Fin 4 => edgeGaps x p.1 p.2.1 p.2.2
  have hB0 : (0 : ℝ) < 16 * ((B : ℝ) + 1) := by positivity
  refine ⟨η / (16 * ((B : ℝ) + 1)), div_pos hη hB0, hη, hη',
    mul_pos two_pos (div_pos hη hB0), fun t a b => ?_⟩
  calc 4 * (2 * (η / (16 * ((B : ℝ) + 1)))) * ((edgeGaps x t a b : ℝ) + 1)
      ≤ 4 * (2 * (η / (16 * ((B : ℝ) + 1)))) * ((B : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ (hB (t, a, b)))
          (by positivity)
    _ = η / 2 := by field_simp; ring
    _ < η := by linarith

/-- **The crushed gluing has the space of the gluing on the survivors.** -/
theorem nonempty_homeomorph_crush_crushed {n : ℕ} (g : TetrahedralGluing (Fin n))
    (x : Fin n × Fin 10 → ℕ) :
    Nonempty ((crush g (squareTypes x)).space ≃ₜ (crushed g x).space) :=
  (((crush g (squareTypes x)).isIso_reindex (survivorEquiv x)).exists_homeomorph).nonempty.map id

end NormalSurfaces
