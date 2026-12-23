/-
A triple time of the projection of an isotopy keeps the number of crossings.
-/
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.LowDimensionalTopology.Moves.EventCount

/-!
# The crossings at a triple time

* `LowDimensionalTopology.Moves.exists_forall_crossingNumber_eq_of_isTripleTime`: the diagrams shortly
  before and shortly after a triple time of the vertical projection have equally many crossings.
-/

open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Moves

/-- **A triple time keeps the crossings.**  Let the vertical projection of a jointly smooth family
of links have a nondegenerate triple point at the time `e`.  Then the diagrams shortly before and
shortly after `e` have equally many crossings. -/
theorem exists_forall_crossingNumber_eq_of_isTripleTime {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j k : Fin n}
    {s₀ t₀ r₀ : ℝ}
    (he : Diagram.IsTripleTime (fun u i t => Diagram.vertProj (F u i t)) e i j k s₀ t₀ r₀) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ D D' : Diagram.PlaneDiagram n, D.IsProjectionOf (F s) → D'.IsProjectionOf (F t) →
        D'.crossingNumber = D.crossingNumber := by
  obtain ⟨i', j', k', s', t', r', he', h₁₂, h₂₃, -⟩ := he.exists_height_lt
  have hev : Diagram.IsEventTimeAt (fun u i t => Diagram.vertProj (F u i t)) e
      (Diagram.vertProj (F e i' s')) := Or.inr (Or.inr ⟨i', j', k', s', t', r', he', rfl⟩)
  obtain ⟨ρ₁, hρ₁, hslide⟩ := he'.exists_slidesTriangle F hF h₁₂ h₂₃
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := Diagram.exists_hybrid_numberedIsotopic F hF hev
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  obtain ⟨χ, hχ⟩ := exists_bump (Diagram.vertProj (F e i' s')) hρ
  obtain ⟨δ₁, hδ₁, hslide⟩ := hslide _ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb _ hρ (min_le_right _ _) χ hχ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hs hse het ht D D' hD hD' => ?_⟩
  have h₁ := min_le_left δ₁ δ₂
  have h₂ := min_le_right δ₁ δ₂
  obtain ⟨G, hG, hGD⟩ := hhyb s t (by linarith) hse het (by linarith)
  obtain ⟨H, hH, hHD', hover⟩ := hGD D D' hD hD'
  obtain ⟨R, a, b, a', b', a'', b'', x, y, z, x', y', z', -, hs', -⟩ :=
    hslide s t (by linarith) hse het (by linarith) G D H hG hD hH hover
  rw [hHD'.planeIsotopic.crossingNumber_eq, hs'.crossingNumber_eq]

end LowDimensionalTopology.Moves
