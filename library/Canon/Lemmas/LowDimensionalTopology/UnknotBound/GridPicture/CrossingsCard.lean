/-
The crossings of a pictured grid diagram.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridTilt
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured

/-!
# Every crossing of a grid diagram is seen in its pictures

Where the segment of a column crosses that of a row, a picture has a crossing over the meeting point
of their centres.  So a picture has at least as many crossings as the grid diagram.

## Main results

* `LowDimensionalTopology.GridPicture.IsPicture.mem_crossings`
* `LowDimensionalTopology.GridPicture.IsPictured.card_crossings_le`
-/

open Real Set Grid Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {a b lev : ℤ → ℝ} {D : Diagram.PlaneDiagram 1} {G : Grid.Diagram n}

/-- Segments that cross give a crossing of the picture over their meeting point. -/
theorem IsPicture.mem_crossings (hD : IsPicture n a b lev D) {q p : ℤ} (hx : Crosses a b q p) :
    !₂[a q, b (p + 1)] ∈ D.crossings := by
  obtain ⟨K, c, L, hn, hc', hc, h, -, hL, hp⟩ := hD
  obtain ⟨τ, σ, hτσ⟩ := exists_isCrossingAt h hc hc' hx
  have hω : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hpt : ∀ x, D 0 (x * (π / n)) = !₂[stair a (shift c x), stair b (shift c (x + 1))] := by
    intro x
    rw [hp.1, vertProj_eq_curve hL, curve, mul_div_cancel_right₀ _ hω]
  refine ⟨0, 0, τ * (π / n), σ * (π / n), ?_, ?_, ?_⟩
  · rw [hpt, hτσ.fst_vertical, hτσ.snd_vertical]
  · rw [hpt, hτσ.fst_horizontal, hτσ.snd_horizontal]
  rintro ⟨-, k, hk⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : τ - σ = 2 * (n * k : ℤ) := by
    push_cast
    field_simp at hk
    nlinarith [pi_pos]
  obtain ⟨l₁, r₁⟩ := hτσ.mem_vertical
  obtain ⟨l₂, r₂⟩ := hτσ.mem_horizontal
  have h₁ : ((n * k : ℤ) : ℝ) < (q - p : ℤ) := by push_cast at e ⊢; linarith
  have h₂ : ((q - p - 1 : ℤ) : ℝ) < (n * k : ℤ) := by push_cast at e ⊢; linarith
  have := Int.cast_lt.1 h₁
  have := Int.cast_lt.1 h₂
  omega

/-- **A picture has at least the crossings of its grid diagram.** -/
theorem IsPictured.card_crossings_le (h : IsPictured G D) :
    (GridTilt.crossings G).card ≤ D.crossingNumber := by
  obtain ⟨i, hper, hD⟩ := h
  let point : Fin n × Fin n → EuclideanSpace ℝ (Fin 2) := fun sk =>
    !₂[1 / 2 + (sk.1.val : ℝ), 1 / 2 + ((G.O sk.2).val : ℝ)]
  have hinj : Function.Injective point := fun x y e => by
    have e₀ : point x 0 = point y 0 := by rw [e]
    have e₁ : point x 1 = point y 1 := by rw [e]
    simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj, Nat.cast_inj]
      at e₀ e₁
    exact Prod.ext (Fin.ext e₀) (G.O.injective (Fin.ext e₁))
  rw [← ncard_coe_finset (GridTilt.crossings G), ← ncard_image_of_injective _ hinj]
  refine ncard_le_ncard ?_ (Diagram.PlaneDiagram.finite_crossings D)
  rintro P ⟨⟨s, k⟩, hsk, rfl⟩
  obtain ⟨q, rfl⟩ := exists_zpow_eq hper s
  obtain ⟨p, rfl⟩ := exists_zpow_eq hper k
  simp only [GridTilt.crossings, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    at hsk
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hsk
  have hx : Crosses (gridColumns G i) (gridRows G i) q p := by
    simp only [Crosses, Strictly, gridColumns, gridRows, Grid.Diagram.cornerX,
      Grid.Diagram.cornerY, Grid.Diagram.next_zpow_add_one, Grid.Diagram.X_next,
      add_lt_add_iff_left, Nat.cast_lt, Fin.val_fin_lt]
    simp only [min_lt_iff, lt_max_iff] at h₁ h₂ h₃ h₄
    constructor <;> omega
  convert hD.mem_crossings hx using 3 <;>
    simp [gridColumns, gridRows, Grid.Diagram.cornerX, Grid.Diagram.cornerY,
      Grid.Diagram.next_zpow_add_one, Grid.Diagram.X_next]

end LowDimensionalTopology.GridPicture
