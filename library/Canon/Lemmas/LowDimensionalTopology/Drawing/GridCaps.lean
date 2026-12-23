/-
The cap rows of a grid diagram in the order of a walk.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.Passage
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridTilt
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured

/-!
# Caps of a grid in the order of a walk

If every corner in a row of the walk has a lower corner in its column, both decorations of the row
are the upper ones of their columns.

## Main results

* `LowDimensionalTopology.card_le_card_caps`
-/

open Grid Grid.RoundStair

namespace LowDimensionalTopology

variable {N n : ℕ} {G : Grid.Diagram n} {i : Fin n} {Z : ℤ → ℝ × ℝ} {C : ℤ → Prop} {j : ℤ → ℤ}

/-- **The caps of the grid.** -/
theorem card_le_card_caps (hper : Function.minimalPeriod G.next i = n)
    (hT : IsTurns N n Z C j) (hO : InOrder Z j (gridColumns G i) (gridRows G i))
    (hinj : ∀ q q', turnX Z j q = turnX Z j q' → (n : ℤ) ∣ q - q') {pts : Multiset (ℝ × ℝ)}
    (hmem : ∀ l, Z (j l) ∈ pts) (hall : ∀ P ∈ pts, ∃ l, P = Z (j l)) {F : Finset ℝ}
    (hF : ∀ y ∈ F, (∃ P ∈ pts, P.2 = y) ∧
      ∀ P ∈ pts, P.2 = y → ∃ Q ∈ pts, Q.1 = P.1 ∧ Q.2 < y) :
    F.card ≤ (GridTilt.caps G).card := by
  classical
  have hrowper : ∀ r l : ℤ, turnY Z j (r + n * l) = turnY Z j r := fun r l =>
    add_mul_eq (fun q => (hT.turn_periodic q).2) r l
  -- the corners over the column of a corner
  have hlow : ∀ q Q, Q ∈ pts → Q.1 = turnX Z j q →
      Q.2 = turnY Z j q ∨ Q.2 = turnY Z j (q + 1) := by
    intro q Q hQ e
    obtain ⟨l, rfl⟩ := hall Q hQ
    obtain ⟨q', rfl | rfl⟩ := Int.even_or_odd' l
    · obtain ⟨l, hl⟩ := hinj _ _ e
      left
      show turnY Z j q' = _
      rw [show q' = q + n * l by omega, hrowper]
    · obtain ⟨l, hl⟩ := hinj _ _ ((hT.turn_odd q').1.symm.trans e)
      right
      rw [(hT.turn_odd q').2, show q' + 1 = q + 1 + n * l by omega, hrowper]
  have key : ∀ y ∈ F, ∃ r, turnY Z j r = y ∧ turnY Z j (r - 1) < y ∧ turnY Z j (r + 1) < y := by
    intro y hy
    obtain ⟨⟨P, hP, rfl⟩, hcap⟩ := hF y hy
    obtain ⟨r, hr⟩ : ∃ r, turnY Z j r = P.2 := by
      obtain ⟨l, rfl⟩ := hall P hP
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' l
      · exact ⟨q, rfl⟩
      · exact ⟨q + 1, (hT.turn_odd q).2.symm⟩
    obtain ⟨e1, e2⟩ := hT.turn_odd (r - 1)
    rw [sub_add_cancel] at e2
    obtain ⟨Q, hQ, f1, f2⟩ := hcap _ (hmem (2 * (r - 1) + 1)) (e2.trans hr)
    obtain ⟨Q', hQ', g1, g2⟩ := hcap _ (hmem (2 * r)) hr
    refine ⟨r, hr, ?_, ?_⟩
    · rcases hlow (r - 1) Q hQ (f1.trans e1) with g | g
      · exact g ▸ f2
      · rw [sub_add_cancel] at g
        exact absurd (g.trans hr) f2.ne
    · rcases hlow r Q' hQ' g1 with g | g
      · exact absurd (g.trans hr) g2.ne
      · exact g ▸ g2
  choose r hr hr' hr'' using key
  refine Finset.card_le_card_of_injOn
    (fun y => if h : y ∈ F then (G.next ^ (r y h - 1)) i else i) (fun y hy => ?_)
    fun y hy y' hy' e => ?_
  · simp only [dif_pos (Finset.mem_coe.1 hy), GridTilt.caps, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    set q := r y hy - 1 with hq
    have h1 : gridRows G i q < gridRows G i (q + 1) := by
      rw [hO.snd, hq, sub_add_cancel, hr]
      exact hr' y hy
    have h2 : gridRows G i (q + 1 + 1) < gridRows G i (q + 1) := by
      rw [hO.snd, hq, sub_add_cancel, hr]
      exact hr'' y hy
    simp only [gridRows, Grid.Diagram.cornerY, Grid.Diagram.next_zpow_add_one,
      Grid.Diagram.X_next, add_lt_add_iff_left, Nat.cast_lt, Fin.val_fin_lt] at h1 h2
    rw [Grid.Diagram.X_next]
    exact ⟨h1, h2⟩
  · simp only [dif_pos (Finset.mem_coe.1 hy), dif_pos (Finset.mem_coe.1 hy')] at e
    have h := (Grid.Diagram.zpow_apply_eq_iff G.next i _ _).1 e
    rw [hper] at h
    obtain ⟨l, hl⟩ := h
    rw [← hr y hy, ← hr y' hy', show r y hy = r y' hy' + n * l by omega, hrowper]

end LowDimensionalTopology
