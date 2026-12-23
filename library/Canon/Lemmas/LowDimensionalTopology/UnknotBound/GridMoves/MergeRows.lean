/-
Three adjacent rows merged by two destabilisations.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.ColumnTransfer
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.MovesWithin

/-!
# Three rows merged

Two columns whose decorations lie in three adjacent rows are removed by two destabilisations,
provided that no other column has both decorations there; the three rows become one.

## Main results

* `LowDimensionalTopology.GridMoves.exists_merge_three`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram

variable {n : ℕ}

/-- Merging two rows undoes the splitting of one. -/
theorem predAbove_splitRow {j : Fin n} {a : Fin n.succ} (ha : a = j.castSucc ∨ a = j.succ)
    (r : Fin n) : j.predAbove (splitRow j a r) = r := by
  refine Fin.ext ?_
  rw [val_predAbove_eq_ite]
  unfold splitRow
  rcases ha with rfl | rfl <;> split_ifs <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- **Three adjacent rows are merged by two destabilisations.** The column `i` has its decorations
in the rows `a`, `a + 1`, the column `i.succAbove k` in one of these and in a row `d` next to them,
and no further column has both decorations in the three rows from `low` on. -/
theorem exists_merge_three (G : Diagram (n + 1 + 1)) (i : Fin (n + 1 + 1)) (k : Fin (n + 1))
    {a d low : ℕ} (hd : (d + 1 = a ∧ low = d) ∨ (d = a + 2 ∧ low = a))
    (hi : ((G.O i : ℕ) = a ∧ (G.X i : ℕ) = a + 1) ∨ ((G.O i : ℕ) = a + 1 ∧ (G.X i : ℕ) = a))
    (hk : (((G.O (i.succAbove k) : ℕ) = a ∨ (G.O (i.succAbove k) : ℕ) = a + 1) ∧
        (G.X (i.succAbove k) : ℕ) = d) ∨
      ((G.O (i.succAbove k) : ℕ) = d ∧
        ((G.X (i.succAbove k) : ℕ) = a ∨ (G.X (i.succAbove k) : ℕ) = a + 1)))
    (hno : ∀ b, b ≠ i → b ≠ i.succAbove k → low ≤ G.O b → (G.O b : ℕ) ≤ low + 2 →
      low ≤ G.X b → (G.X b : ℕ) ≤ low + 2 → False) :
    ∃ G' : Diagram n, MovesWithin (n + 1 + 1) 0 0 2 G G' ∧ low < n ∧
      ∀ e, ((G'.O e : ℕ) = if (G.O (i.succAbove (k.succAbove e)) : ℕ) ≤ low then
          (G.O (i.succAbove (k.succAbove e)) : ℕ) else
          if (G.O (i.succAbove (k.succAbove e)) : ℕ) ≤ low + 2 then low else
          (G.O (i.succAbove (k.succAbove e)) : ℕ) - 2) ∧
        ((G'.X e : ℕ) = if (G.X (i.succAbove (k.succAbove e)) : ℕ) ≤ low then
          (G.X (i.succAbove (k.succAbove e)) : ℕ) else
          if (G.X (i.succAbove (k.succAbove e)) : ℕ) ≤ low + 2 then low else
          (G.X (i.succAbove (k.succAbove e)) : ℕ) - 2) := by
  have hne := Fin.succAbove_ne i k
  obtain ⟨G₀, j, hj, hO, hX⟩ := exists_splitRow_of_adjacent G i (by omega) fun g => by
    set b := G.O.symm (G.X i) with hb
    have h₁ : G.O b = G.X i := by rw [hb, Equiv.apply_symm_apply]
    have h₂ : G.X b = G.O i := by rw [g, Equiv.apply_symm_apply]
    have h₃ : b ≠ i := fun e => G.O_ne_X i (by rw [e] at h₁; exact h₁)
    have h₁' := congrArg Fin.val h₁
    have h₂' := congrArg Fin.val h₂
    by_cases h₄ : b = i.succAbove k
    · rw [← h₄] at hk; omega
    · exact hno b h₃ h₄ (by omega) (by omega) (by omega) (by omega)
  have hja : (j : ℕ) = a := by
    rcases hj with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h h' <;> omega
  have h₀ : ∀ b, ((G₀.O b : ℕ) = if (G.O (i.succAbove b) : ℕ) ≤ a then
      (G.O (i.succAbove b) : ℕ) else (G.O (i.succAbove b) : ℕ) - 1) ∧
      ((G₀.X b : ℕ) = if (G.X (i.succAbove b) : ℕ) ≤ a then
      (G.X (i.succAbove b) : ℕ) else (G.X (i.succAbove b) : ℕ) - 1) := fun b => by
    rw [← hja, ← val_predAbove_eq_ite, ← val_predAbove_eq_ite, hO, hX,
      predAbove_splitRow (by rcases hj with ⟨h, -⟩ | ⟨h, -⟩ <;> tauto),
      predAbove_splitRow (by rcases hj with ⟨-, h⟩ | ⟨-, h⟩ <;> tauto)]
    exact ⟨rfl, rfl⟩
  obtain ⟨d₀, hd₀, hk₀⟩ : ∃ d₀, ((d + 1 = a ∧ d₀ = d ∧ low = d) ∨
      (d = a + 2 ∧ d₀ = a + 1 ∧ low = a)) ∧
      (((G₀.O k : ℕ) = a ∧ (G₀.X k : ℕ) = d₀) ∨ ((G₀.O k : ℕ) = d₀ ∧ (G₀.X k : ℕ) = a)) := by
    obtain ⟨hkO, hkX⟩ := h₀ k
    rw [hkO, hkX]
    clear hO hX hno hkO hkX hi hne hj h₀ hja
    rcases hd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine ⟨d, .inl ⟨e₁, rfl, e₂⟩, ?_⟩
      rcases hk with ⟨g | g, g'⟩ | ⟨g, g' | g'⟩ <;> rw [g, g'] <;> split_ifs <;> omega
    · refine ⟨a + 1, .inr ⟨e₁, rfl, e₂⟩, ?_⟩
      rcases hk with ⟨g | g, g'⟩ | ⟨g, g' | g'⟩ <;> rw [g, g'] <;> split_ifs <;> omega
  clear hk hd hi hne
  obtain ⟨G', l, hl, hO', hX'⟩ := exists_splitRow_of_adjacent G₀ k
    (by clear hO hX hno h₀ hj; omega) fun g => by
    set b := G₀.O.symm (G₀.X k) with hb
    have h₁ : G₀.O b = G₀.X k := by rw [hb, Equiv.apply_symm_apply]
    have h₂ : G₀.X b = G₀.O k := by rw [g, Equiv.apply_symm_apply]
    have h₃ : b ≠ k := fun e => G₀.O_ne_X k (by rw [e] at h₁; exact h₁)
    have h₁' := congrArg Fin.val h₁
    have h₂' := congrArg Fin.val h₂
    obtain ⟨hbO, hbX⟩ := h₀ b
    rw [h₁'] at hbO
    rw [h₂'] at hbX
    refine hno _ (Fin.succAbove_ne i b) (fun e => h₃ (Fin.succAbove_right_injective e)) ?_ ?_ ?_ ?_
      <;> clear hno hO hX hj g h₀ h₁ h₂ h₁' h₂' <;> split_ifs at hbO hbX <;> omega
  have hll : (l : ℕ) = low := by
    rcases hl with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h h' <;>
      clear hno hO hX hj h₀ hO' hX' <;> omega
  refine ⟨G', .destabilisation (G := G) ⟨j, i, G.X i, G.O i, hj, hO, hX, rfl, rfl⟩ le_rfl
    (.destabilisation ⟨l, k, G₀.X k, G₀.O k, hl, hO', hX', rfl, rfl⟩ (by omega)
      (.refl 0 0 0 (by omega) _)), hll ▸ l.isLt, fun e => ?_⟩
  obtain ⟨heO, heX⟩ := h₀ (k.succAbove e)
  have e₁ : l.predAbove (G₀.O (k.succAbove e)) = G'.O e := by
    rw [hO', predAbove_splitRow (by rcases hl with ⟨h, -⟩ | ⟨h, -⟩ <;> tauto)]
  have e₂ : l.predAbove (G₀.X (k.succAbove e)) = G'.X e := by
    rw [hX', predAbove_splitRow (by rcases hl with ⟨-, h⟩ | ⟨-, h⟩ <;> tauto)]
  rw [← e₁, ← e₂, val_predAbove_eq_ite, val_predAbove_eq_ite, hll, heO, heX]
  clear hno hO hX hj h₀ hl hO' hX' heO heX e₁ e₂ hk₀
  constructor <;> split_ifs <;> omega

end LowDimensionalTopology.GridMoves
