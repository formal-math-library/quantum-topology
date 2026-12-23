/-
Destabilisation of a grid diagram at a column with decorations in adjacent rows.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.Diagram
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith

/-!
# Destabilisation

A column whose two decorations lie in adjacent rows can be removed by a destabilisation, unless it
forms a component of the link together with one other column.  In the numbering of grid diagrams
this is Lackenby's generalised destabilisation (Lemma 2.5), which so needs no commutation.

## Main results

* `LowDimensionalTopology.GridMoves.exists_splitRow_of_adjacent`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram Equiv

variable {n : ℕ}

/-- The number of a row after the row `j + 1` is merged into the row `j`. -/
theorem val_predAbove_eq_ite (j : Fin n) (r : Fin (n + 1)) :
    (j.predAbove r : ℕ) = if r.val ≤ j.val then r.val else r.val - 1 := by
  have hc : (j.castSucc : ℕ) = j := rfl
  rcases lt_or_ge j.castSucc r with h | h
  · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.val_pred, if_neg (by rw [Fin.lt_def] at h; omega)]
  · rw [Fin.predAbove_of_le_castSucc _ _ h, if_pos (by rw [Fin.le_def] at h; omega)]
    rfl

/-- A column whose decorations lie in adjacent rows, not one of the two columns of a component, is
the new column of a stabilisation that splits the row merged from the two. -/
theorem exists_splitRow_of_adjacent (G' : Diagram (n + 1)) (p : Fin (n + 1))
    (h : (G'.X p : ℕ) = G'.O p + 1 ∨ (G'.O p : ℕ) = G'.X p + 1)
    (hne : G'.O.symm (G'.X p) ≠ G'.X.symm (G'.O p)) :
    ∃ (G : Diagram n) (j : Fin n),
      ((G'.X p = j.castSucc ∧ G'.O p = j.succ) ∨ (G'.X p = j.succ ∧ G'.O p = j.castSucc)) ∧
      (∀ i, G'.O (p.succAbove i) = splitRow j (G'.X p) (G.O i)) ∧
      ∀ i, G'.X (p.succAbove i) = splitRow j (G'.O p) (G.X i) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, ((G'.X p : ℕ) = j ∧ (G'.O p : ℕ) = j + 1) ∨
      ((G'.X p : ℕ) = j + 1 ∧ (G'.O p : ℕ) = j) := by
    rcases h with h | h
    · exact ⟨⟨G'.O p, by omega⟩, .inr ⟨h, rfl⟩⟩
    · exact ⟨⟨G'.X p, by omega⟩, .inl ⟨rfl, h⟩⟩
  have hO : ∀ i, (G'.O (p.succAbove i) : ℕ) ≠ G'.O p := fun i h =>
    p.succAbove_ne i (G'.O.injective (Fin.ext h))
  have hX : ∀ i, (G'.X (p.succAbove i) : ℕ) ≠ G'.X p := fun i h =>
    p.succAbove_ne i (G'.X.injective (Fin.ext h))
  have hinj : ∀ σ : Perm (Fin (n + 1)), ((σ p : ℕ) = j ∨ (σ p : ℕ) = j + 1) →
      Function.Injective fun i => j.predAbove (σ (p.succAbove i)) := fun σ hσ a b hab => by
    have hne : ∀ i, (σ (p.succAbove i) : ℕ) ≠ σ p := fun i h =>
      p.succAbove_ne i (σ.injective (Fin.ext h))
    have ha := hne a
    have hb := hne b
    have hab' := congrArg Fin.val hab
    simp only [val_predAbove_eq_ite] at hab'
    refine Fin.succAbove_right_injective (p := p) (σ.injective (Fin.ext ?_))
    split_ifs at hab' <;> omega
  refine ⟨⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj G'.O (by omega))),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj G'.X (by omega))), fun i he => ?_⟩,
    j, ?_, fun i => ?_, fun i => ?_⟩
  · have he' := congrArg Fin.val he
    simp only [ofBijective_apply, val_predAbove_eq_ite] at he'
    have h₁ := hO i
    have h₂ := hX i
    have h₃ : (G'.O (p.succAbove i) : ℕ) ≠ G'.X (p.succAbove i) := fun h =>
      G'.O_ne_X _ (Fin.ext h)
    have h₄ : ¬ ((G'.O (p.succAbove i) : ℕ) = G'.X p ∧ (G'.X (p.succAbove i) : ℕ) = G'.O p) :=
      fun ⟨ho, hx⟩ => hne (by rw [← Fin.ext ho, ← Fin.ext hx, symm_apply_apply, symm_apply_apply])
    split_ifs at he' <;> omega
  · rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨Fin.ext (by simp [h₁]), Fin.ext (by simp [h₂])⟩
    · exact .inr ⟨Fin.ext (by simp [h₁]), Fin.ext (by simp [h₂])⟩
  · have h₁ := hO i
    apply Fin.ext
    simp only [ofBijective_apply, splitRow, Fin.ext_iff, Fin.lt_def, val_predAbove_eq_ite,
      apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · have h₁ := hX i
    apply Fin.ext
    simp only [ofBijective_apply, splitRow, Fin.ext_iff, Fin.lt_def, val_predAbove_eq_ite,
      apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

end LowDimensionalTopology.GridMoves
