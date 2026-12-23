/-
A stabilisation as a stabilisation next to the `X` of the split row and a short walk.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder
import Canon.Lemmas.Grid.StabilizationSlide

/-!
# The walk of a new column

The new column of a stabilisation has its two decorations in adjacent rows, so it commutes with
every column that has none in the split row.  It reaches a place next to the column of the `X` of
that row by at most `n` commutations and at most one turn of the columns by one place.  Lackenby's
generalised stabilisation (Lemma 2.5) is so made of a stabilisation and at most `n` exchanges.

## Main results

* `LowDimensionalTopology.GridMoves.commutesWithin_of_isSplitAt`: the straight walk.
* `LowDimensionalTopology.GridMoves.exists_adjacent_split_walk`: every stabilisation from an adjacent one.
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram Equiv

variable {n : ℕ} {G : Diagram n} {j : Fin n} {rO rX : Fin (n + 1)}

/-- The new column moves to the right past `m` columns outside the split row by `m`
commutations. -/
theorem commutesWithin_of_isSplitAt
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) :
    ∀ (m : ℕ) {q q' : Fin (n + 1)} {D D' : Diagram (n + 1)}, G.IsSplitAt j rO rX q D →
      G.IsSplitAt j rO rX q' D' → (q : ℕ) + m = q' →
      (∀ k : Fin n, (q : ℕ) ≤ k → (k : ℕ) < q' → G.O k ≠ j ∧ G.X k ≠ j) →
      CommutesWithin m D D'
  | 0, q, q', D, D', hD, hD', hq, _ => by
    obtain rfl : q = q' := Fin.ext (by omega)
    rw [hD.eq hD']
    exact .refl _ _
  | m + 1, q, q', D, D', hD, hD', hq, hav => by
    have hlt : (q : ℕ) < n := by omega
    obtain ⟨D₁, hD₁⟩ := exists_isSplitAt G j hr (Fin.succ ⟨q, hlt⟩)
    have hk := hav ⟨q, hlt⟩ le_rfl (show (q : ℕ) < q' by omega)
    have hstep := hD.isColumnCommutation hr hD₁ (by rw [Fin.val_succ]) ⟨q, hlt⟩ rfl hk.1 hk.2
    exact .step (Or.inl hstep.1) (commutesWithin_of_isSplitAt hr m hD₁ hD'
      (by rw [Fin.val_succ]; show (q : ℕ) + 1 + m = q'; omega)
      fun k h₁ h₂ => hav k (by rw [Fin.val_succ] at h₁; change (q : ℕ) + 1 ≤ k at h₁; omega) h₂)

/-- The turn of the columns that carries the new column from one end to the other. -/
theorem isSplitAt_finCycle {D D' : Diagram (n + 1)}
    (hD : G.IsSplitAt j rO rX (Fin.last n) D) (hD' : G.IsSplitAt j rO rX 0 D') :
    (D'.O = D.O * finCycle (Fin.last n) ∧ D'.X = D.X * finCycle (Fin.last n)) ∧
      D.O = D'.O * finCycle 1 ∧ D.X = D'.X * finCycle 1 := by
  have hO := eq_finCycle_mul_of_succAbove hD.1 hD.2.2.1 hD'.1 hD'.2.2.1
  have hX := eq_finCycle_mul_of_succAbove hD.2.1 hD.2.2.2 hD'.2.1 hD'.2.2.2
  have h₀ : finCycle (0 : Fin (n + 1)) = 1 := Equiv.ext fun i => by simp
  simp only [h₀, one_mul] at hO hX
  exact ⟨⟨hO.1, hX.1⟩, hO.2, hX.2⟩

/-- **Every stabilisation is one next to the `X` followed by a walk.**  The walk has at most `n`
commutations and at most one turn of the columns by one place. -/
theorem exists_adjacent_split_walk {G' : Diagram (n + 1)} (h : G.IsStabilization G') :
    ∃ (j : Fin n) (rO rX q : Fin (n + 1)) (x : Fin n) (D : Diagram (n + 1)),
      ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
      G.X x = j ∧ (q = x.castSucc ∨ q = x.succ) ∧ G.IsSplitAt j rO rX q D ∧
      (CommutesWithin n D G' ∨
        ∃ (a b : ℕ) (t : Fin (n + 1)) (H H' : Diagram (n + 1)), a + b ≤ n ∧
          (t = 1 ∨ t = Fin.last n) ∧ CommutesWithin a D H ∧
          (H'.O = H.O * finCycle t ∧ H'.X = H.X * finCycle t) ∧ CommutesWithin b H' G') := by
  obtain ⟨j, p, rO, rX, hr, hO, hX, hOp, hXp⟩ := h
  have hG' : G.IsSplitAt j rO rX p G' := ⟨hO, hX, hOp, hXp⟩
  obtain ⟨x, hXc⟩ : ∃ x, G.X x = j := ⟨G.X.symm j, G.X.apply_symm_apply j⟩
  obtain ⟨o, hOc⟩ : ∃ o, G.O o = j := ⟨G.O.symm j, G.O.apply_symm_apply j⟩
  have hox : (o : ℕ) ≠ x := fun h => G.O_ne_X o (by rw [hOc, Fin.ext h, hXc])
  have hav : ∀ k : Fin n, (k : ℕ) ≠ o → (k : ℕ) ≠ x → G.O k ≠ j ∧ G.X k ≠ j := fun k h₁ h₂ =>
    ⟨fun h => h₁ (congrArg Fin.val (G.O.injective (h.trans hOc.symm))),
      fun h => h₂ (congrArg Fin.val (G.X.injective (h.trans hXc.symm)))⟩
  have hx := x.is_lt
  have hp := p.is_lt
  obtain ⟨Db, hDb⟩ := exists_isSplitAt G j hr x.castSucc
  obtain ⟨Da, hDa⟩ := exists_isSplitAt G j hr x.succ
  obtain ⟨Dl, hDl⟩ := exists_isSplitAt G j hr (Fin.last n)
  obtain ⟨Dz, hDz⟩ := exists_isSplitAt G j hr 0
  obtain ⟨hlz, hzl⟩ := isSplitAt_finCycle hDl hDz
  rcases Nat.lt_or_ge (x : ℕ) p with hxp | hpx
  · by_cases hmid : (x : ℕ) < o ∧ (o : ℕ) < p
    · -- the `O` is between: walk to the left end, turn, and come from the right end
      refine ⟨j, rO, rX, _, x, Db, hr, hXc, Or.inl rfl, hDb, Or.inr
        ⟨x, n - p, 1, Dz, Dl, by omega, Or.inl rfl, ?_, hzl, ?_⟩⟩
      · exact (commutesWithin_of_isSplitAt hr x hDz hDb (by simp) fun k _ h₂ =>
          hav k (by simp at h₂; omega) (by simp at h₂; omega)).symm
      · exact (commutesWithin_of_isSplitAt hr (n - p) hG' hDl (by simp; omega) fun k h₁ _ =>
          hav k (by omega) (by omega)).symm
    · refine ⟨j, rO, rX, _, x, Da, hr, hXc, Or.inr rfl, hDa, Or.inl ?_⟩
      exact (commutesWithin_of_isSplitAt hr (p - (x + 1)) hDa hG' (by simp; omega) fun k h₁ h₂ =>
        hav k (by simp at h₁; omega) (by simp at h₁; omega)).mono (by omega)
  · by_cases hmid : (p : ℕ) ≤ o ∧ (o : ℕ) < x
    · -- the `O` is between: walk to the right end, turn, and come from the left end
      refine ⟨j, rO, rX, _, x, Da, hr, hXc, Or.inr rfl, hDa, Or.inr
        ⟨n - (x + 1), p, Fin.last n, Dl, Dz, by omega, Or.inr rfl, ?_, hlz, ?_⟩⟩
      · exact commutesWithin_of_isSplitAt hr (n - (x + 1)) hDa hDl (by simp) fun k h₁ _ =>
          hav k (by simp at h₁; omega) (by simp at h₁; omega)
      · exact commutesWithin_of_isSplitAt hr p hDz hG' (by simp) fun k _ h₂ =>
          hav k (by omega) (by omega)
    · refine ⟨j, rO, rX, _, x, Db, hr, hXc, Or.inl rfl, hDb, Or.inl ?_⟩
      exact ((commutesWithin_of_isSplitAt hr (x - p) hG' hDb (by simp; omega) fun k h₁ h₂ =>
        hav k (by simp at h₂; omega) (by simp at h₂; omega)).symm).mono (by omega)

end LowDimensionalTopology.GridMoves
