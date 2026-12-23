/-
The positions of the cells at the last index of the sweep.
-/
import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Positions

/-!
# Positions at the last index

At `t = (D - 1) / D` a cell of content `c` has the residue `c` for `c ≥ 0` and `D + c` below the
diagonal, once `D` exceeds the number of cells; the shifts add up to the sum of the contents and
the number of cells below the diagonal.

## Main results

* `SkeinStructure.PlaneCurve.cellResidue_last`: the residues.
* `SkeinStructure.PlaneCurve.cellShift_last`: the total shift.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {μ : YoungDiagram} {D : ℕ}

/-- The residue of a cell at the last index. -/
theorem cellResidue_last (hD : μ.cells.card ≤ D) {p : ℕ × ℕ} (hp : p ∈ μ.cells) :
    (cellResidue D (D - 1) p : ℤ) = if 0 ≤ content p then content p else D + content p := by
  have hc := abs_lt.1 (abs_content_lt_card hp)
  have h1 : ((D - 1 : ℕ) : ℤ) = D - 1 := by omega
  have key : ∀ v : ℤ, 0 ≤ v → v < D → (D : ℤ) ∣ v + (D - 1 : ℤ) * content p →
      (cellResidue D (D - 1) p : ℤ) = v := fun v h0 hv h => by
    rw [cellResidue_eq (v := v.toNat) (by omega) (by rwa [Int.toNat_of_nonneg h0, h1]),
      Int.toNat_of_nonneg h0]
  split_ifs with h
  · exact key _ h (by omega) ⟨content p, by ring⟩
  · exact key _ (by omega) (by omega) ⟨content p + 1, by ring⟩

/-- The total of the shifts at the last index. -/
theorem cellShift_last (hD : μ.cells.card ≤ D) :
    cellShift μ D (D - 1) =
      μ.contentSum + ((μ.cells.filter fun p => content p < 0).card : ℤ) := by
  rw [cellShift, YoungDiagram.contentSum, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hc := abs_lt.1 (abs_content_lt_card hp)
  have hc' : ((p.2 : ℤ) - p.1) = content p := rfl
  rw [hc']
  have h1 : -(((D - 1 : ℕ) : ℤ) * content p) = content p + -content p * D := by
    rw [Nat.cast_sub (by omega : 1 ≤ D)]
    ring
  rw [h1, Int.add_mul_ediv_right _ _ (by omega : (D : ℤ) ≠ 0)]
  rcases lt_or_ge (content p) 0 with h | h
  · rw [if_pos h, show content p / (D : ℤ) = -1 from
      Int.ediv_eq_neg_one_of_neg_of_le h (by omega)]
    push_cast
    ring
  · rw [if_neg h.not_gt, Int.ediv_eq_zero_of_lt h (by omega)]
    simp

end SkeinStructure.PlaneCurve

end
