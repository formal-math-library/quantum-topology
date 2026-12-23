import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalModel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRows

/-!
# The places of a row of petals as offsets

A row of petals is as long as the offset behind its last petal, and the bundles of a petal start
at its offset and at its offset grown by its colour.

## Main results

* `Canon.StrandShift.petalSize_eq_rowOffset`, `Canon.StrandShift.val_petalPlace_eq`
-/

noncomputable section

namespace Canon.StrandShift

open PlanarMatching (petalSize petalPlace)

/-- The size of a row of petals is the offset behind its last petal. -/
theorem petalSize_eq_rowOffset : ∀ {g : ℕ} (a : Fin g → ℕ), petalSize a = rowOffset a g
  | 0, a => by simp [petalSize, rowOffset]
  | g + 1, a => by
    rw [petalSize, petalSize_eq_rowOffset]
    simp only [rowOffset, Fin.is_lt, Finset.filter_true, Fin.sum_univ_castSucc]
    omega

/-- The place of a point of a row from the offset of its petal. -/
theorem val_petalPlace_eq : ∀ {g : ℕ} (a : Fin g → ℕ) (j : Fin g) (s : Bool) (i : Fin (a j)),
    (petalPlace a j s i : ℕ) = rowOffset a j + (if s then a j else 0) + i
  | 0, _, j, _, _ => j.elim0
  | g + 1, a, j, s, i => by
    induction j using Fin.lastCases with
    | last =>
      have h : rowOffset a g = petalSize fun j => a j.castSucc := by
        rw [petalSize_eq_rowOffset]
        simp [rowOffset, Finset.sum_filter, Fin.sum_univ_castSucc]
      cases s <;> simp [PlanarMatching.val_petalPlace_last_false,
        PlanarMatching.val_petalPlace_last_true, h, add_assoc]
    | cast j =>
      rw [PlanarMatching.val_petalPlace_castSucc, val_petalPlace_eq (fun j => a j.castSucc) j s i]
      simp [rowOffset, Finset.sum_filter, Fin.sum_univ_castSucc, Nat.not_lt.2 j.isLt.le]

end Canon.StrandShift

end
