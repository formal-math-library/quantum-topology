import Canon.Other.Proofs.Lemmas.Braid.FarClasp
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.CommutatorLevels

/-!
# Folding is decided on the clasp of the first and the last strand

Every squared generator is a conjugate of the clasp of the first and the last strand. With a
straight strand on either side of a pure braid, the clasp of the outer strands is a loop of that
strand.

## Main results

* `Canon.BraidGroup.isFoldClosed_of_farClasp`: a family of normal subgroups is closed under folding
  when it is so for this clasp.
-/

namespace Canon.BraidGroup

open scoped commutatorElement

variable {N : ∀ m, Subgroup (BraidGroup m)}

/-- Folding needs only the clasp of the first and the last strand, and of the loops of a further
strand only the clasp of the outer strands, with the straight strand on either side. -/
theorem isFoldClosed_of_farClasp (normal : ∀ m, (N m).Normal)
    (h : ∀ (m : ℕ) (z : BraidGroup m), 2 ≤ m → toPerm z = 1 →
      ⁅inclusion m.le_succ z, farClasp (m + 1) m⁆ ∈ N (m + 1) →
      ⁅shift 1 (show 1 + m ≤ m + 1 by omega) z, farClasp (m + 1) m⁆ ∈ N (m + 1) →
      ⁅z, farClasp m (m - 1)⁆ ∈ N m) :
    IsFoldClosed N where
  normal := normal
  fold m i z hz hyp := by
    obtain ⟨u, hu⟩ := exists_conj_eq_farClasp i
    have hm : 2 ≤ m := by have := i.isLt; omega
    suffices key : ⁅u * z * u⁻¹, farClasp m (m - 1)⁆ ∈ N m by
      have e : ⁅z, σ i ^ 2⁆ = u⁻¹ * ⁅u * z * u⁻¹, farClasp m (m - 1)⁆ * (u⁻¹)⁻¹ := by
        rw [← hu]
        simp only [commutatorElement_def]
        group
      rw [e]
      exact (normal m).conj_mem _ key _
    set z' := u * z * u⁻¹ with hz'
    have hloops : ∀ f, ⁅inclusion m.le_succ z', lastLoops m f⁆ ∈ N (m + 1) := fun f => by
      have e : ⁅inclusion m.le_succ z', lastLoops m f⁆ = inclusion m.le_succ u *
          ⁅inclusion m.le_succ z, lastLoops m (loopAction u⁻¹ f)⁆ *
            (inclusion m.le_succ u)⁻¹ := by
        rw [lastLoops_loopAction]
        simp only [hz', commutatorElement_def, map_mul, map_inv]
        group
      rw [e]
      exact (normal (m + 1)).conj_mem _ (hyp _) _
    refine h m z' hm (by simp [hz', hz]) ?_ ?_
    · have e : farClasp (m + 1) m =
          lastLoops m (loopAction (turn m (m - 1)) (FreeGroup.of ⟨m - 1, by omega⟩)) := by
        rw [farClasp_eq_lastLoop (by omega), lastLoops_loopAction]
        simp [lastLoops]
      rw [e]
      exact hloops _
    · have e : ⁅shift 1 (show 1 + m ≤ m + 1 by omega) z', farClasp (m + 1) m⁆ = turn (m + 1) m *
          ⁅inclusion m.le_succ z', lastLoops m (FreeGroup.of ⟨m - 1, by omega⟩)⁆ *
          (turn (m + 1) m)⁻¹ := by
        simp only [shift_one_eq, farClasp, lastLoops, FreeGroup.lift_apply_of, lastLoop,
          show m - 1 + 1 = m by omega, toLast_of_le m le_rfl, one_mul, inv_one, mul_one,
          commutatorElement_def]
        group
      rw [e]
      exact (normal (m + 1)).conj_mem _ (hloops _) _

end Canon.BraidGroup
