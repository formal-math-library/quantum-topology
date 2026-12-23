import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Diagram

/-!
# The mirror images of twist diagrams

The double twist diagram `J(-2, l)` is the mirror image of a code with the crossings and edges of
`J(2, -l)`.

## Main result

* `Canon.TwistKnot.exists_hasTwistCode_neg_two`
-/

noncomputable section

namespace Canon.TwistKnot

open UnorientedVirtualTangleDiagram

/-- A code that differs from another by the slots at the crossings is its mirror image, once the
turns are odd. -/
theorem exists_rotate_mirror (D : UnorientedDiagram) (k : Fin D.numCrossings → Fin 4)
    (hk : ∀ c, k c = 1 ∨ k c = 3) :
    (D.rotate fun c => -k c).mirror.IsIso D := by
  refine ⟨rfl, Equiv.refl _, fun c => decide (k c = 3), fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  have e : ∀ k : Fin 4, k = 1 ∨ k = 3 → (if decide (k = 3) = true then (2 : Fin 4) else 0) =
      1 + -k := by decide
  have e' : ∀ a j : Fin 4, a - -j - 1 + (1 + -j) = a := by decide
  show ((D.edge (x.1, x.2 + 1 + -k x.1)).1, (D.edge (x.1, x.2 + 1 + -k x.1)).2 -
      -k (D.edge (x.1, x.2 + 1 + -k x.1)).1 - 1 +
        if decide (k (D.edge (x.1, x.2 + 1 + -k x.1)).1 = 3) = true then (2 : Fin 4) else 0) =
    D.edge (x.1, x.2 + if decide (k x.1 = 3) = true then (2 : Fin 4) else 0)
  rw [e _ (hk _), e _ (hk x.1), e', add_assoc]

variable {D : UnorientedDiagram} {l : ℤ}

/-- Turning the slots turns a code with the turned edges into one with those of `J(2, l)`. -/
theorem hasTwistCode_rotate (hn : D.numCrossings = l.natAbs + 2) (hl : l ≠ 0) (o : Fin 4)
    (h : ∀ x, turnedPort l.natAbs o 1 ((x.1 : ℕ), x.2) = (((D.edge x).1 : ℕ), (D.edge x).2)) :
    HasTwistCode l (D.rotate fun c =>
      -if (c : ℕ) < l.natAbs then -(bandOffset l - o) else 1) := by
  refine ⟨hn, fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  rw [UnorientedDiagram.rotate_edge]
  simp only
  generalize hy : D.edge (x.1, x.2 + -if (x.1 : ℕ) < l.natAbs then -(bandOffset l - o) else 1) = y
  have h' := h (x.1, x.2 + -if (x.1 : ℕ) < l.natAbs then -(bandOffset l - o) else 1)
  simp only [hy, turnedPort] at h'
  rw [twistPort_turn (N := l.natAbs) (by omega) o (bandOffset l - o), add_sub_cancel] at h'
  rw [show x.2 + -(if (x.1 : ℕ) < l.natAbs then -(bandOffset l - o) else 1) +
      (if (x.1 : ℕ) < l.natAbs then 0 else 1) -
      (if (x.1 : ℕ) < l.natAbs then bandOffset l - o else 0) = x.2 by split_ifs <;> simp] at h'
  generalize twistPort l.natAbs (bandOffset l) ((x.1 : ℕ), x.2) = z at h' ⊢
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  simp only at h1 h2
  refine Prod.ext h1 ?_
  rw [← h2, ← h1]
  split_ifs <;> simp

/-- `J(-2, l)` is the mirror image of a code with the edges of `J(2, -l)`. -/
theorem exists_hasTwistCode_neg_two (hl : l ≠ 0) :
    ∃ D : UnorientedDiagram, HasTwistCode (-l) D ∧ D.mirror.IsIso (doubleTwistDiagram (-2) l) := by
  obtain ⟨hn, he⟩ := doubleTwistDiagram_turnedPort (k := -2) rfl hl
  simp only [show ((-2 : ℤ) < 0) from by norm_num, if_true] at he
  rw [← Int.natAbs_neg l] at hn he
  refine ⟨_, hasTwistCode_rotate hn (neg_ne_zero.2 hl) _ he, exists_rotate_mirror _ _ fun c => ?_⟩
  rcases lt_or_gt_of_ne hl with h | h <;> split_ifs <;>
    simp [bandOffset, h, h.not_gt] <;> first | omega | decide

end Canon.TwistKnot

end
