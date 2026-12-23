/-
Symmetries of the crossing weights and the slide of a cup.
-/
import Canon.Lemmas.SLnSkein.RTensor

/-!
# Symmetries of the crossing weights and the slide of a cup

The weights of the crossings are symmetric under exchanging the two sides and under exchanging
top and bottom with conjugation of the letters, and a crossing of opposite strands is a bent
crossing of parallel strands. From this and the second Reidemeister move a strand slides across a
cup.

## Main results

* `SLnSkein.bend_mixNeg`: bending twice gives back a crossing of parallel strands.
* `SLnSkein.sum_bend_slide`: a strand slides across a cup.
-/

noncomputable section

namespace SLnSkein

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The wall constants of conjugate letters have the same product for all letters. -/
theorem wallConst_mul_rev (v : Rˣ) (i j : Fin n) :
    wallConst v i * wallConst v i.rev = wallConst v j * wallConst v j.rev := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [wallConst, Fin.val_rev, mul_mul_mul_comm (v ^ (n - 1)), ← pow_add]
  congr 2
  omega

/-- A crossing bent by a turn at its lower left and one at its upper right end. -/
def bend (v : Rˣ) (B : Fin n → Fin n → Fin n → Fin n → R) (a b c d : Fin n) : R :=
  ↑(wallConst v c * (wallConst v b)⁻¹) * B d b.rev c.rev a

/-- A positive crossing of opposite strands is a bent one of parallel strands. -/
theorem bend_rPos (v : Rˣ) : bend v (rPos v) = (mixPos v : Fin n → _) := rfl

/-- A negative crossing of opposite strands is a bent one of parallel strands. -/
theorem bend_rNeg (v : Rˣ) : bend v (rNeg v) = (mixNeg v : Fin n → _) := rfl

/-- A bent crossing of opposite strands is one of parallel strands. -/
theorem bend_mixNeg (v : Rˣ) : bend v (mixNeg v) = (rNeg v : Fin n → _) := by
  funext a b c d
  rw [bend, mixNeg, Fin.rev_rev, Fin.rev_rev, ← mul_assoc, ← Units.val_mul, mul_mul_mul_comm,
    ← mul_inv, wallConst_mul_rev v c b, mul_inv_cancel, Units.val_one, one_mul]

/-- Exchanging top and bottom with conjugate letters keeps a positive crossing. -/
theorem rPos_rev (v : Rˣ) (a b c d : Fin n) :
    rPos v b.rev a.rev d.rev c.rev = rPos v a b c d := by
  unfold rPos posSwap posStay
  simp only [Fin.rev_inj, Fin.rev_lt_rev, and_comm, eq_comm (a := b) (b := a)]

/-- Exchanging top and bottom with conjugate letters keeps a negative crossing. -/
theorem rNeg_rev (v : Rˣ) (a b c d : Fin n) :
    rNeg v b.rev a.rev d.rev c.rev = rNeg v a b c d := by
  unfold rNeg negSwap negStay
  simp only [Fin.rev_inj, Fin.rev_lt_rev, and_comm, eq_comm (a := b) (b := a)]

/-- A negative crossing keeps the letters or exchanges them. -/
theorem rNeg_eq_zero (v : Rˣ) {a b c d : Fin n} (h1 : ¬(c = b ∧ d = a)) (h2 : ¬(c = a ∧ d = b)) :
    rNeg v a b c d = 0 := by
  rw [rNeg, if_neg h1, if_neg h2, add_zero]

/-- A positive crossing keeps the letters or exchanges them. -/
theorem rPos_eq_zero (v : Rˣ) {a b c d : Fin n} (h1 : ¬(c = b ∧ d = a)) (h2 : ¬(c = a ∧ d = b)) :
    rPos v a b c d = 0 := by
  rw [rPos, if_neg h1, if_neg h2, add_zero]

section Bend

variable {v : Rˣ} {B : Fin n → Fin n → Fin n → Fin n → R}
  (hc : ∀ a b c d, B a b c d = B c d a b) (hr : ∀ a b c d, B b.rev a.rev d.rev c.rev = B a b c d)
  (hs : ∀ {a b c d}, ¬(c = b ∧ d = a) → ¬(c = a ∧ d = b) → B a b c d = 0)

include hr hs in
/-- A bent crossing is symmetric in the two sides. -/
theorem bend_comm (a b c d : Fin n) : bend v B a b c d = bend v B c d a b := by
  have e : B b d.rev a.rev c = B d b.rev c.rev a := by
    simpa using (hr b d.rev a.rev c).symm
  rw [bend, bend, e]
  by_cases h1 : c.rev = b.rev ∧ a = d
  · obtain ⟨h, rfl⟩ := h1
    rw [Fin.rev_inj.1 h, mul_inv_cancel, mul_inv_cancel]
  by_cases h2 : c.rev = d ∧ a = b.rev
  · obtain ⟨rfl, rfl⟩ := h2
    congr 2
    rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_comm, mul_inv_eq_iff_eq_mul,
      mul_comm (wallConst v b.rev), wallConst_mul_rev v b c]
  rw [hs h1 h2, mul_zero, mul_zero]

include hc hs in
/-- A bent crossing is kept by exchanging top and bottom with conjugate letters. -/
theorem bend_rev (a b c d : Fin n) : bend v B b.rev a.rev d.rev c.rev = bend v B a b c d := by
  rw [bend, bend, Fin.rev_rev, Fin.rev_rev, hc c.rev a d b.rev]
  by_cases h1 : c.rev = b.rev ∧ a = d
  · obtain ⟨h, rfl⟩ := h1
    rw [Fin.rev_inj.1 h, mul_inv_cancel, mul_inv_cancel]
  by_cases h2 : c.rev = d ∧ a = b.rev
  · obtain ⟨rfl, rfl⟩ := h2
    rw [Fin.rev_rev, Fin.rev_rev]
  rw [hs h1 h2, mul_zero, mul_zero]

include hc in
/-- **A strand slides across a cup**: if bending a crossing gives the inverse of another one, the
two carry a cup across the strand. -/
theorem sum_bend_slide {B' : Fin n → Fin n → Fin n → Fin n → R}
    (hinv : ∀ a b e f, ∑ c, ∑ d, bend v B a b c d * B' c d e f =
      if e = a ∧ f = b then 1 else 0)
    (a e f g : Fin n) :
    ∑ c, ∑ d, (wallConst v c : R) * B c.rev a d e * B' c d f g =
      if f = a ∧ e = g.rev then (wallConst v g : R) else 0 := by
  have h : ∀ c d, (wallConst v c : R) * B c.rev a d e * B' c d f g =
      (wallConst v e.rev : R) * (bend v B a e.rev c d * B' c d f g) := by
    intro c d
    rw [bend, Fin.rev_rev, Units.val_mul, hc c.rev a d e]
    linear_combination (-(wallConst v c : R) * B d e c.rev a * B' c d f g) *
      (Units.mul_inv (wallConst v e.rev) : (wallConst v e.rev : R) * _ = 1)
  simp only [h, ← Finset.mul_sum, hinv, mul_ite, mul_one, mul_zero]
  by_cases hg : e = g.rev
  · subst hg; simp
  · rw [if_neg (fun p => hg (by rw [p.2, Fin.rev_rev])), if_neg fun p => hg p.2]

end Bend

/-- A negative crossing of opposite strands is symmetric in the two sides. -/
theorem mixNeg_comm (v : Rˣ) (a b c d : Fin n) : mixNeg v a b c d = mixNeg v c d a b :=
  bend_comm (rNeg_rev v) (rNeg_eq_zero v) a b c d

/-- A positive crossing of opposite strands is symmetric in the two sides. -/
theorem mixPos_comm (v : Rˣ) (a b c d : Fin n) : mixPos v a b c d = mixPos v c d a b :=
  bend_comm (rPos_rev v) (rPos_eq_zero v) a b c d

/-- Exchanging top and bottom with conjugate letters keeps a crossing of opposite strands. -/
theorem mixNeg_rev (v : Rˣ) (a b c d : Fin n) :
    mixNeg v b.rev a.rev d.rev c.rev = mixNeg v a b c d :=
  bend_rev (rNeg_comm v) (rNeg_eq_zero v) a b c d

/-- The second Reidemeister move for opposite strands, in the other order. -/
theorem mixNeg_mul_mixPos (v : Rˣ) (a b e f : Fin n) :
    ∑ c, ∑ d, mixNeg v a b c d * mixPos v c d e f = if e = a ∧ f = b then 1 else 0 := by
  simp only [mixNeg_comm v a b, mixPos_comm v _ _ e f, mul_comm (mixNeg v _ _ a b)]
  rw [mixPos_mul_mixNeg]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

end SLnSkein
