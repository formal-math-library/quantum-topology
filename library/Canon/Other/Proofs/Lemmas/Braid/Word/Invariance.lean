import Canon.Other.Proofs.Lemmas.Braid.Burau.Minor
import Canon.Other.Proofs.Lemmas.Braid.Burau.Moves
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Braid.PairWinding

/-!
# Quantities of braid words that depend on the braid alone

The passage of colours through a word is an action of the braid group, so it and the coloured
Burau matrix depend on the braid alone. So does a sum over the crossings of the sign times a
symmetric function of the labels of the two strands that meet: it is the sum over pairs of
positions of their signed half turns times the function.

## Main results

* `Canon.BraidWord.burauMatrix_eq_of_ofWord_eq`
* `Canon.BraidWord.crossingLabelSum_eq_of_ofWord_eq`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

section Colours

variable {G : Type*} [Group G]

/-- The passage of colours through one crossing, invertible. -/
def letterEquiv (l : Fin (n - 1) × Bool) : Equiv.Perm (Fin n → G) where
  toFun := letterColour l
  invFun := letterColour (l.1, !l.2)
  left_inv := letterColour_cancel l.1 l.2
  right_inv x := by simpa using letterColour_cancel l.1 (!l.2) x

/-- The passage of colours as an action of the braid group. -/
def colourAction : BraidGroup n →* Equiv.Perm (Fin n → G) :=
  lift (fun i => (letterEquiv (i, true))⁻¹)
    (fun i j h => by
      rw [← mul_inv_rev, ← mul_inv_rev]
      refine congrArg _ (Equiv.ext fun x => ?_)
      simpa [letterEquiv, colourThrough] using colourThrough_comm h x)
    (fun i j h => by
      rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev]
      refine congrArg _ (Equiv.ext fun x => ?_)
      simpa [letterEquiv, colourThrough] using colourThrough_braid h x)

/-- The passage through a word is the action of its braid. -/
theorem colourThrough_eq_colourAction : ∀ (w : BraidWord n) (x : Fin n → G),
    colourThrough w x = (colourAction (ofWord w))⁻¹ x
  | [], x => by simp [colourThrough]
  | (i, b) :: w, x => by
    have h : (colourAction (cond b (σ i) (σ i)⁻¹))⁻¹ x = letterColour (i, b) x := by
      cases b
      · rw [cond_false, map_inv, inv_inv, colourAction, lift_σ]
        rfl
      · rw [cond_true, colourAction, lift_σ, inv_inv]
        rfl
    rw [ofWord_cons, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, h, colourThrough,
      colourThrough_eq_colourAction w]

/-- Words of one braid pass colours alike. -/
theorem colourThrough_eq_of_ofWord_eq {w w' : BraidWord n} (h : ofWord w = ofWord w')
    (x : Fin n → G) : colourThrough w x = colourThrough w' x := by
  rw [colourThrough_eq_colourAction, colourThrough_eq_colourAction, h]

end Colours

/-- Words of one braid have one coloured Burau matrix. -/
theorem burauMatrix_eq_of_ofWord_eq {R : Type*} [CommRing R] {w w' : BraidWord n}
    (h : ofWord w = ofWord w') (T : Fin n → Rˣ) : burauMatrix w T = burauMatrix w' T :=
  burauMatrix_congr T fun x => colourThrough_eq_of_ofWord_eq h x

/-- The parity of the length is that of the exponent sum. -/
theorem neg_one_pow_length {R : Type*} [Ring R] : ∀ w : BraidWord n,
    (-1 : R) ^ w.length = ((((-1 : ℤˣ) ^ (exponentSum (ofWord w)).toAdd : ℤˣ) : ℤ) : R)
  | [] => by simp
  | (i, b) :: w => by
    rw [List.length_cons, pow_succ', neg_one_pow_length w, ofWord_cons, map_mul, toAdd_mul,
      zpow_add]
    cases b <;> simp

variable {κ M : Type*} [AddCommGroup M]

/-- The sum over the crossings of the sign times `G` of the labels of the two strands that meet,
labels on top, the left one first. -/
def crossingLabelSum (G : κ → κ → M) : BraidWord n → (Fin n → κ) → M
  | [], _ => 0
  | l :: w, v => (if l.2 then (1 : ℤ) else -1) • G (v (left l.1)) (v (right l.1)) +
      crossingLabelSum G w (labelBelow l v)

/-- The sum over the crossings, counted. -/
theorem crossingLabelSum_eq_sum (G : κ → κ → M) : ∀ (w : BraidWord n) (v : Fin n → κ),
    crossingLabelSum G w v = ∑ c : Fin w.length, (if (w.get c).2 then (1 : ℤ) else -1) •
      G (v (topOf w c (left (w.get c).1))) (v (topOf w c (right (w.get c).1)))
  | [], v => by simp [crossingLabelSum]
  | l :: w, v => by
    have htop : ∀ (c : ℕ) (p : Fin n),
        topOf (l :: w) (c + 1) p = Equiv.swap (left l.1) (right l.1) (topOf w c p) := fun c p => by
      obtain ⟨i, b⟩ := l
      cases b <;> simp [topOf, Equiv.Perm.inv_def]
    rw [crossingLabelSum, crossingLabelSum_eq_sum G w]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) _).symm
    refine congrArg₂ (· + ·) (by obtain ⟨i, b⟩ := l; cases b <;> simp [topOf])
        (Finset.sum_congr rfl fun c _ => ?_)
    simp [labelBelow, htop]

/-- The signed number of half turns of a pair of positions in a braid read from the top. -/
def pairSign (β : BraidGroup n) (a b : Fin n) : ℤ := -(pairTurn β⁻¹ (a, b, 0)).2.2

/-- A symmetric sum over the crossings is a sum over pairs of positions. -/
theorem two_nsmul_crossingLabelSum {G : κ → κ → M} (hG : ∀ x y, G x y = G y x) :
    ∀ (w : BraidWord n) (v : Fin n → κ),
      2 • crossingLabelSum G w v = ∑ a, ∑ b, pairSign (ofWord w) a b • G (v a) (v b)
  | [], v => by simp [crossingLabelSum, pairSign]
  | (i, b) :: w, v => by
    set ε : ℤ := if b then 1 else -1 with hε
    have hstep : ∀ p q : Fin n, pairSign (ofWord ((i, b) :: w)) p q = ε * halfTurn i p q +
        pairSign (ofWord w) (Equiv.swap (left i) (right i) p)
            (Equiv.swap (left i) (right i) q) := by
      intro p q
      have e : pairTurn (cond b (σ i) (σ i)⁻¹)⁻¹ (p, q, 0) =
          (Equiv.swap (left i) (right i) p, Equiv.swap (left i) (right i) q,
            -(ε * halfTurn i p q)) := by
        cases b <;> simp [pairTurnAut, hε, Equiv.Perm.inv_def]
      rw [pairSign, pairSign, ofWord_cons, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, e,
        pairTurn_apply]
      ring
    have hsum : ∑ p, ∑ q, halfTurn i p q • G (v p) (v q) =
        G (v (left i)) (v (right i)) + G (v (right i)) (v (left i)) := by
      have hne := left_ne_right i
      have e : ∀ p q, halfTurn i p q • G (v p) (v q) =
          (if p = left i then if q = right i then G (v p) (v q) else 0 else 0) +
            if p = right i then if q = left i then G (v p) (v q) else 0 else 0 := fun p q => by
        unfold halfTurn
        split_ifs <;> simp_all
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_const_zero]
    simp only [hstep, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hsum]
    rw [crossingLabelSum, nsmul_add, two_nsmul_crossingLabelSum hG w]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [hG (v (right i)), ← two_nsmul, smul_comm]
    · rw [← Equiv.sum_comp (Equiv.swap (left i) (right i))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp (Equiv.swap (left i) (right i))]
      exact Finset.sum_congr rfl fun q _ => by simp [labelBelow]

/-- Words of one braid have the same symmetric sums over crossings. -/
theorem crossingLabelSum_eq_of_ofWord_eq [IsAddTorsionFree M] {G : κ → κ → M}
    (hG : ∀ x y, G x y = G y x) {w w' : BraidWord n} (h : ofWord w = ofWord w')
    (v : Fin n → κ) : crossingLabelSum G w v = crossingLabelSum G w' v :=
  nsmul_right_injective two_ne_zero (by
    show 2 • _ = 2 • _
    rw [two_nsmul_crossingLabelSum hG, two_nsmul_crossingLabelSum hG, h])

end Canon.BraidWord
