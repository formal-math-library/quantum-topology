import Canon.Other.Proofs.KnotPolynomial.ConwayPotential
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BurauConway

/-!
# The numerator of the Alexander–Conway function of a closed braid

When the colours come back, `exp` of the crossing sum is the product over the crossings of the
variable of the strand over, or its inverse. So the numerator depends only on the braid, and for
one colour it is the Conway polynomial.
-/

noncomputable section

open Complex Matrix

namespace Canon.BraidWord

open BraidGroup

variable {n m : ℕ}

/-- The variables `exp (u p)` as units. -/
def expUnits (u : Fin n → ℂ) (p : Fin n) : ℂˣ := Units.mk0 (exp (u p)) (exp_ne_zero _)

/-- The crossing sum differs from the sum over the strands on top by half the change of the sum
weighted by positions. -/
theorem exp_crossingSum_eq : ∀ (w : BraidWord n) (u : Fin n → ℂ),
    exp (crossingSum w u) = ((crossingProduct w (expUnits u) : ℂˣ) : ℂ) *
      exp ((∑ p : Fin n, ((p : ℕ) : ℂ) * labelThrough w u p - ∑ p : Fin n, ((p : ℕ) : ℂ) * u p) / 2)
  | [], u => by simp [crossingSum, crossingProduct, labelThrough]
  | (i, b) :: w, u => by
    have hne := left_ne_right i
    have hstep : ∑ p : Fin n, ((p : ℕ) : ℂ) * labelBelow (i, b) u p =
        ∑ p : Fin n, ((p : ℕ) : ℂ) * u p + (u (left i) - u (right i)) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
        Finset.sum_eq_add (left i) (right i) hne (fun p _ hp => by
          simp [labelBelow, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      have : ((right i : ℕ) : ℂ) = ((left i : ℕ) : ℂ) + 1 := by simp [left, right]
      simp [labelBelow, this]
      ring
    have hexp : expUnits (labelBelow (i, b) u) = labelBelow (i, b) (expUnits u) := rfl
    have hcross : exp ((if b then 1 else -1) * ((u (left i) + u (right i)) / 2)) =
        ((bif b then expUnits u (right i) else (expUnits u (left i))⁻¹ : ℂˣ) : ℂ) *
          exp ((u (left i) - u (right i)) / 2) := by
      cases b <;>
        simp only [cond_true, cond_false, expUnits, Bool.false_eq_true, if_true, if_false,
          Units.val_inv_eq_inv_val, Units.val_mk0, ← exp_neg, ← exp_add] <;>
        congr 1 <;> ring
    rw [crossingSum, crossingProduct, labelThrough, exp_add, exp_crossingSum_eq w, hexp, hstep,
      Units.val_mul, hcross]
    rw [show exp ((∑ p : Fin n, ((p : ℕ) : ℂ) * labelThrough w (labelBelow (i, b) u) p -
        ∑ p : Fin n, ((p : ℕ) : ℂ) * u p) / 2) = exp ((u (left i) - u (right i)) / 2) *
        exp ((∑ p : Fin n, ((p : ℕ) : ℂ) * labelThrough w (labelBelow (i, b) u) p -
          (∑ p : Fin n, ((p : ℕ) : ℂ) * u p + (u (left i) - u (right i)))) / 2) by
      rw [← exp_add]; congr 1; ring]
    ring

/-- When the colours come back, the exponential of the crossing sum is the crossing product. -/
theorem exp_crossingSum {w : BraidWord n} {u : Fin n → ℂ} (h : labelThrough w u = u) :
    exp (crossingSum w u) = ((crossingProduct w (expUnits u) : ℂˣ) : ℂ) := by
  rw [exp_crossingSum_eq, h, sub_self, zero_div, exp_zero, mul_one]

/-- The numerator through the minor of one less the matrix. -/
theorem potentialNumerator_eq (w : BraidWord (m + 1)) {u : Fin (m + 1) → ℂ}
    (h : labelThrough w u = u) :
    potentialNumerator w u = (-1) ^ (m + w.length) * exp (∑ p : Fin m, u p.castSucc) *
      ((crossingProduct w (expUnits u))⁻¹ : ℂˣ) *
        burauMinor w (fun p => Units.mk0 (exp (2 * u p)) (exp_ne_zero _)) := by
  rw [potentialNumerator, sub_eq_add_neg, exp_add, exp_neg, exp_crossingSum h, burauMinor,
    Units.val_inv_eq_inv_val, show ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      A - 1 = -(1 - A) from fun A => (neg_sub 1 A).symm, Matrix.submatrix_neg, Pi.neg_apply,
      Pi.neg_apply, Matrix.det_neg, Fintype.card_fin]
  ring

/-- The weighted crossing count of the numerator is a symmetric sum over crossings. -/
theorem crossingSum_eq_crossingLabelSum : ∀ (w : BraidWord n) (u : Fin n → ℂ),
    crossingSum w u = crossingLabelSum (fun x y => (x + y) / 2) w u
  | [], u => rfl
  | (i, b) :: w, u => by
    rw [crossingSum, crossingLabelSum, crossingSum_eq_crossingLabelSum w]
    cases b <;> simp

/-- Words of one braid have one numerator. -/
theorem potentialNumerator_eq_of_ofWord_eq {w w' : BraidWord (m + 1)}
    (h : ofWord w = ofWord w') (u : Fin (m + 1) → ℂ) :
    potentialNumerator w u = potentialNumerator w' u := by
  rw [potentialNumerator, potentialNumerator, neg_one_pow_length, neg_one_pow_length,
    crossingSum_eq_crossingLabelSum, crossingSum_eq_crossingLabelSum,
    crossingLabelSum_eq_of_ofWord_eq (fun x y => by ring) h, burauMatrix_eq_of_ofWord_eq h, h]

/-- The crossing product of one colour, with its sign. -/
theorem crossingProduct_const {K : Type*} [Field K] (v : Kˣ) : ∀ w : BraidWord n,
    (((-v) ^ (-Multiplicative.toAdd (exponentSum (ofWord w))) : Kˣ) : K) =
      (-1) ^ w.length * (((crossingProduct w fun _ => v)⁻¹ : Kˣ) : K)
  | [] => by simp [crossingProduct, ofWord]
  | (i, b) :: w => by
    rw [crossingProduct, show labelBelow (i, b) (fun _ : Fin n => v) = fun _ => v from rfl,
      exponentSum_cons, neg_add, zpow_add, mul_inv, Units.val_mul, crossingProduct_const v w,
      List.length_cons, pow_succ, Units.val_mul]
    cases b <;> simp <;> ring

/-- For one colour the numerator is the normalised Burau minor. -/
theorem potentialNumerator_const (w : BraidWord (m + 1)) (a : ℂ) :
    potentialNumerator w (fun _ => a) =
      burauValue (Units.mk0 (exp a) (exp_ne_zero a)) w := by
  rw [potentialNumerator_eq w (labelThrough_const a w), burauValue, sub_eq_add_neg, zpow_add,
    Units.val_mul, crossingProduct_const, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
    neg_pow, pow_add, show expUnits (fun _ : Fin (m + 1) => a) =
      fun _ => Units.mk0 (exp a) (exp_ne_zero a) from rfl,
    show (fun _ : Fin (m + 1) => Units.mk0 (exp (2 * a)) (exp_ne_zero _)) =
      fun _ => Units.mk0 (exp a) (exp_ne_zero a) ^ 2 from
      funext fun _ => Units.ext (by simp [← exp_nat_mul])]
  simp [exp_nat_mul]
  left
  ring

/-- At one variable the numerator of a closed braid is the Conway polynomial of its closure. -/
theorem potentialNumerator_const_eq_conway {C : NonemptyLinkType → Polynomial ℤ}
    (hC : IsConwayInvariant C) {L : Link} (hL : L.numComponents ≠ 0) {w : BraidWord (m + 1)}
    (hw : w.closureDiagram.Represents L) {a : ℂ} (ha : exp a ≠ exp (-a)) :
    potentialNumerator w (fun _ => a) = Polynomial.aeval (exp a - exp (-a)) (C (.of L hL)) := by
  have e : ((Units.mk0 (exp a) (exp_ne_zero a) : ℂˣ) : ℂ) -
      (((Units.mk0 (exp a) (exp_ne_zero a))⁻¹ : ℂˣ) : ℂ) = exp a - exp (-a) := by simp [exp_neg]
  rw [potentialNumerator_const, ← conway_eq_burauValue hC (by rw [e]; exact sub_ne_zero.2 ha) hL hw,
    e]

end Canon.BraidWord
