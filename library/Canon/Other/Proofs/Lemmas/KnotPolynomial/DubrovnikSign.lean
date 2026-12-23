import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle

/-!
# The sign between the two forms of Kauffman's invariant

For a planar code with `n` crossings and `s` circles in the all-`A` state put
`κ = (-i)^n (-1)^(s + 1)`. Switching a crossing negates `κ`, the two smoothings multiply it by
`i` and `-i`, regular isotopy keeps it, a positive curl multiplies it by `i`, and on a knot
diagram of writhe `w` it is `i^w`. So multiplying by `κ` carries the Dubrovnik form at `(b, z)`
to Kauffman's `Λ` at `(i b, -i z)`. It is `(-2)^(1 - c)` times the bracket at `A = i` for `c`
components, by which it is invariant.
-/

noncomputable section

open Finset LaurentPolynomial Complex

namespace Canon.UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- The sign `(-i)^n (-1)^(s + 1)` of a code with `n` crossings and `s` circles in its all-`A`
state. -/
def dubrovnikSign (D : UnorientedDiagram) : ℂ :=
  (-I) ^ D.numCrossings * (-1) ^ (D.stateCircles ∅ + 1)

/-- Each change of smoothing in a planar code changes the parity of the number of circles. -/
theorem IsPlanar.even_stateCircles_add (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) :
    Even (D.stateCircles B + B.card + D.stateCircles ∅) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨_, by rw [card_empty, add_zero]⟩
  | insert a B ha ih =>
    rw [card_insert_of_notMem ha, Nat.even_iff] at *
    obtain ⟨-, h⟩ | ⟨-, h⟩ := hD.isMerge_or_isMerge ha <;>
      have hc := h.card_quotient <;> simp only [stateCircles_eq] at * <;> omega

lemma neg_one_pow_congr {m n : ℕ} (h : Even (m + n)) : (-1 : ℂ) ^ m = (-1) ^ n := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, ((Nat.even_add.1 h).1 hm).neg_one_pow]
  · rw [hm.neg_one_pow, (Nat.not_even_iff_odd.1
      (mt (Nat.even_add.1 h).2 (Nat.not_even_iff_odd.2 hm))).neg_one_pow]

lemma one_le_stateCircles_of_ne_zero (hne : D.numComponents ≠ 0)
    (B : Finset (Fin D.numCrossings)) : 1 ≤ D.stateCircles B := by
  rcases D.numComponents_ne_zero_iff.1 hne with h | h
  · have : NeZero D.numCrossings := ⟨h⟩
    exact le_add_right (Nat.succ_le_of_lt (card_pos.2 (univ_nonempty.image _)))
  · exact le_add_left (Nat.one_le_iff_ne_zero.2 h)

/-- The bracket at `A = i` is the sign times `(-2)^(c - 1)`. -/
theorem eval₂_classicalBracket (hD : D.IsPlanar) (hne : D.numComponents ≠ 0) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 I I_ne_zero) D.classicalBracket =
      D.dubrovnikSign * (-2) ^ (D.numComponents - 1) := by
  have hcv : eval₂ (Int.castRingHom ℂ) (Units.mk0 I I_ne_zero) circleValue = 2 := by
    simp [circleValue]
    norm_num
  have hterm : ∀ B : Finset (Fin D.numCrossings),
      eval₂ (Int.castRingHom ℂ) (Units.mk0 I I_ne_zero)
          (T ((D.numCrossings : ℤ) - 2 * B.card) * circleValue ^ (D.stateCircles B - 1)) =
        I ^ D.numCrossings * (-1) ^ (D.stateCircles ∅ + 1) * (-2) ^ (D.stateCircles B - 1) := by
    intro B
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.1 (one_le_stateCircles_of_ne_zero hne B))
    have hT : ((Units.mk0 I I_ne_zero ^ ((D.numCrossings : ℤ) - 2 * B.card) : ℂˣ) : ℂ) =
        I ^ D.numCrossings * (-1) ^ B.card := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_sub₀ I_ne_zero, zpow_natCast,
        show (2 * (B.card : ℤ)) = ((2 * B.card : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        pow_mul, I_sq, div_eq_mul_inv, ← inv_pow]
      norm_num
    rw [map_mul, map_pow, eval₂_T, hT, hcv, hs, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      mul_assoc, mul_assoc]
    congr 1
    rw [neg_pow (2 : ℂ), ← mul_assoc, ← pow_add]
    refine congrArg (· * _) (neg_one_pow_congr ?_)
    have := Nat.even_iff.1 (hD.even_stateCircles_add B)
    rw [hs] at this
    rw [Nat.even_iff]
    omega
  have hsum : ∑ B : Finset (Fin D.numCrossings), (-2 : ℂ) ^ (D.stateCircles B - 1) =
      (-1) ^ D.numCrossings * (-2) ^ (D.numComponents - 1) := by
    refine mul_right_cancel₀ (show (-2 : ℂ) ≠ 0 by norm_num) ?_
    rw [sum_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hne)]
    have h := congrArg (Int.cast : ℤ → ℂ) D.sum_neg_two_pow_stateCircles
    push_cast at h
    rw [← h]
    refine sum_congr rfl fun B _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (one_le_stateCircles_of_ne_zero hne B)]
  rw [classicalBracket_of_isPlanar hD hne, reducedKauffmanBracket, map_sum]
  simp only [hterm, ← mul_sum, hsum, dubrovnikSign, neg_pow I]
  ring

theorem dubrovnikSign_circles : (circles 1).dubrovnikSign = 1 := by
  have : IsEmpty (Fin (circles 1).numCrossings) := Fin.isEmpty
  have e : (circles 1).stateCircles ∅ = 1 := by decide
  rw [dubrovnikSign, e]
  show (-I) ^ 0 * _ = _
  norm_num

/-- Regular isotopy keeps the sign. -/
theorem RegularEquiv.dubrovnikSign_eq (h : D.RegularEquiv D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hne : D.numComponents ≠ 0) : D.dubrovnikSign = D'.dubrovnikSign := by
  have hne' := h.numComponents_eq ▸ hne
  have hb := congrArg (eval₂ (Int.castRingHom ℂ) (Units.mk0 I I_ne_zero))
    (classicalBracket_eq_of_regularEquiv hD hD' h)
  rw [eval₂_classicalBracket hD hne, eval₂_classicalBracket hD' hne', h.numComponents_eq] at hb
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) hb

/-- A positive curl multiplies the sign by `i`, a negative one by `-i`. -/
theorem IsKink.dubrovnikSign_eq {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hk : D.IsKink c s) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (he : D.IsErasure {c} D' e) :
    D.dubrovnikSign = (if Even (s : ℕ) then I else -I) * D'.dubrovnikSign := by
  have hne : D.numComponents ≠ 0 := D.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne')
  have hne' := he.numComponents_eq ▸ hne
  have hb := congrArg (eval₂ (Int.castRingHom ℂ) (Units.mk0 I I_ne_zero))
    (hk.classicalBracket_eq hD hD' he)
  rw [eval₂_classicalBracket hD hne, map_mul, eval₂_classicalBracket hD' hne',
    he.numComponents_eq, ← mul_assoc] at hb
  refine (mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) hb).trans (congrArg (· * _) ?_)
  have h3 : I ^ 3 = -I := by rw [show 3 = 2 + 1 from rfl, pow_succ, I_sq]; ring
  split_ifs <;> simp [curlFactor, h3]

/-- Switching a crossing negates the sign. -/
theorem dubrovnikSign_switchCrossing (hD : D.IsPlanar) (c : Fin D.numCrossings) :
    (D.switchCrossing c).dubrovnikSign = -D.dubrovnikSign := by
  have hs : (D.switchCrossing c).stateCircles ∅ = D.stateCircles {c} :=
    D.stateCircles_rotate _ _ _ fun d => by
      by_cases h : d = c <;> simp [h, Xor] <;> exact notMem_empty _
  have := hD.even_stateCircles_add {c}
  rw [card_singleton] at this
  rw [dubrovnikSign, dubrovnikSign, hs,
    neg_one_pow_congr (m := D.stateCircles {c} + 1) (n := D.stateCircles ∅) (by
      rw [Nat.even_iff] at *; omega), pow_succ]
  show (-I) ^ D.numCrossings * _ = _
  ring

/-- The `A`-smoothing multiplies the sign by `i` and the `B`-smoothing by `-i`. -/
theorem dubrovnikSign_smooth (hD : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool) :
    (D.smooth c b).dubrovnikSign = (if b then -I else I) * D.dubrovnikSign := by
  have hn : (-I) ^ D.numCrossings = (-I) ^ (D.numCrossings - 1) * -I := by
    rw [← pow_succ, Nat.sub_add_cancel c.pos]
  have hA : (D.smooth c b).stateCircles ∅ = D.stateCircles (if b then {c} else ∅) := by
    refine (D.stateCircles_smooth c b ∅).trans (congrArg D.stateCircles ?_)
    ext d
    by_cases h : d = c
    · subst h; cases b <;> simp [mem_extendState_self]
    · cases b <;> simp [mem_extendState D c _ _ h, h]
  have := hD.even_stateCircles_add {c}
  rw [card_singleton] at this
  rw [dubrovnikSign, dubrovnikSign, hA, hn]
  show (-I) ^ (D.numCrossings - 1) * _ = _
  cases b
  · simp only [Bool.false_eq_true, if_false]
    linear_combination (-I) ^ (D.numCrossings - 1) * (-1) ^ (D.stateCircles ∅ + 1) * I_mul_I
  · simp only [if_true, neg_one_pow_congr (m := D.stateCircles {c} + 1)
      (n := D.stateCircles ∅) (by rw [Nat.even_iff] at *; omega), pow_succ]
    linear_combination (-I) ^ (D.numCrossings - 1) * (-1) ^ D.stateCircles ∅ * I_mul_I

end Canon.UnorientedDiagram

namespace Canon

namespace LinkDiagram

/-- On a diagram of writhe `w` with `c` components the sign is `i^w (-1)^(c + 1)`. -/
theorem dubrovnikSign_eq_I_zpow_mul {D : LinkDiagram} (hD : D.IsPlanar) :
    D.toUnorientedDiagram.dubrovnikSign = I ^ D.writhe * (-1) ^ (D.numComponents + 1) := by
  set N := univ.filter fun c : Fin D.numCrossings => D.isPositive c = false
  have h := UnorientedDiagram.IsPlanar.even_stateCircles_add hD N
  have hs := D.even_numSeifertCircles_add
  rw [numSeifertCircles] at hs
  change Even (D.stateCircles N + D.numCrossings + D.numComponents) at hs
  have hN : N.card = D.numNegative := by simp [N, numNegative]
  rw [hN] at h
  rw [UnorientedDiagram.dubrovnikSign,
    UnorientedDiagram.neg_one_pow_congr
      (n := D.numCrossings + D.numNegative + (D.numComponents + 1)) (by
      rw [Nat.even_iff] at *; omega), pow_add _ _ (D.numComponents + 1), ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [writhe_eq_sub, zpow_sub₀ I_ne_zero, zpow_natCast, zpow_natCast,
    ← numPositive_add_numNegative, div_eq_mul_inv, ← inv_pow, inv_I, neg_pow I, pow_add, pow_add,
    pow_add]
  rcases Nat.even_or_odd D.numPositive with hp | hp <;>
    rcases Nat.even_or_odd D.numNegative with hq | hq <;>
    simp only [hp.neg_one_pow, hq.neg_one_pow, neg_pow I] <;> ring_nf <;>
    simp [hp.neg_one_pow, hq.neg_one_pow]

/-- On a knot diagram the sign is `i^w`, for the writhe `w`. -/
theorem dubrovnikSign_eq_I_zpow {D : LinkDiagram} (hD : D.IsPlanar) (hK : D.IsKnotDiagram) :
    D.toUnorientedDiagram.dubrovnikSign = I ^ D.writhe := by
  rw [dubrovnikSign_eq_I_zpow_mul hD, show D.numComponents = 1 from hK]
  norm_num

end LinkDiagram

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The sign times a Dubrovnik polynomial is unchanged by regular isotopy. -/
theorem IsDubrovnikPolynomial.mul_dubrovnikSign_eq {b : Rˣ} {z : R}
    {Φ : UnorientedDiagram → R} (h : IsDubrovnikPolynomial b z Φ) {D D' : UnorientedDiagram}
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (he : D.RegularEquiv D') :
    algebraMap ℂ R D.dubrovnikSign * Φ D = algebraMap ℂ R D'.dubrovnikSign * Φ D' := by
  by_cases hne : D.numComponents = 0
  · rw [h.eq_zero D fun h' => h'.2 hne, h.eq_zero D' fun h' => h'.2 (he.numComponents_eq ▸ hne),
      mul_zero, mul_zero]
  · rw [he.dubrovnikSign_eq hD hD' hne, h.regular D D' hD hD' he]

open UnorientedDiagram in
/-- Times the sign, a Dubrovnik polynomial at `(b, z)` is Kauffman's `Λ` at `(i b, -i z)`. -/
theorem IsDubrovnikPolynomial.isKauffmanLambda {b : Rˣ} {z : R} {Φ : UnorientedDiagram → R}
    (h : IsDubrovnikPolynomial b z Φ) :
    IsKauffmanLambda (Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 I I_ne_zero) * b)
      (-(algebraMap ℂ R I) * z) fun D => algebraMap ℂ R D.dubrovnikSign * Φ D where
  circle := by simp [dubrovnikSign_circles, h.circle]
  invariant D D' hD hD' he := h.mul_dubrovnikSign_eq hD hD' (.of_move hD hD' he)
  curl D D' c s e hD hD' hk he := by
    show algebraMap ℂ R D.dubrovnikSign * Φ D = _
    rw [hk.dubrovnikSign_eq hD hD' he, h.curl D D' c s e hD hD' hk he, map_mul]
    split_ifs
    · simp only [Units.val_mul, Units.coe_map, Units.val_mk0]
      exact mul_mul_mul_comm _ _ _ _
    · have hi : (↑(Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 I I_ne_zero))⁻¹ : R) =
          algebraMap ℂ R (-I) := by
        rw [← map_inv, Units.coe_map]
        simp [inv_I]
      rw [mul_inv, Units.val_mul, hi]
      exact mul_mul_mul_comm _ _ _ _
  eq_zero_of_not_isPlanar D hD := by simp [h.eq_zero_of_not_isPlanar D hD]
  eq_zero_of_numComponents_eq_zero D hD := by
    simp [h.eq_zero_of_numComponents_eq_zero D hD]
  skein D hD c := by
    show algebraMap ℂ R D.dubrovnikSign * Φ D +
      algebraMap ℂ R (D.switchCrossing c).dubrovnikSign * Φ (D.switchCrossing c) = _
    simp only [dubrovnikSign_switchCrossing hD, dubrovnikSign_smooth hD, Bool.false_eq_true,
      if_false, if_true, map_neg, map_mul]
    have hI : algebraMap ℂ R I * algebraMap ℂ R I = -1 := by
      rw [← map_mul, I_mul_I, map_neg, map_one]
    linear_combination algebraMap ℂ R D.dubrovnikSign * h.skein D hD c +
      algebraMap ℂ R D.dubrovnikSign * z *
        (Φ (D.smooth c false) - Φ (D.smooth c true)) * hI

end Canon
