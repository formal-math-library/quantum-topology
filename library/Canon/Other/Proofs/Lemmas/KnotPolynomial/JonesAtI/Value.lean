import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.UnorientedSmoothing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesAtI.Flip
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesLink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Jones polynomial of a diagram at a fourth root of unity

At `t^(1/2) = exp(πi/4)` the skein relation is `V₊ + V₋ = -√2 V₀`, so all values are real. Turning
components round multiplies the value by a power of `exp(πi/4)`, so it vanishes unless the
diagram is evenly linked. In that case it is `± (-√2) ^ (k - 1)` for `k` components: at a crossing
of two components the switched diagram has value zero, and at a crossing of a component with
itself the only other possibility would give the smoothing against the orientation a squared
modulus five times a power of two.

## Main results

* `LinkDiagram.IsSkeinTriple.eval_I_jonesPolynomial`
* `LinkDiagram.IsProjectionOf.eval_I_eq_zero`
* `LinkDiagram.IsProjectionOf.exists_sign_eval_I`
-/

noncomputable section

open LaurentPolynomial Complex Finset

namespace Canon

/-- The square root `exp(πi/4)` of `i`. -/
abbrev sqrtI : ℂˣ := Units.mk0 (Complex.exp (Real.pi * I / 4)) (Complex.exp_ne_zero _)

/-- The bracket variable at which `t^(1/2) = exp(πi/4)`. -/
private def bracketPoint : ℂˣ :=
  Units.mk0 (Complex.exp (-(Real.pi * I / 8))) (Complex.exp_ne_zero _)

/-- The factor of a positive curl at that point. -/
private def curlFactor : ℂˣ := -bracketPoint ^ (-3 : ℤ)

private lemma sqrtI_val : (sqrtI : ℂ) = (Real.sqrt 2 / 2 : ℝ) * (1 + I) := by
  show Complex.exp (Real.pi * I / 4) = _
  rw [show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

private lemma sqrt_two_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrtI_sq : (sqrtI : ℂ) ^ 2 = I := by
  rw [sqrtI_val]
  push_cast
  linear_combination (1 + I) ^ 2 / 4 * sqrt_two_sq + 1 / 2 * Complex.I_sq

private lemma sqrtI_inv : ((sqrtI⁻¹ : ℂˣ) : ℂ) = (Real.sqrt 2 / 2 : ℝ) * (1 - I) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [sqrtI_val]
  push_cast
  linear_combination (1 - I ^ 2) / 4 * sqrt_two_sq - 1 / 2 * Complex.I_sq

private lemma sqrtI_inv_sq : ((sqrtI⁻¹ : ℂˣ) : ℂ) ^ 2 = -I := by
  rw [sqrtI_inv]
  push_cast
  linear_combination (1 - I) ^ 2 / 4 * sqrt_two_sq + 1 / 2 * Complex.I_sq

private lemma bracketPoint_zpow_neg_two : bracketPoint ^ (-2 : ℤ) = sqrtI := Units.ext <| by
  rw [Units.val_zpow_eq_zpow_val]
  show Complex.exp (-(Real.pi * I / 8)) ^ (-2 : ℤ) = Complex.exp (Real.pi * I / 4)
  rw [← Complex.exp_int_mul]
  push_cast
  ring_nf

private lemma curlFactor_mul : (curlFactor : ℂ) * bracketPoint = -(sqrtI : ℂ) := by
  rw [← bracketPoint_zpow_neg_two, curlFactor, Units.val_neg, neg_mul, ← Units.val_mul,
    ← zpow_add_one]
  rfl

private lemma curlFactor_mul_inv : (curlFactor : ℂ) * (bracketPoint⁻¹ : ℂˣ) = -I := by
  rw [← sqrtI_sq, ← bracketPoint_zpow_neg_two, curlFactor, Units.val_neg, neg_mul,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_sub_one, ← zpow_natCast, ← zpow_mul]
  rfl

private lemma curlFactor_zpow_neg_two : curlFactor ^ (-2 : ℤ) = sqrtI ^ (-3 : ℤ) := by
  rw [← bracketPoint_zpow_neg_two, curlFactor, neg_eq_neg_one_mul, mul_zpow, ← zpow_mul,
    ← zpow_mul]
  norm_num

namespace UnorientedDiagram

/-- The bracket at the point over `exp(πi/4)`. -/
private def bracketValue (U : UnorientedDiagram) : ℂ :=
  eval₂ (Int.castRingHom ℂ) bracketPoint U.reducedKauffmanBracket

private lemma bracketValue_eq_smooth (U : UnorientedDiagram) (c : Fin U.numCrossings) :
    U.bracketValue = bracketPoint * (U.smooth c false).bracketValue +
      (bracketPoint⁻¹ : ℂˣ) * (U.smooth c true).bracketValue := by
  rw [bracketValue, U.reducedKauffmanBracket_eq_smooth c]
  simp only [bracketValue, map_add, map_mul, eval₂_T, zpow_one, zpow_neg_one]

end UnorientedDiagram

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The value at `exp(πi/4)` from the bracket. -/
private lemma eval_I_eq (D : LinkDiagram) :
    eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial =
      ((curlFactor ^ D.writhe : ℂˣ) : ℂ) * D.toUnorientedDiagram.bracketValue := by
  have h : ∀ p, eval₂ (Int.castRingHom ℂ) sqrtI p =
      eval₂ (Int.castRingHom ℂ) bracketPoint (jonesToBracketVariable p) := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      simp only [map_mul, jonesToBracketVariable_C, jonesToBracketVariable_T, eval₂_C, eval₂_T,
        ← bracketPoint_zpow_neg_two, ← zpow_mul]
  have hs : ((((-3 * D.writhe).negOnePow : ℤˣ) : ℤ) : ℂ) =
      (((-1 : ℂˣ) ^ D.writhe : ℂˣ) : ℂ) := by
    rw [(Int.negOnePow_eq_iff _ _).2 (⟨-2 * D.writhe, by ring⟩ :
      Even (-3 * D.writhe - D.writhe)), Units.val_zpow_eq_zpow_val]
    rcases Int.even_or_odd D.writhe with hw | hw
    · simp [Int.negOnePow_even _ hw, hw.neg_one_zpow]
    · simp [Int.negOnePow_odd _ hw, hw.neg_one_zpow]
  rw [h, jonesToBracketVariable_jonesPolynomial, jonesPolynomialA, map_mul, map_mul, eval₂_C,
    eval₂_T, eq_intCast, hs, curlFactor, neg_eq_neg_one_mul (bracketPoint ^ (-3 : ℤ)), mul_zpow,
    ← zpow_mul, Units.val_mul]
  rfl

/-- At `exp(πi/4)` the skein relation is `V₊ + V₋ = -√2 V₀`. -/
theorem IsSkeinTriple.eval_I_jonesPolynomial {Dp Dm D₀ : LinkDiagram}
    (h : IsSkeinTriple Dp Dm D₀) :
    eval₂ (Int.castRingHom ℂ) sqrtI Dp.jonesPolynomial +
      eval₂ (Int.castRingHom ℂ) sqrtI Dm.jonesPolynomial =
        -(Real.sqrt 2 : ℂ) * eval₂ (Int.castRingHom ℂ) sqrtI D₀.jonesPolynomial := by
  have e := congrArg (eval₂ (Int.castRingHom ℂ) sqrtI) (jonesPolynomial_skein h)
  simp only [map_sub, map_mul, eval₂_T, zpow_neg, zpow_ofNat, ← inv_pow,
    Units.val_pow_eq_pow_val] at e
  rw [sqrtI_sq, sqrtI_inv_sq, pow_one, pow_one, sqrtI_inv, sqrtI_val] at e
  push_cast at e
  linear_combination I * e +
    ((eval₂ (Int.castRingHom ℂ) sqrtI Dp.jonesPolynomial) +
      eval₂ (Int.castRingHom ℂ) sqrtI Dm.jonesPolynomial) * Complex.I_sq +
    (Real.sqrt 2 : ℂ) * eval₂ (Int.castRingHom ℂ) sqrtI D₀.jonesPolynomial * Complex.I_sq

/-- The value of the diagram of a trivial link. -/
private lemma eval_I_of_isUnlink (hD : D.Represents L) (hL : L.IsUnlink) :
    eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial =
      (-(Real.sqrt 2 : ℂ)) ^ (L.numComponents - 1) := by
  rw [jonesPolynomial_eq_of_represents
      ((represents_iff_of_isIsotopic hL.isIsotopic_unlink).1 hD)
      (KnotExample.circles_isProjectionOf_unlink _).represents, jonesPolynomial_circles, map_pow]
  congr 1
  simp only [map_sub, map_neg, eval₂_T, zpow_one, zpow_neg, sqrtI_inv, sqrtI_val]
  push_cast
  ring

/-- The values at `exp(πi/4)` are real. -/
theorem Represents.conj_eval_I (hD : D.Represents L) :
    starRingEnd ℂ (eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial) =
      eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial := by
  choose E hE using Link.exists_represents
  let V : Link → ℂ := fun M => eval₂ (Int.castRingHom ℂ) sqrtI (E M).jonesPolynomial
  have hV : ∀ M (F : LinkDiagram), F.Represents M →
      V M = eval₂ (Int.castRingHom ℂ) sqrtI F.jonesPolynomial := fun M F hF => by
    simp only [V, jonesPolynomial_eq_of_represents (hE M) hF]
  clear_value V
  have h := eq_zero_of_skein (R := ℂ) (v := Units.mk0 I I_ne_zero)
    (z := I * Real.sqrt 2) (fun M => starRingEnd ℂ (V M) - V M)
    (fun M M' hM => by
      show starRingEnd ℂ (V M) - V M = starRingEnd ℂ (V M') - V M'
      rw [hV M (E M') ((represents_iff_of_isIsotopic hM).2 (hE M')), hV M' (E M') (hE M')])
    (fun Lp Lm L₀ ⟨Dp, Dm, D₀, ht, hp, hm, h₀⟩ => by
      have e := ht.eval_I_jonesPolynomial
      have e' := congrArg (starRingEnd ℂ) e
      simp only [map_add, map_mul, map_neg, Complex.conj_ofReal] at e'
      rw [hV Lp Dp hp, hV Lm Dm hm, hV L₀ D₀ h₀]
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, smul_eq_mul]
      linear_combination -I * (e' - e))
    (fun M hM => by
      rw [hV M (E M) (hE M), eval_I_of_isUnlink (hE M) hM, map_pow, map_neg, Complex.conj_ofReal,
        sub_self]) L
  simp only [sub_eq_zero] at h
  rwa [hV L D hD] at h

/-- Visits on one component lie on one component of the code. -/
lemma FollowsOrder.componentSetoid_of_eq {ι : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ}
    (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool} (h : (v x).1 = (v y).1) :
    D.componentSetoid (x.1, D.outSlot x.1 x.2) (y.1, D.outSlot y.1 y.2) := by
  classical
  let B : Fin D.numCrossings × Bool → Finset (Fin D.numCrossings × Bool) := fun w =>
    univ.filter fun z => (v z).1 = (v w).1 ∧
      circleGap (v w).2 (v z).2 < circleGap (v w).2 (v y).2
  suffices key : ∀ (n : ℕ) (w : Fin D.numCrossings × Bool), (B w).card ≤ n →
      (v y).1 = (v w).1 → D.componentSetoid (w.1, D.outSlot w.1 w.2) (y.1, D.outSlot y.1 y.2) by
    exact key _ x le_rfl h.symm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    obtain ⟨u, hu, huc, humin⟩ := hv.2 w
    have hstep : D.componentSetoid (w.1, D.outSlot w.1 w.2) (u.1, D.outSlot u.1 u.2) :=
      .trans _ _ _ (.rel _ _ (Or.inl hu)) (.rel _ _ (Or.inr (opposite_inSlot u.1 u.2)))
    rcases (humin y hw).eq_or_lt with e | e
    · obtain rfl := hv.eq_of_circleGap_eq huc hw e
      exact hstep
    · have humem : u ∈ B w := mem_filter.2 ⟨mem_univ _, huc, e⟩
      have hgap := circleGap_sub e
      have hsub : B u ⊆ (B w).erase u := by
        intro z hz
        obtain ⟨hz₁, hz₂⟩ := (mem_filter.1 hz).2
        refine mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_univ _, hz₁.trans huc, ?_⟩⟩
        · rintro rfl
          rw [circleGap_self] at hz₂
          exact (circleGap_le_one _ _).not_gt hz₂
        · rw [circleGap_add (a := (v w).2) (b := (v u).2) (c := (v z).2)]
          · linarith
          · linarith [circleGap_le_one (v w).2 (v y).2]
      have hcard := card_le_card hsub
      rw [card_erase_of_mem humem] at hcard
      have := card_pos.2 ⟨u, humem⟩
      exact .trans _ _ _ hstep (ih (n - 1) (by omega) u (by omega) (hw.trans huc.symm))

/-- The value at `exp(πi/4)` vanishes if the diagram is not evenly linked. -/
theorem IsProjectionOf.eval_I_eq_zero (hD : D.IsProjectionOf L) (hne : ¬ D.IsEvenlyLinked) :
    eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial = 0 := by
  classical
  simp only [IsEvenlyLinked, not_forall] at hne
  obtain ⟨f, hf, hdvd⟩ := hne
  obtain ⟨v, hlist, hv, hfree, hs⟩ := hD.exists_crossingList
  let r : Fin L.numComponents → Bool := fun i =>
    if h : ∃ x, (v x).1 = i then f (h.choose.1, D.outSlot h.choose.1 h.choose.2) else false
  have hr : ∀ c b, r (v (c, b)).1 = f (c, D.outSlot c b) := fun c b => by
    have h : ∃ x, (v x).1 = (v (c, b)).1 := ⟨_, rfl⟩
    simp only [r, dif_pos h]
    exact hf.eq_of_rel (hv.componentSetoid_of_eq h.choose_spec)
  have hflip : ∀ c, (r (v (c, true)).1 ^^ r (v (c, false)).1) = !decide (f (c, 0) = f (c, 1)) :=
    fun c => by
      have h2 : f (c, 2) = f (c, 0) := hf.1 (c, 0)
      have h3 : f (c, 3) = f (c, 1) := hf.1 (c, 1)
      rw [hr, hr]
      cases hp : D.isPositive c <;> simp [outSlot, hp, h2, h3] <;>
        cases f (c, 0) <;> cases f (c, 1) <;> rfl
  obtain ⟨D', E, hD', hfree', hsign, hedge⟩ :=
    hD.exists_reverseComponents_slotEquiv hlist (e₁ := Equiv.refl _) (by simpa using hv) hfree
      (by simpa using hs) r
  have hiso : D.toUnorientedDiagram.IsIso D'.toUnorientedDiagram :=
    UnorientedDiagram.isIso_iff.2 ⟨hfree', E, _, hedge⟩
  have hw : D'.writhe = D.writhe + -2 * D.flipSum f := by
    rw [writhe, writhe, flipSum, Finset.mul_sum, ← sum_add_distrib]
    refine (Fintype.sum_equiv E _ _ fun c => ?_).symm
    simp only [sign, hsign, Equiv.refl_apply, hflip]
    by_cases he : f (c, 0) = f (c, 1) <;> cases hp : D.isPositive c <;> simp [he]
  have hb : D'.toUnorientedDiagram.bracketValue = D.toUnorientedDiagram.bracketValue := by
    rw [UnorientedDiagram.bracketValue, UnorientedDiagram.bracketValue,
      hiso.reducedKauffmanBracket_eq]
  have h1 := hD'.represents.conj_eval_I
  have h0 := hD.represents.conj_eval_I
  rw [eval_I_eq] at h0 ⊢
  rw [eval_I_eq, hb, hw, zpow_add, zpow_mul, curlFactor_zpow_neg_two, ← zpow_mul, Units.val_mul,
    mul_right_comm, map_mul, h0] at h1
  by_contra hne
  have hreal := mul_left_cancel₀ hne h1
  have h2 : ((sqrtI ^ (-3 * D.flipSum f) : ℂˣ) : ℂ) =
      Complex.exp (((-3 * D.flipSum f : ℤ) : ℂ) * (Real.pi * I / 4)) := by
    rw [Units.val_zpow_eq_zpow_val]
    exact (Complex.exp_int_mul _ _).symm
  rw [h2, Complex.conj_eq_iff_im,
    show ((-3 * D.flipSum f : ℤ) : ℂ) * ((Real.pi : ℂ) * I / 4) =
      (((-3 * D.flipSum f : ℤ) : ℝ) * Real.pi / 4 : ℝ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff] at hreal
  obtain ⟨m, hm⟩ := hreal
  have h4 : (4 : ℝ) * m = ((-3 * D.flipSum f : ℤ) : ℝ) := by
    have := Real.pi_ne_zero
    field_simp at hm
    linarith
  have h4' : (4 : ℤ) * m = -3 * D.flipSum f := by exact_mod_cast h4
  exact hdvd ⟨m + D.flipSum f, by linarith⟩

/-- The values at a crossing, at the switched one and at the oriented smoothing, with the bracket
of the other smoothing. -/
private lemma exists_eval_I_smooth (D : LinkDiagram) (c : Fin D.numCrossings) :
    ∃ (ε : ℤ) (Y : ℂ), (ε = 1 ∨ ε = -1) ∧
      Complex.normSq Y =
        Complex.normSq (D.toUnorientedDiagram.smooth c (D.isPositive c)).bracketValue ∧
      eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial =
        -((sqrtI ^ ε : ℂˣ) : ℂ) * eval₂ (Int.castRingHom ℂ) sqrtI (D.smooth c).jonesPolynomial -
          (ε : ℂ) * I * Y ∧
      eval₂ (Int.castRingHom ℂ) sqrtI (D.switchCrossing c).jonesPolynomial =
        -((sqrtI ^ (-ε) : ℂˣ) : ℂ) *
            eval₂ (Int.castRingHom ℂ) sqrtI (D.smooth c).jonesPolynomial + (ε : ℂ) * I * Y := by
  have hn : ∀ n : ℤ, Complex.normSq ((curlFactor ^ n : ℂˣ) : ℂ) = 1 := fun n => by
    have ha : ‖(bracketPoint : ℂ)‖ = 1 := by
      show ‖Complex.exp (-(Real.pi * I / 8))‖ = 1
      rw [show -((Real.pi : ℂ) * I / 8) = ((-Real.pi / 8 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [Complex.normSq_eq_norm_sq]
    simp [curlFactor, Units.val_zpow_eq_zpow_val, ha]
  have hqi : ((curlFactor⁻¹ : ℂˣ) : ℂ) * (bracketPoint : ℂ) = I := by
    have h := curlFactor_mul_inv
    simp only [Units.val_inv_eq_inv_val] at h ⊢
    rw [← inv_inv ((bracketPoint : ℂˣ) : ℂ), ← mul_inv, h, inv_neg, Complex.inv_I, neg_neg]
  have hqi' : ((curlFactor⁻¹ : ℂˣ) : ℂ) * ((bracketPoint⁻¹ : ℂˣ) : ℂ) =
      -((sqrtI⁻¹ : ℂˣ) : ℂ) := by
    have h := curlFactor_mul
    simp only [Units.val_inv_eq_inv_val]
    rw [← mul_inv, h, inv_neg]
  have hp := curlFactor_mul
  have hp' := curlFactor_mul_inv
  have hsw : (D.switchCrossing c).toUnorientedDiagram.bracketValue =
      bracketPoint * (D.toUnorientedDiagram.smooth c true).bracketValue +
        (bracketPoint⁻¹ : ℂˣ) * (D.toUnorientedDiagram.smooth c false).bracketValue := by
    have h : (D.switchCrossing c).toUnorientedDiagram.reducedKauffmanBracket = _ :=
      D.toUnorientedDiagram.reducedKauffmanBracket_rotate_single c
        (k := fun d => if d = c then (if D.isPositive c then 3 else 1) else 0)
        (by cases D.isPositive c <;> simp) fun d hd => by simp [hd]
    rw [UnorientedDiagram.bracketValue, h]
    simp only [UnorientedDiagram.bracketValue, map_add, map_mul, eval₂_T, zpow_one, zpow_neg_one]
  have h0 : eval₂ (Int.castRingHom ℂ) sqrtI (D.smooth c).jonesPolynomial =
      ((curlFactor ^ (D.writhe - D.sign c) : ℂˣ) : ℂ) *
        (D.toUnorientedDiagram.smooth c (!D.isPositive c)).bracketValue := by
    rw [eval_I_eq, writhe_smooth]
    rfl
  refine ⟨D.sign c, ((curlFactor ^ (D.writhe - D.sign c) : ℂˣ) : ℂ) *
    (D.toUnorientedDiagram.smooth c (D.isPositive c)).bracketValue,
    by cases h : D.isPositive c <;> simp [sign, h], by rw [map_mul, hn, one_mul], ?_, ?_⟩
  · rw [h0, eval_I_eq, D.toUnorientedDiagram.bracketValue_eq_smooth c]
    have hw : D.writhe = (D.writhe - D.sign c) + D.sign c := by ring
    nth_rewrite 1 [hw]
    rw [zpow_add, Units.val_mul]
    generalize ((curlFactor ^ (D.writhe - D.sign c) : ℂˣ) : ℂ) = Q
    cases h : D.isPositive c <;>
      simp only [sign, h, Bool.false_eq_true, if_false, if_true, zpow_one, zpow_neg_one,
        Bool.not_false, Bool.not_true, Int.cast_neg, Int.cast_one]
    · linear_combination Q * (D.toUnorientedDiagram.smooth c false).bracketValue * hqi +
        Q * (D.toUnorientedDiagram.smooth c true).bracketValue * hqi'
    · linear_combination Q * (D.toUnorientedDiagram.smooth c false).bracketValue * hp +
        Q * (D.toUnorientedDiagram.smooth c true).bracketValue * hp'
  · rw [h0, eval_I_eq, writhe_switchCrossing, hsw,
      show D.writhe - 2 * D.sign c = (D.writhe - D.sign c) + -D.sign c by ring, zpow_add,
      Units.val_mul]
    generalize ((curlFactor ^ (D.writhe - D.sign c) : ℂˣ) : ℂ) = Q
    cases h : D.isPositive c <;>
      simp only [sign, h, Bool.false_eq_true, if_false, if_true, zpow_one, zpow_neg_one, neg_neg,
        Bool.not_false, Bool.not_true, Int.cast_neg, Int.cast_one]
    · linear_combination Q * (D.toUnorientedDiagram.smooth c true).bracketValue * hp +
        Q * (D.toUnorientedDiagram.smooth c false).bracketValue * hp'
    · linear_combination Q * (D.toUnorientedDiagram.smooth c true).bracketValue * hqi +
        Q * (D.toUnorientedDiagram.smooth c false).bracketValue * hqi'

/-- The value at `exp(πi/4)` of an evenly linked diagram with `k` components is, up to sign,
`(-√2) ^ (k - 1)`. -/
theorem IsProjectionOf.exists_sign_eval_I (hD : D.IsProjectionOf L) (hev : D.IsEvenlyLinked) :
    ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ eval₂ (Int.castRingHom ℂ) sqrtI D.jonesPolynomial =
      (r : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ (D.numComponents - 1) := by
  suffices key : ∀ (n : ℕ) (E : LinkDiagram) (M : Link), E.numCrossings = n →
      E.IsProjectionOf M → E.IsEvenlyLinked →
      ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ eval₂ (Int.castRingHom ℂ) sqrtI E.jonesPolynomial =
        (r : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ (E.numComponents - 1) from key _ D L rfl hD hev
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  suffices inner : ∀ (k : ℕ) (E : LinkDiagram) (M : Link) (ts : List (List _)),
      E.numCrossings = n → E.IsProjectionOf M → SkeinState.IsTraversal E.visitPerm ts →
      (univ.filter fun c => E.upperVisit c ≠
        SkeinState.ascendingPattern ts.flatten c).card = k →
      E.IsEvenlyLinked →
      ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ eval₂ (Int.castRingHom ℂ) sqrtI E.jonesPolynomial =
        (r : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ (E.numComponents - 1) by
    intro E M hn hE hev
    obtain ⟨ts, hts⟩ := SkeinState.exists_isTraversal E.visitPerm
    exact inner _ E M ts hn hE hts rfl hev
  intro k
  induction k with
  | zero =>
    intro E M ts _ hE hts hk _
    have heq : ∀ c, E.upperVisit c = SkeinState.ascendingPattern ts.flatten c := fun c => by
      by_contra h
      exact notMem_empty c (card_eq_zero.1 hk ▸ mem_filter.2 ⟨mem_univ c, h⟩)
    have hU := hE.isUnlink_of_isAscending hts
      ((SkeinState.isAscending_ascendingPattern _ hts.nodup).congr fun c _ => heq c)
    exact ⟨1, Or.inl rfl, by
      rw [eval_I_of_isUnlink hE.represents hU, hE.numComponents_eq, Int.cast_one, one_mul]⟩
  | succ k ihk =>
    intro E M ts hn hE hts hk hev
    obtain ⟨c, hc⟩ := card_pos.1 (Nat.zero_lt_succ k |>.trans_eq hk.symm)
    have hc' := (mem_filter.1 hc).2
    obtain ⟨M', hE'⟩ := hE.exists_switchCrossing c
    obtain ⟨M₀, hE₀⟩ := hE.exists_smooth c
    obtain ⟨ε, Y, hε, hY, hV, hV'⟩ := E.exists_eval_I_smooth c
    set V := eval₂ (Int.castRingHom ℂ) sqrtI E.jonesPolynomial
    have hswitch : (E.switchCrossing c).IsEvenlyLinked →
        ∃ r : ℤ, (r = 1 ∨ r = -1) ∧
          eval₂ (Int.castRingHom ℂ) sqrtI (E.switchCrossing c).jonesPolynomial =
            (r : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ (E.numComponents - 1) := fun hev' => by
      have hcount : (univ.filter fun d => SkeinState.switchAt E.upperVisit c d ≠
          SkeinState.ascendingPattern ts.flatten d).card = k := by
        have herase : (univ.filter fun d => SkeinState.switchAt E.upperVisit c d ≠
            SkeinState.ascendingPattern ts.flatten d) =
            (univ.filter fun d => E.upperVisit d ≠
              SkeinState.ascendingPattern ts.flatten d).erase c := by
          ext d
          by_cases hd : d = c
          · subst hd
            simp only [mem_filter, mem_erase, mem_univ, true_and,
              SkeinState.switchAt_apply_self, ne_eq, not_true_eq_false, false_and, iff_false,
              not_not]
            revert hc'
            cases E.upperVisit d <;> cases SkeinState.ascendingPattern ts.flatten d <;> simp
          · simp [SkeinState.switchAt_apply_of_ne hd, hd]
        rw [herase, card_erase_of_mem hc, hk, Nat.add_sub_cancel]
      have hnum : (E.switchCrossing c).numComponents = E.numComponents :=
        E.toUnorientedDiagram.numComponents_rotate _
      rw [← hnum]
      refine ihk (E.switchCrossing c) M' ts hn hE'
        ((E.visitPerm_switchCrossing c).symm ▸ hts) ?_ hev'
      exact (congrArg (fun o : Fin E.numCrossings → Bool => (univ.filter fun d =>
        o d ≠ SkeinState.ascendingPattern ts.flatten d).card)
          (E.upperVisit_switchCrossing c)).trans hcount
    have hlt : E.numCrossings - 1 < n := by have := c.isLt; omega
    have hsum : V + eval₂ (Int.castRingHom ℂ) sqrtI (E.switchCrossing c).jonesPolynomial =
        -(Real.sqrt 2 : ℂ) * eval₂ (Int.castRingHom ℂ) sqrtI (E.smooth c).jonesPolynomial := by
      rw [hV, hV']
      rcases hε with rfl | rfl <;>
        simp only [zpow_one, zpow_neg_one, neg_neg, sqrtI_val, sqrtI_inv] <;> push_cast <;> ring
    have hne₀ := E.numComponents_smooth_ne_zero c
    by_cases hrel : E.componentSetoid (c, 0) (c, 1)
    swap
    · -- two components meet at the crossing
      have hnum := numComponents_smooth_of_not_rel hrel
      obtain ⟨r, hr, he⟩ := ih _ hlt _ M₀ rfl hE₀ (hev.smooth hrel)
      refine ⟨r, hr, ?_⟩
      rw [hE'.eval_I_eq_zero (hev.not_switchCrossing hrel), add_zero, he] at hsum
      rw [hsum, show E.numComponents - 1 = ((E.smooth c).numComponents - 1) + 1 by omega]
      ring
    -- a component crosses itself
    have hnum := numComponents_smooth_of_rel hrel
    obtain ⟨m, hm⟩ : ∃ m, E.numComponents = m + 1 := ⟨E.numComponents - 1, by
      have := E.toUnorientedDiagram.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne'); omega⟩
    obtain ⟨r, hr, he⟩ := hswitch ((isEvenlyLinked_switchCrossing_iff hrel).2 hev)
    rw [hm, Nat.add_sub_cancel] at he ⊢
    rw [he] at hsum
    by_cases hev₀ : (E.smooth c).IsEvenlyLinked
    swap
    · refine ⟨-r, by omega, ?_⟩
      rw [hE₀.eval_I_eq_zero hev₀, mul_zero] at hsum
      push_cast
      linear_combination hsum
    obtain ⟨r₀, hr₀, he₀⟩ := ih _ hlt _ M₀ rfl hE₀ hev₀
    rw [hnum, hm, Nat.add_sub_cancel] at he₀
    rw [he₀] at hsum hV
    have hV2 : V = (2 * r₀ - r : ℤ) * (-(Real.sqrt 2 : ℂ)) ^ m := by
      push_cast
      linear_combination hsum + (r₀ : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ m * sqrt_two_sq
    by_cases hrr : r₀ = r
    · exact ⟨r, hr, by rw [hV2, hrr]; push_cast; ring⟩
    -- otherwise the value of the smoothing against the orientation is impossible
    exfalso
    have hY5 : Complex.normSq Y = 5 * 2 ^ m := by
      have hval : (ε : ℂ) * I * Y = (-(Real.sqrt 2 : ℂ)) ^ m *
          ((r₀ : ℂ) * (-2 + (ε : ℂ) * I)) := by
        have hr' : (r : ℂ) = -(r₀ : ℂ) := by
          rcases hr with rfl | rfl <;> rcases hr₀ with rfl | rfl <;> simp_all
        rw [hV2] at hV
        rcases hε with rfl | rfl <;>
          [rw [zpow_one, sqrtI_val] at hV; rw [zpow_neg_one, sqrtI_inv] at hV] <;>
          push_cast at hV ⊢
        · linear_combination hV + (-(Real.sqrt 2 : ℂ)) ^ m * hr' +
            (r₀ : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ m * (1 + I) / 2 * sqrt_two_sq
        · linear_combination hV + (-(Real.sqrt 2 : ℂ)) ^ m * hr' +
            (r₀ : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ m * (1 - I) / 2 * sqrt_two_sq
      have hn := congrArg Complex.normSq hval
      rw [map_mul, map_mul, Complex.normSq_I, map_mul, map_mul, map_pow,
        Complex.normSq_neg, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)] at hn
      rcases hr₀ with rfl | rfl <;> rcases hε with rfl | rfl <;>
        simp [Complex.normSq_apply] at hn ⊢ <;> linarith
    obtain ⟨M₁, hM₁⟩ := hE.exists_smooth_represents c (E.isPositive c)
    obtain ⟨E₁, L₁, hE₁, hiso⟩ := hM₁.exists_isProjectionOf
    have hn₁ : E₁.numCrossings = E.numCrossings - 1 := by
      obtain ⟨-, e, -, -⟩ := UnorientedDiagram.isIso_iff.1 hiso
      exact Fin.equiv_iff_eq.1 ⟨e⟩
    have hval₁ : eval₂ (Int.castRingHom ℂ) sqrtI E₁.jonesPolynomial = 0 ∨
        ∃ j : ℕ, Complex.normSq (eval₂ (Int.castRingHom ℂ) sqrtI E₁.jonesPolynomial) =
          (2 : ℝ) ^ j := by
      by_cases h : E₁.IsEvenlyLinked
      · obtain ⟨r₁, hr₁, he₁⟩ := ih _ hlt E₁ L₁ hn₁ hE₁ h
        refine Or.inr ⟨E₁.numComponents - 1, ?_⟩
        rw [he₁, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_ofReal,
          Real.mul_self_sqrt (by norm_num)]
        rcases hr₁ with rfl | rfl <;> simp
      · exact Or.inl (hE₁.eval_I_eq_zero h)
    have hY1 : Complex.normSq Y =
        Complex.normSq (eval₂ (Int.castRingHom ℂ) sqrtI E₁.jonesPolynomial) := by
      have ha : ‖(bracketPoint : ℂ)‖ = 1 := by
        show ‖Complex.exp (-(Real.pi * I / 8))‖ = 1
        rw [show -((Real.pi : ℂ) * I / 8) = ((-Real.pi / 8 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hY, eval_I_eq, map_mul]
      simp only [UnorientedDiagram.bracketValue, hiso.reducedKauffmanBracket_eq,
        Complex.normSq_eq_norm_sq]
      simp [curlFactor, Units.val_zpow_eq_zpow_val, ha]
    rw [hY5] at hY1
    rcases hval₁ with h | ⟨j, h⟩ <;> rw [h] at hY1
    · simp at hY1
    · have h5 : 5 * 2 ^ m = 2 ^ j := by exact_mod_cast hY1
      have : 5 ∣ 2 ^ j := ⟨2 ^ m, h5.symm⟩
      exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) this) (by norm_num)

end LinkDiagram

end Canon
