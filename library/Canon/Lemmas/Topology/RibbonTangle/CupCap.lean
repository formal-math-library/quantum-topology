import Canon.Lemmas.Topology.RibbonTangle.Bands
import Canon.Lemmas.Topology.RibbonTangle.HalfTurn

/-!
# The standard cup and cap are ribbon tangles

Both are strips of half turns, one hanging from the upper level and one standing on the lower one.

## Main results

* `RibbonTangle.exists_isStdCup`, `RibbonTangle.exists_isStdCap`
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

universe w

namespace RibbonTangle

/-- The strip of half turns over the slots `0` and `1`: the standard cup for `c = -1` and the
standard cap for `c = 1`. -/
def turn (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - (1 / 2 - c * stdOffset p.2) * cos (π * stdStep p.1), 0,
    (1 - c) / 2 + c * (stdDepth p.1 + (1 / 2 - c * stdOffset p.2) / 2 * sin (π * stdStep p.1)))

/-- The standard cup is a strip of half turns. -/
theorem turn_neg_one (t s : I) : turn (-1) (t, s) = stdCupPoint (t, s) := by
  simp only [turn, stdCupPoint, stdDepth, stdStep]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring

/-- The standard cap is a strip of half turns. -/
theorem turn_one (t s : I) : turn 1 (t, s) = stdCapPoint (t, s) := by
  have h : π * (1 - stdStep t) = π - π * stdStep t := by ring
  simp only [stdCapPoint, ← turn_neg_one, turn, unitInterval.coe_symm_eq, stdStep_one_sub,
    stdDepth_one_sub, stdOffset, h, cos_pi_sub, sin_pi_sub]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring

/-- The strip of half turns is smooth. -/
theorem contDiff_turn (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (turn c) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => stdStep p.1 :=
    (contDiff_stdStep (n := ⊤)).comp contDiff_fst
  unfold turn stdDepth stdOffset
  fun_prop

/-- The curves of the strip end at positive distances from its axis. -/
theorem radius_pos {c s : ℝ} (hc : c ^ 2 = 1) (hs : s ∈ Icc 0 1) : 0 < 1 / 2 - c * stdOffset s := by
  have h := abs_le_of_sq_le_sq' (a := c) (b := 1) (by linarith) zero_le_one
  rw [stdOffset]
  nlinarith [hs.1, hs.2, h.1, h.2]

/-- The strip of half turns is immersed. -/
theorem injective_fderiv_turn {c : ℝ} (hc : c ^ 2 = 1) {s : ℝ} (hs : s ∈ Icc 0 1) (t : ℝ) :
    Function.Injective (fderiv ℝ (turn c) (t, s)) := by
  have hr := radius_pos hc hs
  set r := 1 / 2 - c * stdOffset s
  have hθ : HasDerivAt (fun t => π * stdStep t) (π * stdSlope t) t :=
    (hasDerivAt_stdStep t).const_mul π
  have ha : HasDerivAt (fun t' => turn c (t', s))
      (r * (sin (π * stdStep t) * (π * stdSlope t)), 0,
        c * ((1 - 2 * stdStep t + stdSlope t * (1 - 2 * t)) +
          r / 2 * (cos (π * stdStep t) * (π * stdSlope t)))) t := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk (hasDerivAt_const t 0) ?_)
    · exact ((hθ.cos.const_mul r).const_sub (1 / 2)).congr_deriv (by ring)
    · exact (((hasDerivAt_stdDepth t).add (hθ.sin.const_mul (r / 2))).const_mul c).const_add _
  have hρ : HasDerivAt (fun s : ℝ => 1 / 2 - c * stdOffset s) (-(c / 2)) s :=
    (((((hasDerivAt_id s).sub_const (1 / 2)).div_const 2).const_mul c).const_sub
      (1 / 2)).congr_deriv (by ring)
  have hb : HasDerivAt (fun s' => turn c (t, s'))
      (c / 2 * cos (π * stdStep t), 0, c * (-(c / 2) / 2 * sin (π * stdStep t))) s := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk (hasDerivAt_const s 0) ?_)
    · exact ((hρ.mul_const (cos (π * stdStep t))).const_sub (1 / 2)).congr_deriv (by ring)
    · exact ((((hρ.div_const 2).mul_const (sin (π * stdStep t))).const_add
        (stdDepth t)).const_mul c).const_add _
  refine injective_fderiv_of_partial ((contDiff_turn c).differentiable (by simp) _) ha hb
    fun u v huv => ?_
  have e₁ := congrArg Prod.fst huv
  have e₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) huv
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e₁ e₂
  have hcs := sin_sq_add_cos_sq (π * stdStep t)
  have hi := halfTurn_transverse hr t
  have hu : u * (π * stdSlope t * r / 2 + (1 - 2 * stdStep t + stdSlope t * (1 - 2 * t)) *
      cos (π * stdStep t)) = 0 := by
    linear_combination (sin (π * stdStep t) / 2) * e₁ + c * cos (π * stdStep t) * e₂ -
      (u * cos (π * stdStep t) * ((1 - 2 * stdStep t + stdSlope t * (1 - 2 * t)) +
        r / 2 * cos (π * stdStep t) * π * stdSlope t) -
          c / 4 * v * sin (π * stdStep t) * cos (π * stdStep t)) * hc -
      (u * π * stdSlope t * r / 2) * hcs
  obtain rfl : u = 0 := (mul_eq_zero.1 hu).resolve_right hi.ne'
  refine ⟨rfl, ?_⟩
  linear_combination (2 * c * cos (π * stdStep t)) * e₁ - 4 * sin (π * stdStep t) * e₂ -
    v * (sin (π * stdStep t) ^ 2 + cos (π * stdStep t) ^ 2) * hc - v * hcs

/-- The strip of half turns does not meet itself. -/
theorem turn_injective {c : ℝ} (hc : c ^ 2 = 1) {t s t' s' : ℝ} (hs : s ∈ Icc 0 1)
    (hs' : s' ∈ Icc 0 1) (e : turn c (t, s) = turn c (t', s')) : t = t' ∧ s = s' := by
  have hc₀ : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  simp only [turn] at e₁ e₂
  obtain ⟨hr, ht⟩ := halfTurn_injective (radius_pos hc hs) (radius_pos hc hs')
    (Prod.ext (sub_right_injective e₁) (mul_left_cancel₀ hc₀ (add_left_cancel e₂)))
  have := mul_left_cancel₀ hc₀ (sub_right_injective hr)
  rw [stdOffset, stdOffset] at this
  exact ⟨ht, by linarith⟩

/-- Away from its ends the strip of half turns is far from both levels. -/
theorem turn_mem {c : ℝ} (hc : c = 1 ∨ c = -1) {t s : ℝ} (hs : s ∈ Icc 0 1) (h : 1 / 8 ≤ t)
    (h' : t ≤ 7 / 8) : (turn c (t, s)).2.2 ∈ Icc (1 / 8) (7 / 8) := by
  have hd := (le_min h (by linarith)).trans (min_le_stdDepth t)
  have hd' := stdDepth_le_half t
  have h₀ : 0 ≤ sin (π * stdStep t) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le (stdStep_nonneg t)) (by nlinarith [pi_pos, stdStep_le_one t])
  have h₁ := sin_le_one (π * stdStep t)
  rcases hc with rfl | rfl <;> simp only [turn, stdOffset] <;>
    constructor <;> nlinarith [hs.1, hs.2]

/-- Near an end a strip of half turns is straight. -/
theorem turn_end {c : ℝ} {t s : I} (e : Bool) (h : |(t : ℝ) - (if e then 1 else 0)| < 1 / 8) :
    turn c (t, s) = ((if e then 1 else 0) + (if e then -1 else 1) * c * stdOffset s, 0,
      (1 - c) / 2 + c * |(t : ℝ) - (if e then 1 else 0)|) := by
  cases e
  · simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg t.2.1] at h ⊢
    simp only [turn, stdDepth, stdStep_of_le (show (t : ℝ) ≤ 1 / 4 by linarith), mul_zero, cos_zero,
      sin_zero, zero_mul, add_zero, mul_one]
    exact Prod.ext (by ring) rfl
  · simp only [if_true, abs_of_nonpos (sub_nonpos.2 t.2.2)] at h ⊢
    simp only [turn, stdDepth, stdStep_of_ge (show 3 / 4 ≤ (t : ℝ) by linarith), mul_one, cos_pi,
      sin_pi, mul_zero, add_zero]
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))

/-- The standard cup ends in the slots `0` and `1` of the upper level. -/
theorem stdCupPoint_end {t s : I} (e : Bool) (h : |(t : ℝ) - (if e then 1 else 0)| < 1 / 8) :
    stdCupPoint (t, s) =
      ribbonEnd (if e then 1 else 0) e (1 - |(t : ℝ) - (if e then 1 else 0)|) s := by
  rw [← turn_neg_one, turn_end e h, ribbonEnd, stdOffset]
  cases e <;> refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp <;> ring

/-- The standard cap ends in the slots `0` and `1` of the lower level. -/
theorem stdCapPoint_end {t s : I} (e : Bool) (h : |(t : ℝ) - (if e then 1 else 0)| < 1 / 8) :
    stdCapPoint (t, s) =
      ribbonEnd (if e then 1 else 0) (!e) |(t : ℝ) - (if e then 1 else 0)| s := by
  rw [← turn_one, turn_end e h, ribbonEnd, stdOffset]
  cases e <;> refine Prod.ext ?_ (Prod.ext rfl ?_) <;> (simp; try ring)

variable {Lab : Type w}

/-- **The standard cup exists**, from no end to a downward and an upward one. -/
theorem exists_isStdCup (a : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [] ∧ T.target = [(a, false), (a, true)] ∧ T.IsStdCup := by
  let slot : Fin 1 × Bool ≃ Fin 0 ⊕ Fin 2 :=
    (Equiv.uniqueProd Bool (Fin 1)).trans
      (finTwoEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin 2)).symm)
  refine ⟨ofBands [] [(a, false), (a, true)] (n := 1) (fun _ => turn (-1))
    (fun _ => contDiff_turn _)
    (fun _ t s => injective_fderiv_turn (by norm_num) s.2 t)
    (fun b b' t s t' s' e => ?_) (fun _ => a) slot (fun b e => by cases e <;> rfl)
    (fun b e t s h => ?_)
    (fun _ t s h h' => turn_mem (Or.inr rfl) s.2 h h'), rfl, rfl, rfl, rfl,
    fun _ p => turn_neg_one p.1 p.2⟩
  · have h := turn_injective (by norm_num) s.2 s'.2 e
    exact ⟨Subsingleton.elim _ _, Subtype.ext h.1, Subtype.ext h.2⟩
  · have h' := (turn_neg_one t s).trans (stdCupPoint_end e h)
    cases e <;> exact h'

/-- **The standard cap exists**, from an upward and a downward end to none. -/
theorem exists_isStdCap (a : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [(a, true), (a, false)] ∧ T.target = [] ∧ T.IsStdCap := by
  let slot : Fin 1 × Bool ≃ Fin 2 ⊕ Fin 0 :=
    (Equiv.uniqueProd Bool (Fin 1)).trans
      (finTwoEquiv.symm.trans (Equiv.sumEmpty (Fin 2) (Fin 0)).symm)
  refine ⟨ofBands [(a, true), (a, false)] [] (n := 1) (fun _ => turn 1)
    (fun _ => contDiff_turn _)
    (fun _ t s => injective_fderiv_turn (by norm_num) s.2 t)
    (fun b b' t s t' s' e => ?_) (fun _ => a) slot (fun b e => by cases e <;> rfl)
    (fun b e t s h => ?_)
    (fun _ t s h h' => turn_mem (Or.inl rfl) s.2 h h'), rfl, rfl, rfl, rfl,
    fun _ p => turn_one p.1 p.2⟩
  · have h := turn_injective (by norm_num) s.2 s'.2 e
    exact ⟨Subsingleton.elim _ _, Subtype.ext h.1, Subtype.ext h.2⟩
  · have h' := (turn_one t s).trans (stdCapPoint_end e h)
    cases e <;> exact h'

end RibbonTangle

end
