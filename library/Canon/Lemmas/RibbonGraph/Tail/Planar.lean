/-
Plane curves for cutting a coupon out of a ribbon diagram: turns and shifts.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# Plane curves for cutting a coupon

When a coupon is cut out of a ribbon diagram, the ribbons attached to it are continued across
the square of the coupon and down a band that hangs from its bottom base. In the coordinates of
the square the continuations are the curves of this file.

* `RibbonGraphB.turnCurve d x p h`: up the column `x`, a turn below the height `h`, and down the
  column `p`. It continues a ribbon attached to the bottom base.
* `RibbonGraphB.shiftCurve x p`: down from the height `1`, with a shift from the column `x` to
  the column `p` between the heights `2 / 3` and `1 / 3`. It continues a ribbon attached to the
  top base.

The curves are injective with nowhere vanishing velocity. Turns are nested, and shifts with the
same order at both ends are disjoint from each other and from the turns on their left.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-! ### Turns -/

/-- The turn: the plane curve that runs up the column `x` at unit speed, turns between the
heights `h - d` and `h`, and runs down the column `p`. At the time `τ ≤ h - d` it is at the
point `(x, τ)`, and at the time `τ ≥ h + d` at the point `(p, 2 * h - τ)`. -/
def turnCurve (d x p h τ : ℝ) : ℝ × ℝ :=
  (x + (p - x) * smoothStep (-d) d (τ - h),
    h - (τ - h) * (2 * smoothStep (-d) d (τ - h) - 1))

variable {d x p h τ : ℝ}

theorem turnCurve_of_le (hd : 0 < d) (hτ : τ ≤ h - d) : turnCurve d x p h τ = (x, τ) := by
  have h0 : smoothStep (-d) d (τ - h) = 0 := smoothStep_of_le (by linarith) (by linarith)
  simp only [turnCurve, h0]
  ext
  · simp
  · simp

theorem turnCurve_of_ge (hd : 0 < d) (hτ : h + d ≤ τ) :
    turnCurve d x p h τ = (p, 2 * h - τ) := by
  have h1 : smoothStep (-d) d (τ - h) = 1 := smoothStep_of_ge (by linarith) (by linarith)
  simp only [turnCurve, h1]
  ext
  · simp
  · simp only
    ring

/-- The step of a turn is below `1 / 2` before the middle of the turn. -/
theorem smoothStep_lt_half_of_neg (hd : 0 < d) {θ : ℝ} (hθ : θ < 0) :
    smoothStep (-d) d θ < 1 / 2 := by
  have hab : -d < d := by linarith
  have hmid : smoothStep (-d) d 0 = 1 / 2 := by
    have := smoothStep_midpoint hab
    simpa using this
  rcases le_or_gt θ (-d) with h1 | h1
  · rw [smoothStep_of_le hab h1]
    norm_num
  · rw [← hmid]
    exact strictMonoOn_smoothStep hab ⟨h1.le, by linarith⟩ ⟨by linarith, hd.le⟩ hθ

/-- The step of a turn is above `1 / 2` after the middle of the turn. -/
theorem half_lt_smoothStep_of_pos (hd : 0 < d) {θ : ℝ} (hθ : 0 < θ) :
    1 / 2 < smoothStep (-d) d θ := by
  have hab : -d < d := by linarith
  have hmid : smoothStep (-d) d 0 = 1 / 2 := by
    have := smoothStep_midpoint hab
    simpa using this
  rcases le_or_gt d θ with h1 | h1
  · rw [smoothStep_of_ge hab h1]
    norm_num
  · rw [← hmid]
    exact strictMonoOn_smoothStep hab ⟨by linarith, hd.le⟩ ⟨by linarith, h1.le⟩ hθ

/-- The drop below the top of a turn is not negative and at most the time from the middle. -/
theorem turn_drop_mem (hd : 0 < d) (θ : ℝ) :
    0 ≤ θ * (2 * smoothStep (-d) d θ - 1) ∧ θ * (2 * smoothStep (-d) d θ - 1) ≤ |θ| := by
  have h0 := smoothStep_nonneg (-d) d θ
  have h1 := smoothStep_le_one (-d) d θ
  rcases lt_trichotomy θ 0 with hθ | hθ | hθ
  · have h2 := smoothStep_lt_half_of_neg hd hθ
    rw [abs_of_neg hθ]
    constructor <;> nlinarith
  · subst hθ
    simp
  · have h2 := half_lt_smoothStep_of_pos hd hθ
    rw [abs_of_pos hθ]
    constructor <;> nlinarith

theorem turnCurve_snd_le (hd : 0 < d) : (turnCurve d x p h τ).2 ≤ h := by
  have := (turn_drop_mem hd (τ - h)).1
  simp only [turnCurve]
  linarith

theorem le_turnCurve_snd (hd : 0 < d) : h - |τ - h| ≤ (turnCurve d x p h τ).2 := by
  have := (turn_drop_mem hd (τ - h)).2
  simp only [turnCurve]
  linarith

theorem turnCurve_fst_mem (hxp : x ≤ p) :
    x ≤ (turnCurve d x p h τ).1 ∧ (turnCurve d x p h τ).1 ≤ p := by
  have h0 := smoothStep_nonneg (-d) d (τ - h)
  have h1 := smoothStep_le_one (-d) d (τ - h)
  simp only [turnCurve]
  constructor <;> nlinarith

/-- Below the height `h - d` a turn is on one of its two columns. -/
theorem turnCurve_of_snd_le (hd : 0 < d) (hs : (turnCurve d x p h τ).2 ≤ h - d) :
    τ ≤ h - d ∨ h + d ≤ τ := by
  by_contra hc
  push Not at hc
  have h1 := le_turnCurve_snd (x := x) (p := p) (h := h) (τ := τ) hd
  have h2 : |τ - h| < d := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

theorem contDiff_turnCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d h : ℝ)
    {x p τ : E → ℝ} (hx : ContDiff ℝ ∞ x) (hp : ContDiff ℝ ∞ p) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun e => turnCurve d (x e) (p e) h (τ e) := by
  have hs : ContDiff ℝ ∞ fun e => smoothStep (-d) d (τ e - h) :=
    (contDiff_smoothStep (-d) d).comp (hτ.sub contDiff_const)
  exact (hx.add ((hp.sub hx).mul hs)).prodMk
    (contDiff_const.sub ((hτ.sub contDiff_const).mul ((contDiff_const.mul hs).sub contDiff_const)))

/-- The velocity of a turn. -/
theorem hasDerivAt_turnCurve (d x p h τ : ℝ) :
    HasDerivAt (turnCurve d x p h)
      ((p - x) * deriv (smoothStep (-d) d) (τ - h),
        -((2 * smoothStep (-d) d (τ - h) - 1) +
          (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h)))) τ := by
  have hs : HasDerivAt (fun τ : ℝ => smoothStep (-d) d (τ - h))
      (deriv (smoothStep (-d) d) (τ - h)) τ := by
    have h1 : HasDerivAt (smoothStep (-d) d) (deriv (smoothStep (-d) d) (τ - h)) (τ - h) :=
      ((contDiff_smoothStep (-d) d).differentiable (by simp) (τ - h)).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => τ - h) 1 τ := (hasDerivAt_id τ).sub_const h
    have h3 := h1.comp τ h2
    rw [mul_one] at h3
    exact h3
  have hθ : HasDerivAt (fun τ : ℝ => τ - h) 1 τ := (hasDerivAt_id τ).sub_const h
  have h1 : HasDerivAt (fun τ : ℝ => x + (p - x) * smoothStep (-d) d (τ - h))
      ((p - x) * deriv (smoothStep (-d) d) (τ - h)) τ := (hs.const_mul (p - x)).const_add x
  have h2 : HasDerivAt (fun τ : ℝ => h - (τ - h) * (2 * smoothStep (-d) d (τ - h) - 1))
      (-((2 * smoothStep (-d) d (τ - h) - 1) +
        (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h)))) τ := by
    have h3 : HasDerivAt (fun τ : ℝ => (τ - h) * (2 * smoothStep (-d) d (τ - h) - 1))
        (1 * (2 * smoothStep (-d) d (τ - h) - 1) +
          (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h))) τ :=
      hθ.mul ((hs.const_mul 2).sub_const 1)
    exact (h3.const_sub h).congr_deriv (by ring)
  exact h1.prodMk h2

/-- The velocity of a turn does not vanish. -/
theorem deriv_turnCurve_ne_zero (hd : 0 < d) (hxp : x < p) (h τ : ℝ) :
    deriv (turnCurve d x p h) τ ≠ 0 := by
  have hab : -d < d := by linarith
  rw [(hasDerivAt_turnCurve d x p h τ).deriv]
  have hs' := deriv_smoothStep_nonneg hab (τ - h)
  intro hc
  have hc1 := congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc
  simp only [Prod.fst_zero, Prod.snd_zero] at hc1 hc2
  rcases lt_trichotomy (τ - h) 0 with hθ | hθ | hθ
  · have := smoothStep_lt_half_of_neg hd hθ
    nlinarith
  · rw [hθ] at hc1
    have h0 : (0 : ℝ) = (-d + d) / 2 := by ring
    have := deriv_smoothStep_midpoint_pos hab
    rw [← h0] at this
    have h5 : 0 < (p - x) * deriv (smoothStep (-d) d) 0 := mul_pos (by linarith) this
    linarith
  · have := half_lt_smoothStep_of_pos hd hθ
    nlinarith

/-- The height of a turn increases before its middle. -/
theorem turnCurve_snd_lt_of_le (hd : 0 < d) {τ τ' : ℝ} (h1 : τ < τ') (h2 : τ' ≤ h) :
    (turnCurve d x p h τ).2 < (turnCurve d x p h τ').2 := by
  have hab : -d < d := by linarith
  have hm := monotone_smoothStep hab (show τ - h ≤ τ' - h by linarith)
  have hs := smoothStep_lt_half_of_neg hd (show τ - h < 0 by linarith)
  have hs' : smoothStep (-d) d (τ' - h) ≤ 1 / 2 := by
    rcases h2.eq_or_lt with h3 | h3
    · have := smoothStep_midpoint hab
      rw [h3, sub_self]
      simpa using this.le
    · exact (smoothStep_lt_half_of_neg hd (by linarith)).le
  have h0 := smoothStep_nonneg (-d) d (τ - h)
  simp only [turnCurve]
  nlinarith

/-- The height of a turn decreases after its middle. -/
theorem turnCurve_snd_lt_of_ge (hd : 0 < d) {τ τ' : ℝ} (h1 : τ < τ') (h2 : h ≤ τ) :
    (turnCurve d x p h τ').2 < (turnCurve d x p h τ).2 := by
  have hab : -d < d := by linarith
  have hm := monotone_smoothStep hab (show τ - h ≤ τ' - h by linarith)
  have hs := half_lt_smoothStep_of_pos hd (show 0 < τ' - h by linarith)
  have hs' : 1 / 2 ≤ smoothStep (-d) d (τ - h) := by
    rcases h2.eq_or_lt with h3 | h3
    · have := smoothStep_midpoint hab
      rw [← h3, sub_self]
      simpa using this.ge
    · exact (half_lt_smoothStep_of_pos hd (by linarith)).le
  have h0 := smoothStep_le_one (-d) d (τ' - h)
  simp only [turnCurve]
  nlinarith

/-- A turn is injective. -/
theorem turnCurve_injective (hd : 0 < d) (hxp : x < p) (h : ℝ) :
    Function.Injective (turnCurve d x p h) := by
  have key : ∀ τ τ' : ℝ, τ < τ' → turnCurve d x p h τ ≠ turnCurve d x p h τ' := by
    intro τ τ' hlt he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    rcases le_or_gt τ' h with h1 | h1
    · exact absurd e2 (turnCurve_snd_lt_of_le hd hlt h1).ne
    · rcases le_or_gt h τ with h2 | h2
      · exact absurd e2 (turnCurve_snd_lt_of_ge hd hlt h2).ne'
      · have hs := smoothStep_lt_half_of_neg hd (show τ - h < 0 by linarith)
        have hs' := half_lt_smoothStep_of_pos hd (show 0 < τ' - h by linarith)
        simp only [turnCurve] at e1
        nlinarith
  intro τ τ' he
  rcases lt_trichotomy τ τ' with h1 | h1 | h1
  · exact absurd he (key τ τ' h1)
  · exact h1
  · exact absurd he.symm (key τ' τ h1)

/-- Nested turns are disjoint: a turn does not meet a turn between its columns whose top is
lower by `d` at least. -/
theorem turnCurve_ne_turnCurve (hd : 0 < d) {x' p' h' τ' : ℝ} (hx : x < x') (hxp : x' ≤ p')
    (hp : p' < p) (hh : h' + d ≤ h) : turnCurve d x p h τ ≠ turnCurve d x' p' h' τ' := by
  intro he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  have h1 := turnCurve_snd_le (x := x') (p := p') (h := h') (τ := τ') hd
  have h2 := turnCurve_fst_mem (d := d) (h := h') (τ := τ') hxp
  rcases turnCurve_of_snd_le (x := x) (p := p) hd (show (turnCurve d x p h τ).2 ≤ h - d by
    rw [e2]; linarith) with h3 | h3
  · rw [turnCurve_of_le hd h3] at e1
    simp only at e1
    linarith [h2.1]
  · rw [turnCurve_of_ge hd h3] at e1
    simp only at e1
    linarith [h2.2]

/-! ### Shifts -/

/-- The shift: the plane curve that runs down from the height `1` at unit speed, on the column
`x` above the height `2 / 3` and on the column `p` below the height `1 / 3`. At the time `τ` it
is at the height `1 - τ`. -/
def shiftCurve (x p τ : ℝ) : ℝ × ℝ :=
  (x + (p - x) * (1 - smoothStep (1 / 3) (2 / 3) (1 - τ)), 1 - τ)

theorem shiftCurve_snd (x p τ : ℝ) : (shiftCurve x p τ).2 = 1 - τ := rfl

theorem shiftCurve_of_le (hτ : τ ≤ 1 / 3) : shiftCurve x p τ = (x, 1 - τ) := by
  have h1 : smoothStep (1 / 3) (2 / 3) (1 - τ) = 1 :=
    smoothStep_of_ge (by norm_num) (by linarith)
  simp only [shiftCurve, h1]
  ext <;> simp

theorem shiftCurve_of_ge (hτ : 2 / 3 ≤ τ) : shiftCurve x p τ = (p, 1 - τ) := by
  have h0 : smoothStep (1 / 3) (2 / 3) (1 - τ) = 0 :=
    smoothStep_of_le (by norm_num) (by linarith)
  simp only [shiftCurve, h0]
  ext <;> simp

theorem shiftCurve_injective (x p : ℝ) : Function.Injective (shiftCurve x p) := by
  intro τ τ' he
  have := congrArg Prod.snd he
  simp only [shiftCurve_snd] at this
  linarith

theorem contDiff_shiftCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x p τ : E → ℝ} (hx : ContDiff ℝ ∞ x) (hp : ContDiff ℝ ∞ p) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun e => shiftCurve (x e) (p e) (τ e) := by
  have hs : ContDiff ℝ ∞ fun e => smoothStep (1 / 3) (2 / 3) (1 - τ e) :=
    (contDiff_smoothStep _ _).comp (contDiff_const.sub hτ)
  exact (hx.add ((hp.sub hx).mul (contDiff_const.sub hs))).prodMk (contDiff_const.sub hτ)

/-- The velocity of a shift does not vanish. -/
theorem deriv_shiftCurve_ne_zero (x p τ : ℝ) : deriv (shiftCurve x p) τ ≠ 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => x + (p - x) * (1 - smoothStep (1 / 3) (2 / 3) (1 - τ)))
      (deriv (fun τ : ℝ => x + (p - x) * (1 - smoothStep (1 / 3) (2 / 3) (1 - τ))) τ) τ := by
    have hc : ContDiff ℝ ∞ fun τ : ℝ => x + (p - x) * (1 - smoothStep (1 / 3) (2 / 3) (1 - τ)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.sub
        ((contDiff_smoothStep _ _).comp (contDiff_const.sub contDiff_id))))
    exact (hc.differentiable (by simp) τ).hasDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 1
  have h3 : HasDerivAt (shiftCurve x p) (_, (-1 : ℝ)) τ := h1.prodMk h2
  rw [h3.deriv]
  intro hc
  have := congrArg Prod.snd hc
  simp at this

/-- A shift stays between its two columns. -/
theorem shiftCurve_fst_mem_Ioo {a b : ℝ} (hx : x ∈ Ioo a b) (hp : p ∈ Ioo a b) :
    (shiftCurve x p τ).1 ∈ Ioo a b := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (1 - τ)
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (1 - τ)
  have e : (shiftCurve x p τ).1 = smoothStep (1 / 3) (2 / 3) (1 - τ) * x +
      (1 - smoothStep (1 / 3) (2 / 3) (1 - τ)) * p := by
    simp only [shiftCurve]
    ring
  rw [e]
  have := (convex_Ioo a b) hx hp h0 (sub_nonneg.2 h1) (by ring)
  simpa only [smul_eq_mul] using this

/-- Two shifts in the same order at both ends are disjoint. -/
theorem shiftCurve_ne_shiftCurve {x' p' τ' : ℝ} (hx : x < x') (hp : p < p') :
    shiftCurve x p τ ≠ shiftCurve x' p' τ' := by
  intro he
  have e2 := congrArg Prod.snd he
  simp only [shiftCurve_snd] at e2
  have hτ : τ = τ' := by linarith
  subst hτ
  have e1 := congrArg Prod.fst he
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (1 - τ)
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (1 - τ)
  simp only [shiftCurve] at e1
  rcases le_or_gt (smoothStep (1 / 3) (2 / 3) (1 - τ)) (1 / 2) with h2 | h2
  · nlinarith [mul_pos (show (0 : ℝ) < 1 - smoothStep (1 / 3) (2 / 3) (1 - τ) by linarith)
      (sub_pos.2 hp), mul_nonneg h0 (sub_pos.2 hx).le]
  · nlinarith [mul_pos (show (0 : ℝ) < smoothStep (1 / 3) (2 / 3) (1 - τ) by linarith)
      (sub_pos.2 hx), mul_nonneg (show (0 : ℝ) ≤ 1 - smoothStep (1 / 3) (2 / 3) (1 - τ) by linarith)
      (sub_pos.2 hp).le]

/-- A turn below the height `1 / 3` does not meet a shift that ends on a column on the right of
the turn. -/
theorem turnCurve_ne_shiftCurve (hd : 0 < d) {x' p' τ' : ℝ} (hxp : x ≤ p) (hp : p < p')
    (hh : h < 1 / 3) : turnCurve d x p h τ ≠ shiftCurve x' p' τ' := by
  intro he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  have h1 := turnCurve_snd_le (x := x) (p := p) (h := h) (τ := τ) hd
  have h2 := turnCurve_fst_mem (d := d) (h := h) (τ := τ) hxp
  rw [shiftCurve_snd] at e2
  rw [shiftCurve_of_ge (by linarith)] at e1
  simp only at e1
  linarith [h2.2]

end RibbonGraphB

end
