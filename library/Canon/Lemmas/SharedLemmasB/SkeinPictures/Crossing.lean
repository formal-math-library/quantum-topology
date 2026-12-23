/-
The standard crossing moved onto the crossing ribbons.
-/
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Moves
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The crossing of the smooth pictures and the crossing ribbons

The crossing of the smooth skein triples has its bands at the heights `± hill`, the crossing
ribbons have them at the heights `± (1 - |x|) / 2`.  A vertical move inside the standard ball takes
the ones to the others; the second heights are read in the chart
`(x, y, z) ↦ (x + 2 y, 2 y - x, 2 z)` of the cube, where they are `± ridge`.

## Main results

* `SharedLemmasB.SkeinPictures.exists_crossing_move`: the vertical move.
-/

open Set Skein

noncomputable section

namespace SharedLemmasB.SkeinPictures

/-! ### The standard ball -/

/-- The standard ball is compact. -/
theorem isCompact_ball : IsCompact standardBall := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : standardBall = ⋂ k, {p : EuclideanSpace ℝ (Fin 3) | |p k| ≤ 3} := by
      ext p
      simp [standardBall]
    rw [e]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 6)).subset
      fun p hp => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_three]
    have h := fun k => sq_le_sq' (by linarith [(abs_le.1 (hp k)).1]) (abs_le.1 (hp k)).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1, h 2]

/-- A point whose coordinates have absolute value less than `3` is in the interior. -/
theorem mem_interior_ball {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| < 3) (h1 : |p 1| < 3)
    (h2 : |p 2| < 3) : p ∈ interior standardBall := by
  refine mem_interior.2 ⟨⋂ k, {p : EuclideanSpace ℝ (Fin 3) | |p k| < 3}, fun q hq k =>
    (mem_iInter.1 hq k).le, isOpen_iInter_of_finite fun k =>
      isOpen_lt (by fun_prop) continuous_const, mem_iInter.2 fun k => ?_⟩
  fin_cases k
  exacts [h0, h1, h2]

/-! ### The heights -/

/-- The heights of the crossing ribbons in the chart of the cube. -/
def ridge (q : ℝ) : ℝ := max 0 (1 - |q| / 2)

/-- The hill is at least `1 / 2` on the interval `[-1 / 2, 1 / 2]`. -/
theorem half_le_hill {x : ℝ} (h : |x| ≤ 1 / 2) : 1 / 2 ≤ hill x := by
  have hx : x * x ≤ 1 / 4 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg x]
  set y := 1 - x * x with hy
  rcases le_or_gt 1 y with h1 | h1
  · rw [hill, ← hy, Real.smoothTransition.one_of_one_le h1]
    norm_num
  · have hle : expNegInvGlue (1 - y) ≤ expNegInvGlue y := by
      rw [expNegInvGlue, expNegInvGlue, if_neg (by linarith), if_neg (by linarith)]
      refine Real.exp_le_exp.2 (neg_le_neg (inv_anti₀ (by linarith) (by linarith)))
    rw [hill, ← hy, Real.smoothTransition, le_div_iff₀ (Real.smoothTransition.pos_denom y)]
    linarith

/-- The tent of width `1`. -/
def tent (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem tent_mem (x : ℝ) : tent x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg x])⟩

/-- The tent does not change faster than its argument. -/
theorem abs_tent_sub_tent_le (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub x y

/-- The cut-off that is `1` on `[-1 / 4, 1 / 4]` and vanishes outside `[-1 / 2, 1 / 2]`. -/
def cut (v : ℝ) : ℝ := max 0 (min 1 (2 - 4 * |v|))

/-- The amount by which the upper band is moved upwards. -/
def lift (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cut (p 1) * (ridge (p 1 - p 0) - hill (p 0)) * tent (p 2 - hill (p 0))

/-- The vertical unit vector. -/
def up : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

theorem continuous_lift : Continuous lift := by
  have hh : Continuous hill := contDiff_hill.continuous
  unfold lift cut ridge tent
  fun_prop

/-- The factor of the tent has absolute value less than `1`. -/
theorem abs_cut_mul_lt (u v : ℝ) : |cut v * (ridge (v - u) - hill u)| < 1 := by
  have h0 := hill_nonneg u
  have h1 := hill_le_one u
  have hc0 : 0 ≤ cut v := le_max_left _ _
  have hc1 : cut v ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hr0 : 0 ≤ ridge (v - u) := le_max_left _ _
  have hr1 : ridge (v - u) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (v - u)])
  rcases le_or_gt (1 / 2) |v| with hv | hv
  · rw [show cut v = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul,
      abs_zero]
    exact one_pos
  have hlt : |ridge (v - u) - hill u| < 1 := by
    rw [abs_lt]
    constructor
    · by_contra h
      have hr : ridge (v - u) = 0 := by linarith
      have hq : 2 ≤ |v - u| := by
        have := (le_max_right 0 (1 - |v - u| / 2)).trans_eq hr
        linarith
      have hu : 1 ≤ |u| := by linarith [abs_sub v u]
      rw [hill_of_one_le hu, hr] at h
      norm_num at h
    · by_contra h
      have hh : hill u = 0 := by linarith
      have hr : ridge (v - u) = 1 := by linarith
      have hq : |v - u| = 0 := by
        refine le_antisymm ?_ (abs_nonneg _)
        rcases max_eq_iff.1 hr with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
      rw [← sub_eq_zero.1 (abs_eq_zero.1 hq)] at hh
      linarith [half_le_hill hv.le]
  rw [abs_mul, abs_of_nonneg hc0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans_lt hlt

/-- Moving the upper band to its new height. -/
theorem isMoveIn_lift : IsMoveIn standardBall fun p => p + lift p • up := by
  refine isMoveIn_push isCompact_ball continuous_lift (fun p hp => ?_) fun p t ht => ?_
  · by_contra h
    have hne := mul_ne_zero_iff.1 h
    have hne' := mul_ne_zero_iff.1 hne.1
    have h1 : |p 1| < 1 / 2 := by
      by_contra hv
      exact hne'.1 (max_eq_left ((min_le_right _ _).trans (by linarith)))
    have h2 : |p 2 - hill (p 0)| < 1 := by
      by_contra hv
      exact hne.2 (max_eq_left (by linarith))
    have h0 : |p 0| < 3 := by
      by_contra hu
      refine hne'.2 ?_
      rw [hill_of_one_le (by linarith), sub_zero]
      exact max_eq_left (by linarith [abs_sub_abs_le_abs_sub (p 0) (p 1), abs_sub_comm (p 0) (p 1)])
    refine hp (mem_interior_ball h0 (by linarith) ?_)
    have := abs_lt.1 h2
    exact abs_lt.2 ⟨by linarith [hill_nonneg (p 0)], by linarith [hill_le_one (p 0)]⟩
  · have e0 : (p + t • up) 0 = p 0 := by simp [up]
    have e1 : (p + t • up) 1 = p 1 := by simp [up]
    have e2 : (p + t • up) 2 = p 2 + t := by simp [up]
    simp only [lift, e0, e1, e2]
    have h := abs_cut_mul_lt (p 0) (p 1)
    have hT := abs_tent_sub_tent_le (p 2 + t - hill (p 0)) (p 2 - hill (p 0))
    rw [show p 2 + t - hill (p 0) - (p 2 - hill (p 0)) = t by ring, abs_of_pos ht] at hT
    have h3 := (mul_le_mul_of_nonneg_left hT (abs_nonneg _)).trans_lt (mul_lt_of_lt_one_left ht h)
    rw [← abs_mul] at h3
    linarith [(abs_lt.1 h3).1]

/-- The amount on the upper band. -/
theorem lift_of_over {p : EuclideanSpace ℝ (Fin 3)} (h1 : |p 1| ≤ 1 / 4)
    (h2 : p 2 = hill (p 0)) : lift p = ridge (p 1 - p 0) - hill (p 0) := by
  rw [lift, h2, sub_self, show cut (p 1) = 1 by
    rw [cut, min_eq_left (by linarith), max_eq_right zero_le_one], show tent 0 = 1 by simp [tent],
    one_mul, mul_one]

/-- Low points over the first strip are not moved. -/
theorem lift_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| ≤ 1 / 4)
    (h2 : |p 1| < 1 / 2 → p 2 ≤ -(1 / 2)) : lift p = 0 := by
  rw [lift]
  rcases le_or_gt (1 / 2) |p 1| with h | h
  · rw [show cut (p 1) = 0 from max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul,
      zero_mul]
  · have hh := half_le_hill (h0.trans (by norm_num))
    rw [show tent (p 2 - hill (p 0)) = 0 from
      max_eq_left (by linarith [neg_le_abs (p 2 - hill (p 0)), h2 h]), mul_zero]

/-! ### The symmetries of the pictures -/

/-- Exchanging the first two axes and reversing the third. -/
def swap : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 1, p 0, -p 2]
  invFun p := !₂[p 1, p 0, -p 2]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv p := by ext k; fin_cases k <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem swap_apply (p : EuclideanSpace ℝ (Fin 3)) : swap p = !₂[p 1, p 0, -p 2] := rfl

@[simp] theorem swap_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    swap.symm p = !₂[p 1, p 0, -p 2] := rfl

theorem swap_preimage_ball : swap ⁻¹' standardBall = standardBall := by
  ext p
  simp [standardBall, Fin.forall_fin_succ]
  exact and_left_comm

/-- The half turn about the vertical axis. -/
def turn : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[-p 0, -p 1, p 2]
  invFun p := !₂[-p 0, -p 1, p 2]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv p := by ext k; fin_cases k <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem turn_apply (p : EuclideanSpace ℝ (Fin 3)) : turn p = !₂[-p 0, -p 1, p 2] := rfl

@[simp] theorem turn_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    turn.symm p = !₂[-p 0, -p 1, p 2] := rfl

theorem turn_preimage_ball : turn ⁻¹' standardBall = standardBall := by
  ext p
  simp [standardBall, Fin.forall_fin_succ]

theorem turn_turn (p : EuclideanSpace ℝ (Fin 3)) : turn (turn p) = p := turn.left_inv p

theorem swap_swap (p : EuclideanSpace ℝ (Fin 3)) : swap (swap p) = p := swap.left_inv p

theorem swap_add (p : EuclideanSpace ℝ (Fin 3)) : (swap p) 0 + (swap p) 1 = p 0 + p 1 :=
  add_comm _ _

theorem swap_sub (p : EuclideanSpace ℝ (Fin 3)) : (swap p) 1 - (swap p) 0 = -(p 1 - p 0) :=
  (neg_sub _ _).symm

theorem turn_add (p : EuclideanSpace ℝ (Fin 3)) : (turn p) 0 + (turn p) 1 = -(p 0 + p 1) := by
  simp
  ring

theorem turn_sub (p : EuclideanSpace ℝ (Fin 3)) : (turn p) 1 - (turn p) 0 = -(p 1 - p 0) := by
  simp
  ring

/-- **The vertical move of the crossing**: it takes the two bands to the heights `± ridge`. -/
theorem exists_crossing_move : ∃ f, IsMoveIn standardBall f ∧
    (∀ p, |p 1| ≤ 1 / 4 → p 2 = hill (p 0) → f p = !₂[p 0, p 1, ridge (p 1 - p 0)]) ∧
    ∀ p, |p 0| ≤ 1 / 4 → p 2 = -hill (p 1) → f p = !₂[p 0, p 1, -ridge (p 1 - p 0)] := by
  have hG : ∀ p : EuclideanSpace ℝ (Fin 3), p + lift p • up = !₂[p 0, p 1, p 2 + lift p] := by
    intro p
    ext k
    fin_cases k <;> simp [up]
  have hover : ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ 1 / 4 → p 2 = hill (p 0) →
      p + lift p • up = !₂[p 0, p 1, ridge (p 1 - p 0)] := fun p h1 h2 => by
    rw [hG, lift_of_over h1 h2, h2, add_sub_cancel]
  have hfix : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| ≤ 1 / 4 →
      (|p 1| < 1 / 2 → p 2 ≤ -(1 / 2)) → p + lift p • up = p := fun p h0 h2 => by
    rw [lift_eq_zero h0 h2, zero_smul, add_zero]
  refine ⟨_, (isMoveIn_lift.conj swap swap_preimage_ball).comp isMoveIn_lift, fun p h1 h2 => ?_,
    fun p h0 h2 => ?_⟩
  · rw [Function.comp_apply, hover p h1 h2, hfix _ (by simpa using h1) fun h => ?_]
    · rw [swap.symm_apply_apply]
    · simp only [swap_apply, PiLp.toLp_apply, Matrix.cons_val] at h ⊢
      refine neg_le_neg ((?_ : (1 : ℝ) / 2 ≤ _).trans (le_max_right _ _))
      linarith [abs_sub (p 1) (p 0)]
  · rw [Function.comp_apply, hfix p h0 fun h => ?_, hover _ (by simpa using h0) (by simp [h2])]
    · ext k
      fin_cases k <;> simp [ridge, abs_sub_comm (p 0)]
    · rw [h2]
      exact neg_le_neg (half_le_hill h.le)

end SharedLemmasB.SkeinPictures

end
