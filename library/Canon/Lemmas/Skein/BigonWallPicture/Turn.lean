/-
The two branches of a turn of a picture at a wall of the box, as curves over the height.
-/
import Canon.Lemmas.Skein.BigonWallPicture
import Canon.Lemmas.Skein.BigonBoxProfile
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The branches of a turn

The turn `Skein.Bigon.turn e₀ e₁ z₀ m` of a picture at a wall of the box is the curve
`τ ↦ Skein.Bigon.turnPt e₀ e₁ z₀ m τ`, whose height is `z₀ + m τ²`.  Over the height it is the
union of two branches, the points of the parameters `-√((z - z₀) / m)` and `√((z - z₀) / m)`:
`Skein.Bigon.turnBranch e₀ e₁ z₀ m b`.  The branches exist at the levels `z` with
`0 ≤ (z - z₀) / m`, they meet at the tip `z = z₀`, and beyond the feet, `1 ≤ (z - z₀) / m`, they
are the legs over `e₀` and `e₁`.  So a picture which is legs and a turn is, level by level,
finitely many curves over the height.

## Main statements

* `Skein.Bigon.mem_turn_iff_turnBranch`: a point of the turn is a point of a branch at its
  level.
* `Skein.Bigon.turnBranch_false_of_one_le`, `Skein.Bigon.turnBranch_true_of_one_le`: the branches
  beyond the feet are the two legs.
* `Skein.Bigon.mem_legs_union_turn_iff_of_one_le`, `Skein.Bigon.mem_legs_union_turn_iff_of_neg`:
  the picture of legs and a turn beyond the feet and beyond the tip.
* `Skein.Bigon.differentiableAt_turnBranch`: a branch is differentiable off the tip.
* `Skein.Bigon.turnBranch_fst_lt`, `Skein.Bigon.turnBranch_fst_mem_uIcc`: the first coordinates
  of the branches away from the faces of the box.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

variable {e₀ e₁ : ℝ × ℝ} {z₀ m z : ℝ}

/-! ### The turn and the two legs -/

/-- The height of the point of the parameter `τ` of a turn. -/
theorem turnPt_height (e₀ e₁ : ℝ × ℝ) (z₀ m τ : ℝ) :
    (turnPt e₀ e₁ z₀ m τ).2.2 = z₀ + m * τ ^ 2 :=
  rfl

/-- Up to the parameter `-1` a turn runs on the leg over its first point. -/
theorem turnPt_of_le_neg_one (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) {τ : ℝ} (h : τ ≤ -1) :
    turnPt e₀ e₁ z₀ m τ = legPt e₀ (z₀ + m * τ ^ 2) := by
  rw [turnPt, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]

/-- From the parameter `1` on a turn runs on the leg over its second point. -/
theorem turnPt_of_one_le (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) {τ : ℝ} (h : 1 ≤ τ) :
    turnPt e₀ e₁ z₀ m τ = legPt e₁ (z₀ + m * τ ^ 2) := by
  rw [turnPt, Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]

/-- The turn is a smooth curve. -/
theorem contDiff_turnPt (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) : ContDiff ℝ ∞ (turnPt e₀ e₁ z₀ m) := by
  have hs : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition ((τ + 1) / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hz : ContDiff ℝ ∞ fun τ : ℝ => z₀ + m * τ ^ 2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have h1 : ContDiff ℝ ∞ fun τ : ℝ =>
      boxSigmoid (e₀.1 + Real.smoothTransition ((τ + 1) / 2) * (e₁.1 - e₀.1)) :=
    contDiff_boxSigmoid.comp (contDiff_const.add (hs.mul contDiff_const))
  have h2 : ContDiff ℝ ∞ fun τ : ℝ =>
      boxSigmoid (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2)) :=
    contDiff_boxSigmoid.comp (contDiff_const.add (hs.mul contDiff_const))
  have h3 : ContDiff ℝ ∞ fun τ : ℝ =>
      boxTanh (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2)) :=
    contDiff_boxTanh.comp (contDiff_const.add (hs.mul contDiff_const))
  have hc : ContDiff ℝ ∞ fun τ : ℝ => boxCut (z₀ + m * τ ^ 2) := contDiff_boxCut.comp hz
  exact (((contDiff_const.sub hc).mul h1).add (hc.mul h2)).prodMk
    ((((contDiff_const.sub hc).mul h3).neg).prodMk hz)

/-! ### The branches -/

/-- The branch `b` of a turn as a curve over the height: the point of the turn of the parameter
`-√((z - z₀) / m)`, for the first branch (`b = false`), or `√((z - z₀) / m)`, for the second
one. -/
def turnBranch (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) (b : Bool) (z : ℝ) : ℝ × ℝ × ℝ :=
  turnPt e₀ e₁ z₀ m ((if b then 1 else -1) * Real.sqrt ((z - z₀) / m))

/-- The level of the point of a branch. -/
theorem turnBranch_level (b : Bool) (hm : m ≠ 0) (h : 0 ≤ (z - z₀) / m) :
    z₀ + m * ((if b then 1 else -1) * Real.sqrt ((z - z₀) / m)) ^ 2 = z := by
  have e : ((if b then (1 : ℝ) else -1) * Real.sqrt ((z - z₀) / m)) ^ 2 = (z - z₀) / m := by
    rw [mul_pow, Real.sq_sqrt h]
    cases b <;> simp
  rw [e, mul_div_cancel₀ _ hm]
  ring

/-- A branch of a turn is a curve over the height, at the levels of the turn. -/
theorem turnBranch_height (e₀ e₁ : ℝ × ℝ) (b : Bool) (hm : m ≠ 0) (h : 0 ≤ (z - z₀) / m) :
    (turnBranch e₀ e₁ z₀ m b z).2.2 = z :=
  turnBranch_level b hm h

/-- At the level of the tip the two branches are the tip. -/
theorem turnBranch_tip (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) (b : Bool) :
    turnBranch e₀ e₁ z₀ m b z₀ = turnPt e₀ e₁ z₀ m 0 := by
  rw [turnBranch, sub_self, zero_div, Real.sqrt_zero, mul_zero]

/-- A point of a branch is a point of the turn. -/
theorem turnBranch_mem_turn (e₀ e₁ : ℝ × ℝ) (z₀ m : ℝ) (b : Bool) (z : ℝ) :
    turnBranch e₀ e₁ z₀ m b z ∈ turn e₀ e₁ z₀ m :=
  mem_range_self _

/-- The points of a turn are the points of its two branches: a point `p` lies on the turn
exactly when its level is a level of the turn and `p` is the point of a branch at this level. -/
theorem mem_turn_iff_turnBranch (e₀ e₁ : ℝ × ℝ) (hm : m ≠ 0) {p : ℝ × ℝ × ℝ} :
    p ∈ turn e₀ e₁ z₀ m ↔
      0 ≤ (p.2.2 - z₀) / m ∧ ∃ b, p = turnBranch e₀ e₁ z₀ m b p.2.2 := by
  constructor
  · rintro ⟨τ, rfl⟩
    have hz : ((turnPt e₀ e₁ z₀ m τ).2.2 - z₀) / m = τ ^ 2 := by
      rw [turnPt_height, add_sub_cancel_left, mul_div_cancel_left₀ _ hm]
    refine ⟨by rw [hz]; positivity, decide (0 ≤ τ), ?_⟩
    rw [turnBranch, hz, Real.sqrt_sq_eq_abs]
    by_cases h : 0 ≤ τ
    · rw [decide_eq_true h, if_pos rfl, abs_of_nonneg h, one_mul]
    · rw [decide_eq_false h, if_neg Bool.false_ne_true, abs_of_neg (not_le.1 h), neg_one_mul,
        neg_neg]
  · rintro ⟨-, b, hb⟩
    rw [hb]
    exact turnBranch_mem_turn e₀ e₁ z₀ m b _

/-- Beyond the feet the first branch of a turn is the leg over its first point. -/
theorem turnBranch_false_of_one_le (e₀ e₁ : ℝ × ℝ) (hm : m ≠ 0) (h : 1 ≤ (z - z₀) / m) :
    turnBranch e₀ e₁ z₀ m false z = legPt e₀ z := by
  have h1 : (1 : ℝ) ≤ Real.sqrt ((z - z₀) / m) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h
  rw [turnBranch, turnPt_of_le_neg_one _ _ _ _ (by rw [if_neg Bool.false_ne_true]; linarith),
    turnBranch_level false hm (zero_le_one.trans h)]

/-- Beyond the feet the second branch of a turn is the leg over its second point. -/
theorem turnBranch_true_of_one_le (e₀ e₁ : ℝ × ℝ) (hm : m ≠ 0) (h : 1 ≤ (z - z₀) / m) :
    turnBranch e₀ e₁ z₀ m true z = legPt e₁ z := by
  have h1 : (1 : ℝ) ≤ Real.sqrt ((z - z₀) / m) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h
  rw [turnBranch, turnPt_of_one_le _ _ _ _ (by rw [if_pos rfl]; linarith),
    turnBranch_level true hm (zero_le_one.trans h)]

/-- Beyond the feet of the turn, the picture of legs and a turn between two more legs is the
picture of all the legs. -/
theorem mem_legs_union_turn_iff_of_one_le (E₀ E₁ : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) (hm : m ≠ 0)
    {p : ℝ × ℝ × ℝ} (h : 1 ≤ (p.2.2 - z₀) / m) :
    p ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m ↔ p ∈ legs (E₀ ++ e₀ :: e₁ :: E₁) := by
  constructor
  · rintro (⟨e, he, hp⟩ | hp)
    · refine ⟨e, ?_, hp⟩
      rcases List.mem_append.1 he with he | he
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    · obtain ⟨-, b, hb⟩ := (mem_turn_iff_turnBranch e₀ e₁ hm).1 hp
      cases b
      · rw [turnBranch_false_of_one_le e₀ e₁ hm h] at hb
        exact ⟨e₀, List.mem_append_right _ List.mem_cons_self, hb⟩
      · rw [turnBranch_true_of_one_le e₀ e₁ hm h] at hb
        exact ⟨e₁, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hb⟩
  · rintro ⟨e, he, hp⟩
    rcases List.mem_append.1 he with he | he
    · exact Or.inl ⟨e, List.mem_append_left _ he, hp⟩
    · rcases List.mem_cons.1 he with rfl | he
      · refine Or.inr ?_
        rw [hp, ← turnBranch_false_of_one_le e e₁ hm h]
        exact turnBranch_mem_turn _ _ _ _ _ _
      · rcases List.mem_cons.1 he with rfl | he
        · refine Or.inr ?_
          rw [hp, ← turnBranch_true_of_one_le e₀ e hm h]
          exact turnBranch_mem_turn _ _ _ _ _ _
        · exact Or.inl ⟨e, List.mem_append_right _ he, hp⟩

/-- Beyond the tip of the turn, the picture of legs and a turn is the picture of the legs. -/
theorem mem_legs_union_turn_iff_of_neg (E : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) (hm : m ≠ 0)
    {p : ℝ × ℝ × ℝ} (h : (p.2.2 - z₀) / m < 0) :
    p ∈ legs E ∪ turn e₀ e₁ z₀ m ↔ p ∈ legs E := by
  refine ⟨fun hp => hp.resolve_right fun hp' => ?_, fun hp => Or.inl hp⟩
  exact absurd ((mem_turn_iff_turnBranch e₀ e₁ hm).1 hp').1 (not_le.2 h)

/-- A branch of a turn is differentiable at the levels off the tip. -/
theorem differentiableAt_turnBranch (e₀ e₁ : ℝ × ℝ) (b : Bool) (h : 0 < (z - z₀) / m) :
    DifferentiableAt ℝ (turnBranch e₀ e₁ z₀ m b) z := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ => (z - z₀) / m) z :=
    (differentiableAt_id.sub_const z₀).div_const m
  have h2 : DifferentiableAt ℝ
      (fun z : ℝ => (if b then (1 : ℝ) else -1) * Real.sqrt ((z - z₀) / m)) z :=
    (h1.sqrt h.ne').const_mul _
  exact ((contDiff_turnPt e₀ e₁ z₀ m).differentiable (by simp)).differentiableAt.comp z h2

/-! ### The first coordinates of the branches -/

/-- The first coordinate of a point of a turn at a level away from the faces of the box. -/
theorem turnPt_fst_of_boxCut_eq_zero (e₀ e₁ : ℝ × ℝ) {τ : ℝ}
    (hc : boxCut (z₀ + m * τ ^ 2) = 0) :
    (turnPt e₀ e₁ z₀ m τ).1 =
      boxSigmoid (e₀.1 + Real.smoothTransition ((τ + 1) / 2) * (e₁.1 - e₀.1)) := by
  show (1 - boxCut (z₀ + m * τ ^ 2)) *
      boxSigmoid (e₀.1 + Real.smoothTransition ((τ + 1) / 2) * (e₁.1 - e₀.1)) +
    boxCut (z₀ + m * τ ^ 2) *
      boxSigmoid (e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2)) = _
  rw [hc, sub_zero, one_mul, zero_mul, add_zero]

/-- The first coordinate of a point of a branch at a level away from the faces of the box. -/
theorem turnBranch_fst_of_boxCut_eq_zero (e₀ e₁ : ℝ × ℝ) (b : Bool) (hm : m ≠ 0)
    (h : 0 ≤ (z - z₀) / m) (hc : boxCut z = 0) :
    (turnBranch e₀ e₁ z₀ m b z).1 =
      boxSigmoid (e₀.1 + Real.smoothTransition
        (((if b then 1 else -1) * Real.sqrt ((z - z₀) / m) + 1) / 2) * (e₁.1 - e₀.1)) :=
  turnPt_fst_of_boxCut_eq_zero e₀ e₁ (by rw [turnBranch_level b hm h]; exact hc)

/-- Away from the faces of the box the first coordinates of the points of the two branches lie
between those of the two legs. -/
theorem turnBranch_fst_mem_uIcc (e₀ e₁ : ℝ × ℝ) (b : Bool) (hm : m ≠ 0)
    (h : 0 ≤ (z - z₀) / m) (hc : boxCut z = 0) :
    (turnBranch e₀ e₁ z₀ m b z).1 ∈ uIcc (boxSigmoid e₀.1) (boxSigmoid e₁.1) := by
  rw [turnBranch_fst_of_boxCut_eq_zero e₀ e₁ b hm h hc]
  set s := Real.smoothTransition
    (((if b then 1 else -1) * Real.sqrt ((z - z₀) / m) + 1) / 2) with hs
  have h0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have h1 : s ≤ 1 := Real.smoothTransition.le_one _
  rcases le_total e₀.1 e₁.1 with he | he
  · rw [uIcc_of_le (strictMono_boxSigmoid.monotone he)]
    exact ⟨strictMono_boxSigmoid.monotone (by nlinarith),
      strictMono_boxSigmoid.monotone (by nlinarith)⟩
  · rw [uIcc_of_ge (strictMono_boxSigmoid.monotone he)]
    exact ⟨strictMono_boxSigmoid.monotone (by nlinarith),
      strictMono_boxSigmoid.monotone (by nlinarith)⟩

/-- The smooth transition at the parameters of the two branches off the tip. -/
theorem smoothTransition_turnBranch_lt (h : 0 < (z - z₀) / m) :
    Real.smoothTransition ((-1 * Real.sqrt ((z - z₀) / m) + 1) / 2) <
      Real.smoothTransition ((1 * Real.sqrt ((z - z₀) / m) + 1) / 2) := by
  have hq : 0 < Real.sqrt ((z - z₀) / m) := Real.sqrt_pos.2 h
  exact (Real.smoothTransition_lt_half (by linarith)).trans
    (Real.half_lt_smoothTransition (by linarith))

/-- Away from the faces of the box and off the tip, the first branch is on the left of the
second one when the first leg is on the left of the second one. -/
theorem turnBranch_fst_lt (hm : m ≠ 0) (he : e₀.1 < e₁.1) (h : 0 < (z - z₀) / m)
    (hc : boxCut z = 0) :
    (turnBranch e₀ e₁ z₀ m false z).1 < (turnBranch e₀ e₁ z₀ m true z).1 := by
  rw [turnBranch_fst_of_boxCut_eq_zero e₀ e₁ false hm h.le hc,
    turnBranch_fst_of_boxCut_eq_zero e₀ e₁ true hm h.le hc, if_neg Bool.false_ne_true, if_pos rfl]
  refine strictMono_boxSigmoid (add_lt_add_right ?_ _)
  exact mul_lt_mul_of_pos_right (smoothTransition_turnBranch_lt h) (sub_pos.2 he)

/-- Away from the faces of the box and off the tip, the second branch is on the left of the
first one when the second leg is on the left of the first one. -/
theorem turnBranch_fst_lt_of_gt (hm : m ≠ 0) (he : e₁.1 < e₀.1) (h : 0 < (z - z₀) / m)
    (hc : boxCut z = 0) :
    (turnBranch e₀ e₁ z₀ m true z).1 < (turnBranch e₀ e₁ z₀ m false z).1 := by
  rw [turnBranch_fst_of_boxCut_eq_zero e₀ e₁ false hm h.le hc,
    turnBranch_fst_of_boxCut_eq_zero e₀ e₁ true hm h.le hc, if_neg Bool.false_ne_true, if_pos rfl]
  refine strictMono_boxSigmoid (add_lt_add_right ?_ _)
  exact mul_lt_mul_of_neg_right (smoothTransition_turnBranch_lt h) (sub_neg.2 he)

end Skein.Bigon
