import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A parameter of one turn by the whole line

An increasing smooth bijection of the line with `(0, 1)` that is `-1/s` far to the left and
`1 - 1/s` far to the right: it is the parameter of a long knot made from a closed one.
-/

noncomputable section

open scoped ContDiff Topology
open Real Filter Set

namespace Canon.Tie

/-- `φ` runs increasingly once round the circle and is the reciprocal of the inversion outside
`[-R, R]`. -/
structure IsTurn (R : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  deriv_pos : ∀ s, 0 < deriv φ s
  radius_pos : 0 < R
  eq_left : ∀ s, s ≤ -R → φ s = -s⁻¹
  eq_right : ∀ s, R ≤ s → φ s = 1 - s⁻¹

/-- A turn takes values in the open period. -/
lemma IsTurn.mem_Ioo {R : ℝ} {φ : ℝ → ℝ} (h : IsTurn R φ) (s : ℝ) : φ s ∈ Ioo (0 : ℝ) 1 := by
  have hm := strictMono_of_deriv_pos h.deriv_pos
  have hR := h.radius_pos
  constructor
  · have h1 : φ (min s (-R) - 1) < φ s := hm (by linarith [min_le_left s (-R)])
    rw [h.eq_left (min s (-R) - 1) (by linarith [min_le_right s (-R)])] at h1
    have : (min s (-R) - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith [min_le_right s (-R)])
    linarith
  · have h1 : φ s < φ (max s R + 1) := hm (by linarith [le_max_left s R])
    rw [h.eq_right (max s R + 1) (by linarith [le_max_right s R])] at h1
    have : 0 < (max s R + 1)⁻¹ := inv_pos.2 (by linarith [le_max_right s R])
    linarith

/-- The turns outside a given window form a convex set. -/
lemma IsTurn.combine {R : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsTurn R φ) (hψ : IsTurn R ψ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsTurn R fun s => (1 - u) * φ s + u * ψ s where
  smooth := (hφ.smooth.const_smul (1 - u)).add (hψ.smooth.const_smul u)
  deriv_pos s := by
    have h : HasDerivAt (fun s => (1 - u) * φ s + u * ψ s)
        ((1 - u) * deriv φ s + u * deriv ψ s) s :=
      (((hφ.smooth.differentiable (by simp)) s).hasDerivAt.const_mul _).add
        (((hψ.smooth.differentiable (by simp)) s).hasDerivAt.const_mul _)
    rw [h.deriv]
    rcases eq_or_lt_of_le hu.1 with e | e
    · simpa [← e] using hφ.deriv_pos s
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (hφ.deriv_pos s).le)
        (mul_pos e (hψ.deriv_pos s))
  radius_pos := hφ.radius_pos
  eq_left s hs := by rw [hφ.eq_left s hs, hψ.eq_left s hs]; ring
  eq_right s hs := by rw [hφ.eq_right s hs, hψ.eq_right s hs]; ring

/-- A turn stays a turn when the window grows. -/
lemma IsTurn.mono {R R' : ℝ} {φ : ℝ → ℝ} (h : IsTurn R φ) (hR : R ≤ R') : IsTurn R' φ :=
  ⟨h.smooth, h.deriv_pos, h.radius_pos.trans_le hR, fun s hs => h.eq_left s (by linarith),
    fun s hs => h.eq_right s (by linarith)⟩

/-- The middle part of the standard turn. -/
def turnMiddle (s : ℝ) : ℝ := 1 / 2 + s / 25

/-- The standard turn: `turnMiddle` blended with the two ends over `[-4, -3]` and `[3, 4]`. -/
def turn (s : ℝ) : ℝ :=
  turnMiddle s + (1 - smoothTransition (s + 4)) * (-s⁻¹ - turnMiddle s) +
    (1 - smoothTransition (-s + 4)) * (1 - s⁻¹ - turnMiddle s)

/-- The standard turn is odd about the middle of the period. -/
lemma turn_neg (s : ℝ) : turn (-s) = 1 - turn s := by
  simp only [turn, turnMiddle, neg_neg, inv_neg]; ring

/-- Left of the right blend the standard turn has one correction only. -/
lemma turn_eq_of_le {s : ℝ} (h : s ≤ 3) :
    turn s = turnMiddle s + (1 - smoothTransition (s + 4)) * (-s⁻¹ - turnMiddle s) := by
  rw [turn, smoothTransition.one_of_one_le (show 1 ≤ -s + 4 by linarith)]; ring

/-- Between the blends the standard turn is affine. -/
lemma turn_eq_middle {s : ℝ} (h : -3 ≤ s) (h' : s ≤ 3) : turn s = turnMiddle s := by
  rw [turn_eq_of_le h', smoothTransition.one_of_one_le (show 1 ≤ s + 4 by linarith)]; ring

/-- The standard turn is smooth. -/
lemma contDiff_turn : ContDiff ℝ ∞ turn := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · have hm : ContDiffAt ℝ ∞ turnMiddle 0 := by unfold turnMiddle; fun_prop
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-3 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 3 by norm_num)]
      with y hy using turn_eq_middle hy.1.le hy.2.le
  · have hi : ContDiffAt ℝ ∞ (fun y : ℝ => y⁻¹) s := contDiffAt_inv ℝ hs
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ => smoothTransition (y + 4)) s :=
      smoothTransition.contDiffAt.comp s (contDiffAt_id.add contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ => smoothTransition (-y + 4)) s :=
      smoothTransition.contDiffAt.comp s (contDiffAt_id.neg.add contDiffAt_const)
    unfold turn turnMiddle
    fun_prop

/-- The standard turn increases at every non-positive time. -/
lemma deriv_turn_pos_of_nonpos {s : ℝ} (hs : s ≤ 0) : 0 < deriv turn s := by
  rcases lt_or_ge (-3) s with h | h
  · have : turn =ᶠ[𝓝 s] turnMiddle := by
      filter_upwards [Ioo_mem_nhds h (show s < 3 by linarith)] with y hy
      exact turn_eq_middle hy.1.le hy.2.le
    rw [this.deriv_eq, show turnMiddle = fun y => 1 / 2 + y / 25 from rfl,
      (((hasDerivAt_id' s).div_const 25).const_add (1 / 2 : ℝ)).deriv]
    norm_num
  · set lam : ℝ → ℝ := fun y => smoothTransition (y + 4)
    have hlam : DifferentiableAt ℝ lam s :=
      (smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.comp s
        (differentiableAt_id.add_const _)
    have hev : turn =ᶠ[𝓝 s] fun y => turnMiddle y + (1 - lam y) * (-y⁻¹ - turnMiddle y) := by
      filter_upwards [Iio_mem_nhds (show s < 3 by linarith)] with y hy
      exact turn_eq_of_le hy.le
    have hd := (((hasDerivAt_id' s).div_const 25).const_add (1 / 2 : ℝ)).add
      ((hlam.hasDerivAt.const_sub 1).mul ((hasDerivAt_inv (show s ≠ 0 by linarith)).neg.sub
        (((hasDerivAt_id' s).div_const 25).const_add (1 / 2 : ℝ))))
    rw [hev.deriv_eq, show (fun y => turnMiddle y + (1 - lam y) * (-y⁻¹ - turnMiddle y)) =
      _ from rfl]
    refine lt_of_lt_of_eq ?_ hd.deriv.symm
    simp only [Pi.neg_apply, Pi.sub_apply, neg_neg]
    have hl0 : 0 ≤ lam s := smoothTransition.nonneg _
    have hl1 : lam s ≤ 1 := smoothTransition.le_one _
    have hld : 0 ≤ deriv lam s * (1 / 2 + s / 25 + s⁻¹) := by
      rcases lt_or_ge s (-4) with h4 | h4
      · have : lam =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h4] with y hy
          exact smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hy])
        rw [this.deriv_eq]; simp
      · refine mul_nonneg (Monotone.deriv_nonneg fun a b hab => smoothTransition.monotone
          (by linarith)) ?_
        have : -(1 / 3) ≤ s⁻¹ := by
          rw [show -(1 / 3 : ℝ) = (-3)⁻¹ by norm_num]
          exact (inv_le_inv_of_neg (by norm_num) (by linarith)).2 h
        linarith
    have hpos : 0 < (1 - lam s) * (s ^ 2)⁻¹ + lam s / 25 := by
      have : 0 < (s ^ 2)⁻¹ := inv_pos.2 (by nlinarith)
      rcases eq_or_lt_of_le hl0 with e | e
      · simpa [← e] using this
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) this.le) (by linarith)
    linarith [hld, hpos]

/-- The standard turn is a turn outside `[-4, 4]`. -/
theorem isTurn_turn : IsTurn 4 turn where
  smooth := contDiff_turn
  deriv_pos s := by
    rcases le_total s 0 with h | h
    · exact deriv_turn_pos_of_nonpos h
    · have he : deriv (fun y => turn (-y)) s = deriv (fun y => 1 - turn y) s := by
        simp only [turn_neg]
      rw [deriv_comp_neg, deriv_const_sub, neg_inj] at he
      rw [← he]
      exact deriv_turn_pos_of_nonpos (by linarith)
  radius_pos := by norm_num
  eq_left s hs := by
    rw [turn_eq_of_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]; ring
  eq_right s hs := by
    rw [← neg_neg s, turn_neg, turn_eq_of_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), inv_neg]
    ring

end Canon.Tie
