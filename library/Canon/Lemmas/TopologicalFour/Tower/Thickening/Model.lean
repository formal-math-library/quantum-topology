/-
The bend of a straight collar to a polar one, in the plane of collar and angle.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The bend

In rescaled coordinates a piece leaves the curve of the piece below linearly: the point with
collar coordinate `τ` and fibre coordinate `w` lies at `(τ, w)` in the fibre below.  The bend is a
change of the coordinates `(τ, w)` of the half-plane which near `τ = 0` is
`((1 + τ) cos w, (1 + τ) sin w)` for `|w| ≤ 1`, is the identity for large `τ`, and takes the points
with `τ > 0` and `|w| ≤ 1` out of the closed unit disc.  So bent pieces leave the unit tubes below
straight outwards and meet them only in the boundary.

## Main definitions

* `TopologicalFour.Thickening.squash`: the identity on `[-1, 1]` with values in `(-3/2, 3/2)`.
* `TopologicalFour.Thickening.bend`: the bend.

## Main results

* `TopologicalFour.Thickening.injOn_bend`, `TopologicalFour.Thickening.injective_fderiv_bend`.
* `TopologicalFour.Thickening.one_lt_sq_bend`: bent points leave the unit disc.
-/

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace TopologicalFour.Thickening

/-! ### The squashing of the angle -/

/-- A smooth function vanishing up to `0`, at most `1/4` below the identity, of slope less
than `1`. -/
def tail (x : ℝ) : ℝ := x * expNegInvGlue (4 * x)

theorem tail_of_nonpos {x : ℝ} (h : x ≤ 0) : tail x = 0 := by
  rw [tail, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rw [expNegInvGlue]
  split_ifs with h
  · exact zero_le_one
  · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (le_of_not_ge h)))

theorem tail_le_max (x : ℝ) : tail x ≤ max x 0 := by
  rcases le_or_gt x 0 with h | h
  · simp [tail_of_nonpos h]
  · exact (mul_le_of_le_one_right h.le (expNegInvGlue_le_one _)).trans (le_max_left _ _)

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x := by
  rcases le_or_gt x 0 with h | h
  · rw [tail_of_nonpos h]
  · exact mul_nonneg h.le (expNegInvGlue.nonneg _)

theorem sub_le_tail (x : ℝ) : x - 1 / 4 ≤ tail x := by
  rcases le_or_gt x 0 with h | h
  · rw [tail_of_nonpos h]
    linarith
  · rw [tail, expNegInvGlue, if_neg (by linarith)]
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(4 * x)⁻¹)) h.le
    have h₂ : x * (4 * x)⁻¹ = 1 / 4 := by field_simp
    nlinarith

theorem contDiff_tail : ContDiff ℝ ∞ tail :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id))

theorem hasDerivAt_tail (x : ℝ) :
    HasDerivAt tail ((1 + (4 * x)⁻¹) * expNegInvGlue (4 * x)) x := by
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (4 * x)).comp x
    ((hasDerivAt_id x).const_mul 4)
  have h' : HasDerivAt (fun y => expNegInvGlue (4 * y))
      ((4 * x)⁻¹ ^ 2 * expNegInvGlue (4 * x) * 4) x := by
    simpa [Function.comp_def] using h
  refine ((hasDerivAt_id' x).mul h').congr_deriv ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem deriv_tail_lt_one (x : ℝ) : deriv tail x < 1 := by
  rw [(hasDerivAt_tail x).deriv]
  rcases le_or_gt x 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos (by linarith : 4 * x ≤ 0)]
  · rw [expNegInvGlue, if_neg (by linarith), exp_neg, ← div_eq_mul_inv,
      div_lt_one (exp_pos _), add_comm]
    exact add_one_lt_exp (by positivity)

/-- A smooth increasing function, the identity on `[-1, 1]`, with values in `(-3/2, 3/2)`. -/
def squash (w : ℝ) : ℝ := w - tail (w - 1) + tail (-w - 1)

theorem squash_eq_self {w : ℝ} (h : |w| ≤ 1) : squash w = w := by
  rw [abs_le] at h
  simp [squash, tail_of_nonpos (by linarith : w - 1 ≤ 0),
    tail_of_nonpos (by linarith : -w - 1 ≤ 0)]

theorem abs_squash_lt (w : ℝ) : |squash w| < 3 / 2 := by
  rw [abs_lt, squash]
  have h₁ := sub_le_tail (w - 1)
  have h₂ := sub_le_tail (-w - 1)
  have h₃ := tail_le_max (w - 1)
  have h₄ := tail_le_max (-w - 1)
  have h₅ := tail_nonneg (w - 1)
  have h₆ := tail_nonneg (-w - 1)
  rcases le_total w 0 with h | h
  · rw [tail_of_nonpos (by linarith : w - 1 ≤ 0)]
    rcases max_cases (-w - 1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₄ <;> constructor <;> linarith
  · rw [tail_of_nonpos (by linarith : -w - 1 ≤ 0)]
    rcases max_cases (w - 1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₃ <;> constructor <;> linarith

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  (contDiff_id.sub (contDiff_tail.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_tail.comp (contDiff_id.neg.sub contDiff_const))

theorem deriv_squash_pos (w : ℝ) : 0 < deriv squash w := by
  have hd : Differentiable ℝ tail := contDiff_tail.differentiable (by simp)
  have h₁ : HasDerivAt squash
      (1 - deriv tail (w - 1) * 1 + deriv tail (-w - 1) * -1) w :=
    ((hasDerivAt_id' w).sub
      ((hd _).hasDerivAt.comp w ((hasDerivAt_id' w).sub_const 1))).add
        ((hd _).hasDerivAt.comp w ((hasDerivAt_id' w).neg.sub_const 1))
  rw [h₁.deriv]
  rcases le_total w 0 with h | h
  · rw [(hasDerivAt_tail (w - 1)).deriv,
      expNegInvGlue.zero_of_nonpos (by linarith : 4 * (w - 1) ≤ 0)]
    linarith [deriv_tail_lt_one (-w - 1)]
  · rw [(hasDerivAt_tail (-w - 1)).deriv,
      expNegInvGlue.zero_of_nonpos (by linarith : 4 * (-w - 1) ≤ 0)]
    linarith [deriv_tail_lt_one (w - 1)]

theorem strictMono_squash : StrictMono squash := strictMono_of_deriv_pos deriv_squash_pos

theorem squash_mem_Ioo (w : ℝ) : squash w ∈ Ioo (-(π / 2)) (π / 2) := by
  have := abs_lt.1 (abs_squash_lt w)
  constructor <;> linarith [pi_gt_three]

theorem cos_squash_pos (w : ℝ) : 0 < cos (squash w) := cos_pos_of_mem_Ioo (squash_mem_Ioo w)

theorem strictMono_sin_squash : StrictMono fun w => sin (squash w) := fun _ _ h =>
  strictMonoOn_sin (Ioo_subset_Icc_self (squash_mem_Ioo _))
    (Ioo_subset_Icc_self (squash_mem_Ioo _)) (strictMono_squash h)

/-! ### The bend -/

theorem exists_deriv_smoothTransition_lt :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, deriv smoothTransition x < K := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max B 0 + 1, by linarith [le_max_right B 0], fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · linarith [hB (mem_image_of_mem _ hx), le_max_left B 0]
  · have h₀ : deriv smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact IsLocalMin.deriv_eq_zero (.of_forall fun y => by
          rw [smoothTransition.zero_of_nonpos hx.le]; exact smoothTransition.nonneg y)
      · exact IsLocalMax.deriv_eq_zero (.of_forall fun y => by
          rw [smoothTransition.one_of_one_le hx.le]; exact smoothTransition.le_one y)
    linarith [le_max_right B 0]

/-- The time taken to move the collar coordinate back by `1`. -/
def returnTime : ℝ := exists_deriv_smoothTransition_lt.choose

theorem one_le_returnTime : 1 ≤ returnTime := exists_deriv_smoothTransition_lt.choose_spec.1

theorem deriv_smoothTransition_lt_returnTime (x : ℝ) : deriv smoothTransition x < returnTime :=
  exists_deriv_smoothTransition_lt.choose_spec.2 x

/-- The collar coordinate after the bend: `1 + τ` up to `3`, and `τ` from `bendLength` on. -/
def shiftBack (τ : ℝ) : ℝ := τ + 1 - smoothTransition ((τ - 3) / returnTime)

/-- From here on the bend is the identity. -/
def bendLength : ℝ := 3 + returnTime

/-- The weight of the straight collar in the first coordinate. -/
def straight (τ : ℝ) : ℝ := smoothTransition (τ - 1)

/-- The weight of the straight angle in the second coordinate. -/
def flat (τ : ℝ) : ℝ := smoothTransition (τ - 2)

/-- The first coordinate of the bend. -/
def bendFst (p : ℝ × ℝ) : ℝ :=
  shiftBack p.1 * (straight p.1 + (1 - straight p.1) * cos (squash p.2))

/-- The second coordinate of the bend. -/
def bendSnd (p : ℝ × ℝ) : ℝ :=
  (1 - flat p.1) * ((1 + p.1) * sin (squash p.2)) + flat p.1 * p.2

/-- **The bend** of the half-plane of collar and angle. -/
def bend (p : ℝ × ℝ) : ℝ × ℝ := (bendFst p, bendSnd p)

theorem contDiff_shiftBack : ContDiff ℝ ∞ shiftBack :=
  (contDiff_id.add contDiff_const).sub
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem contDiff_straight : ContDiff ℝ ∞ straight :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem contDiff_flat : ContDiff ℝ ∞ flat :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => squash p.2 := contDiff_squash.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => straight p.1 := contDiff_straight.comp contDiff_fst
  have h₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => flat p.1 := contDiff_flat.comp contDiff_fst
  exact ((contDiff_shiftBack.comp contDiff_fst).mul
    (h₂.add ((contDiff_const.sub h₂).mul (contDiff_cos.comp h₁)))).prodMk
    (((contDiff_const.sub h₃).mul
      ((contDiff_const.add contDiff_fst).mul (contDiff_sin.comp h₁))).add (h₃.mul contDiff_snd))

theorem shiftBack_of_le {τ : ℝ} (h : τ ≤ 3) : shiftBack τ = τ + 1 := by
  rw [shiftBack, smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (zero_le_one.trans one_le_returnTime)

theorem shiftBack_of_ge {τ : ℝ} (h : bendLength ≤ τ) : shiftBack τ = τ := by
  rw [shiftBack, smoothTransition.one_of_one_le, add_sub_cancel_right]
  rw [bendLength] at h
  rw [le_div_iff₀ (zero_lt_one.trans_le one_le_returnTime)]
  linarith

theorem le_shiftBack (τ : ℝ) : τ ≤ shiftBack τ := by
  rw [shiftBack]
  linarith [smoothTransition.le_one ((τ - 3) / returnTime)]

theorem shiftBack_le (τ : ℝ) : shiftBack τ ≤ τ + 1 :=
  sub_le_self _ (smoothTransition.nonneg _)

theorem deriv_shiftBack_pos (τ : ℝ) : 0 < deriv shiftBack τ := by
  have hd : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have h₁ : HasDerivAt shiftBack
      (1 - deriv smoothTransition ((τ - 3) / returnTime) * (1 / returnTime)) τ :=
    ((hasDerivAt_id' τ).add_const 1).sub
      ((hd _).hasDerivAt.comp τ (((hasDerivAt_id' τ).sub_const 3).div_const returnTime))
  rw [h₁.deriv, sub_pos, mul_one_div, div_lt_one (zero_lt_one.trans_le one_le_returnTime)]
  exact deriv_smoothTransition_lt_returnTime _

theorem strictMono_shiftBack : StrictMono shiftBack := strictMono_of_deriv_pos deriv_shiftBack_pos

theorem shiftBack_pos {τ : ℝ} (h : 0 ≤ τ) : 0 < shiftBack τ := by
  rcases eq_or_lt_of_le h with rfl | h
  · norm_num [shiftBack_of_le]
  · exact h.trans_le (le_shiftBack τ)

theorem straight_of_le {τ : ℝ} (h : τ ≤ 1) : straight τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem straight_of_ge {τ : ℝ} (h : 2 ≤ τ) : straight τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem flat_of_le {τ : ℝ} (h : τ ≤ 2) : flat τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem flat_of_ge {τ : ℝ} (h : 3 ≤ τ) : flat τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Near the boundary the bend is polar. -/
theorem bend_eq_polar {τ w : ℝ} (hτ : τ ≤ 1) (hw : |w| ≤ 1) :
    bend (τ, w) = ((1 + τ) * cos w, (1 + τ) * sin w) := by
  simp only [bend, bendFst, bendSnd, squash_eq_self hw, straight_of_le hτ,
    shiftBack_of_le (by linarith : τ ≤ 3), flat_of_le (by linarith : τ ≤ 2)]
  ext <;> simp [add_comm τ 1]

/-- Far from the boundary the bend is the identity. -/
theorem bend_eq_self {τ : ℝ} (w : ℝ) (hτ : bendLength ≤ τ) : bend (τ, w) = (τ, w) := by
  have := one_le_returnTime
  have h : 3 ≤ τ := by rw [bendLength] at hτ; linarith
  simp [bend, bendFst, bendSnd, shiftBack_of_ge hτ, straight_of_ge (by linarith : 2 ≤ τ),
    flat_of_ge h]

theorem straight_add_pos (p : ℝ × ℝ) :
    0 < straight p.1 + (1 - straight p.1) * cos (squash p.2) := by
  have h₀ := smoothTransition.nonneg (p.1 - 1)
  have h₁ := smoothTransition.le_one (p.1 - 1)
  rcases eq_or_lt_of_le h₀ with h | h
  · simpa [straight, ← h] using cos_squash_pos p.2
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by simpa [straight] using h₁)
      (cos_squash_pos _).le)

/-- The bend stays on the side of positive collar coordinate. -/
theorem bendFst_pos {p : ℝ × ℝ} (h : 0 ≤ p.1) : 0 < bendFst p :=
  mul_pos (shiftBack_pos h) (straight_add_pos p)

theorem bendFst_le {p : ℝ × ℝ} (h : 0 ≤ p.1) : bendFst p ≤ p.1 + 1 := by
  refine (mul_le_of_le_one_right (shiftBack_pos h).le ?_).trans (shiftBack_le _)
  nlinarith [cos_le_one (squash p.2), smoothTransition.le_one (p.1 - 1),
    show straight p.1 = smoothTransition (p.1 - 1) from rfl]

theorem abs_bendSnd_le {p : ℝ × ℝ} (h : 0 ≤ p.1) (hw : |p.2| ≤ 1) : |bendSnd p| ≤ 4 := by
  have h₀ : 0 ≤ flat p.1 := smoothTransition.nonneg _
  have h₁ : flat p.1 ≤ 1 := smoothTransition.le_one _
  have hs := abs_sin_le_one (squash p.2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - flat p.1),
    abs_of_nonneg h₀, abs_of_nonneg (by linarith : 0 ≤ 1 + p.1)]
  rcases le_total p.1 3 with h₃ | h₃
  · have hq : (1 + p.1) * |sin (squash p.2)| ≤ 4 := by
      nlinarith [abs_nonneg (sin (squash p.2))]
    nlinarith
  · rw [flat_of_ge h₃]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    linarith

/-- Bent points outside the boundary leave the closed unit disc. -/
theorem one_lt_sq_bend {p : ℝ × ℝ} (h : 0 < p.1) : 1 < bendFst p ^ 2 + bendSnd p ^ 2 := by
  rcases le_total p.1 2 with h₂ | h₂
  · have hA : (1 + p.1) * cos (squash p.2) ≤ bendFst p := by
      rw [bendFst, shiftBack_of_le (by linarith), add_comm p.1 1]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [cos_le_one (squash p.2), smoothTransition.nonneg (p.1 - 1),
        show straight p.1 = smoothTransition (p.1 - 1) from rfl]
    have hB : bendSnd p = (1 + p.1) * sin (squash p.2) := by simp [bendSnd, flat_of_le h₂]
    have hA₀ : 0 ≤ (1 + p.1) * cos (squash p.2) :=
      mul_nonneg (by linarith) (cos_squash_pos _).le
    rw [hB]
    have hsum : ((1 + p.1) * cos (squash p.2)) ^ 2 + ((1 + p.1) * sin (squash p.2)) ^ 2 =
        (1 + p.1) ^ 2 := by linear_combination (1 + p.1) ^ 2 * sin_sq_add_cos_sq (squash p.2)
    nlinarith [mul_self_le_mul_self hA₀ hA]
  · have : 2 ≤ bendFst p := by
      rw [bendFst, straight_of_ge h₂]
      simpa using h₂.trans (le_shiftBack p.1)
    nlinarith [sq_nonneg (bendSnd p)]

theorem strictMono_bendSnd (τ : ℝ) (h : 0 ≤ τ) : StrictMono fun w => bendSnd (τ, w) := by
  intro w w' hw
  have h₀ : 0 ≤ flat τ := smoothTransition.nonneg _
  have h₁ : flat τ ≤ 1 := smoothTransition.le_one _
  have hs : (1 + τ) * sin (squash w) < (1 + τ) * sin (squash w') :=
    mul_lt_mul_of_pos_left (strictMono_sin_squash hw) (by linarith)
  simp only [bendSnd]
  rcases eq_or_lt_of_le h₀ with h' | h'
  · rw [← h']
    simpa using hs
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hs.le (by linarith))
      (mul_lt_mul_of_pos_left hw h')

/-- The bend is injective on the half-plane. -/
theorem injOn_bend : InjOn bend {p | 0 ≤ p.1} := by
  rintro ⟨τ, w⟩ (hτ : 0 ≤ τ) ⟨τ', w'⟩ (hτ' : 0 ≤ τ') heq
  obtain ⟨hA, hB⟩ := Prod.mk.inj heq
  suffices hττ : τ = τ' by
    subst hττ
    rw [(strictMono_bendSnd τ hτ).injective hB]
  have hlt : ∀ {a b u v : ℝ}, 0 ≤ a → a < 2 → 2 ≤ b → bendFst (a, u) ≠ bendFst (b, v) := by
    intro a b u v ha ha2 hb hab
    have h₁ : bendFst (a, u) ≤ a + 1 := bendFst_le ha
    have h₂ : bendFst (b, v) = shiftBack b := by simp [bendFst, straight_of_ge hb]
    have h₃ := strictMono_shiftBack.monotone hb
    rw [shiftBack_of_le (by norm_num : (2 : ℝ) ≤ 3)] at h₃
    linarith
  have hstrict : ∀ {a b u v : ℝ}, 0 ≤ a → a < b → b < 2 → bendSnd (a, u) = bendSnd (b, v) →
      bendFst (a, u) ≠ bendFst (b, v) := by
    intro a b u v ha hab hb hsnd hfst
    simp only [bendSnd, flat_of_le (by linarith : a ≤ 2), flat_of_le hb.le, sub_zero, one_mul,
      zero_mul, add_zero] at hsnd
    have hsq : sin (squash v) ^ 2 ≤ sin (squash u) ^ 2 := by
      by_contra! hlt
      have : ((1 + a) * sin (squash u)) ^ 2 < ((1 + b) * sin (squash v)) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_lt_mul' (by nlinarith) hlt (sq_nonneg _) (by nlinarith)
      rw [hsnd] at this
      exact lt_irrefl _ this
    have hcos : cos (squash u) ≤ cos (squash v) := by
      nlinarith [sin_sq_add_cos_sq (squash u), sin_sq_add_cos_sq (squash v), cos_squash_pos u,
        cos_squash_pos v]
    have hst : straight a ≤ straight b := smoothTransition.monotone (by linarith)
    have hle : straight a + (1 - straight a) * cos (squash u) ≤
        straight b + (1 - straight b) * cos (squash v) := by
      nlinarith [cos_le_one (squash v), smoothTransition.le_one (a - 1),
        show straight a = smoothTransition (a - 1) from rfl]
    simp only [bendFst] at hfst
    nlinarith [strictMono_shiftBack hab, straight_add_pos (b, v), shiftBack_pos ha]
  rcases lt_or_ge τ 2 with h | h <;> rcases lt_or_ge τ' 2 with h' | h'
  · rcases lt_trichotomy τ τ' with hh | hh | hh
    · exact absurd hA (hstrict hτ hh h' hB)
    · exact hh
    · exact absurd hA.symm (hstrict hτ' hh h hB.symm)
  · exact absurd hA (hlt hτ h h')
  · exact absurd hA.symm (hlt hτ' h' h)
  · refine strictMono_shiftBack.injective ?_
    simpa [bendFst, straight_of_ge h, straight_of_ge h'] using hA

/-- The differential of the bend is injective on the half-plane. -/
theorem injective_fderiv_bend {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    Function.Injective (fderiv ℝ bend p) := by
  obtain ⟨τ, w⟩ := p
  have hsd := (contDiff_squash.differentiable (by simp) w).hasDerivAt
  have dg := (contDiff_shiftBack.differentiable (by simp) τ).hasDerivAt
  have dχ := (contDiff_straight.differentiable (by simp) τ).hasDerivAt
  have dη := (contDiff_flat.differentiable (by simp) τ).hasDerivAt
  have dC : HasDerivAt (cos ∘ squash) (-sin (squash w) * deriv squash w) w :=
    (hasDerivAt_cos _).comp w hsd
  have dS : HasDerivAt (sin ∘ squash) (cos (squash w) * deriv squash w) w :=
    (hasDerivAt_sin _).comp w hsd
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (τ, w))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (τ, w))
  have hg := dg.comp_hasFDerivAt (τ, w) hf
  have hχ := dχ.comp_hasFDerivAt (τ, w) hf
  have hη := dη.comp_hasFDerivAt (τ, w) hf
  have hC := dC.comp_hasFDerivAt (τ, w) hs
  have hS := dS.comp_hasFDerivAt (τ, w) hs
  have hbend := (hg.mul (hχ.add ((hχ.const_sub 1).mul hC))).prodMk
    (((hη.const_sub 1).mul ((hasFDerivAt_fst.const_add 1).mul hS)).add (hη.mul hasFDerivAt_snd))
  rw [show fderiv ℝ bend (τ, w) = _ from hbend.fderiv, injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ huv
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, add_apply,
    smul_apply, neg_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.add_apply, Pi.mul_apply,
    smul_eq_mul] at huv
  obtain ⟨hA, hB⟩ := huv
  set φ := deriv squash w
  have hφ : 0 < φ := deriv_squash_pos w
  have hcos := cos_squash_pos w
  have hg' : 0 < deriv shiftBack τ := deriv_shiftBack_pos τ
  rcases le_or_gt 2 τ with h | h
  · have hχ' : deriv straight τ = 0 := IsLocalMax.deriv_eq_zero (.of_forall fun y => by
      rw [straight_of_ge h]; exact smoothTransition.le_one _)
    simp only [straight_of_ge h, hχ', sub_self, zero_mul, mul_zero, neg_zero, add_zero,
      one_mul] at hA
    obtain rfl : u = 0 := by nlinarith
    have hq : 0 < (1 - flat τ) * ((1 + τ) * (cos (squash w) * φ)) + flat τ := by
      rcases eq_or_lt_of_le (show 0 ≤ flat τ from smoothTransition.nonneg _) with h₀ | h₀
      · rw [← h₀]
        norm_num
        positivity
      · have : flat τ ≤ 1 := smoothTransition.le_one _
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) h₀
    obtain rfl : v = 0 := by
      simp only [mul_zero, add_zero, neg_zero] at hB
      exact (mul_eq_zero.1 (by linear_combination hB : v * _ = 0)).resolve_right hq.ne'
    rfl
  · have hη' : deriv flat τ = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun y => by
      rw [flat_of_le h.le]; exact smoothTransition.nonneg _)
    simp only [flat_of_le h.le, hη', sub_zero, zero_mul, mul_zero, neg_zero, add_zero,
      one_mul] at hB
    have hsb : deriv shiftBack τ * (straight τ + (1 - straight τ) * cos (squash w)) +
        shiftBack τ * (deriv straight τ * (1 - cos (squash w))) > 0 := by
      refine add_pos_of_pos_of_nonneg (mul_pos hg' (straight_add_pos (τ, w))) ?_
      exact mul_nonneg (shiftBack_pos hp).le (mul_nonneg
        ((smoothTransition.monotone.comp fun _ _ h => sub_le_sub_right h 1).deriv_nonneg)
        (by linarith [cos_le_one (squash w)]))
    set c₁ := deriv shiftBack τ * (straight τ + (1 - straight τ) * cos (squash w)) +
        shiftBack τ * (deriv straight τ * (1 - cos (squash w)))
    have hA' : c₁ * u = shiftBack τ * (1 - straight τ) * sin (squash w) * φ * v := by
      linear_combination hA
    have hB' : sin (squash w) * u = -((1 + τ) * cos (squash w) * φ * v) := by
      linear_combination hB
    have hsq : c₁ * u ^ 2 =
        -(shiftBack τ * (1 - straight τ) * (1 + τ) * cos (squash w) * φ ^ 2 * v ^ 2) := by
      linear_combination u * hA' + shiftBack τ * (1 - straight τ) * φ * v * hB'
    have h1τ : (0 : ℝ) < 1 + τ := by simp only at hp; linarith
    obtain rfl : u = 0 := by
      by_contra hu
      have h₁ : 0 ≤ shiftBack τ * (1 - straight τ) * (1 + τ) * cos (squash w) * φ ^ 2 * v ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (shiftBack_pos hp).le
          (sub_nonneg.2 (smoothTransition.le_one _))) h1τ.le) hcos.le) (sq_nonneg φ)) (sq_nonneg v)
      nlinarith [mul_pos hsb (mul_self_pos.2 hu)]
    have hv : (1 + τ) * cos (squash w) * φ * v = 0 := by linarith [hB']
    have : (1 + τ) * cos (squash w) * φ ≠ 0 := by positivity
    obtain rfl : v = 0 := (mul_eq_zero.1 hv).resolve_left this
    rfl

end TopologicalFour.Thickening
