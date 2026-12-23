import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ClaspMotion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Paths past a point of the plane

A strand that crosses near a line is a path in the plane past the foot of the line, a function of
the height that is the height itself near the ends. Passing on one side is deformed to a path that
waits beside the point in the middle, and passing on the other side to the path that in addition
goes once round it, as a strand of a clasp does.

## Main definitions

* `Canon.SlabTangle.IsPassing`, `Canon.SlabTangle.PassingJoined`
* `Canon.SlabTangle.waitPath`, `Canon.SlabTangle.loopPath`

## Main results

* `Canon.SlabTangle.passingJoined_waitPath`, `Canon.SlabTangle.passingJoined_loopPath`
-/

noncomputable section

open Set Complex Function
open scoped ContDiff Real
open Real (smoothTransition)

namespace Canon.SlabTangle

variable {r : ℝ}

/-- A path in the plane past the origin, `z` itself once `|z| ≥ 3r/4`. -/
structure IsPassing (r : ℝ) (β : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  ends : ∀ z : ℝ, 3 * r / 4 ≤ |z| → β z = z
  norm_le : ∀ z : ℝ, |z| ≤ r → ‖β z‖ ≤ 2 * r
  ne_zero : ∀ z, β z ≠ 0

/-- A smooth family of passing paths leads from one to the other. -/
def PassingJoined (r : ℝ) : (ℝ → ℂ) → (ℝ → ℂ) → Prop :=
  Relation.EqvGen fun β β' => ∃ B : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => B q.1 q.2) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, IsPassing r (B s)) ∧ B 0 = β ∧ B 1 = β'

/-- A bump on the line, `1` in the middle and positive on `|z| < 3r/4` alone. -/
def passingBump (hr : 0 < r) : ContDiffBump (0 : ℝ) := ⟨r / 4, 3 * r / 4, by linarith, by linarith⟩

/-- The path passing the origin at the distance `σ`, on the side given by the sign of `σ`. -/
def sidePath (hr : 0 < r) (σ : ℝ) (z : ℝ) : ℂ := z + (σ * passingBump hr z : ℝ) * I

/-- The distance from the origin of the paths that wait. -/
def passingRadius (hr : 0 < r) (z : ℝ) : ℝ :=
  √((1 - passingBump hr z) * z ^ 2 + passingBump hr z * (r / 8) ^ 2)

/-- The angle of the path that waits. -/
def waitAngle (r z : ℝ) : ℝ := π * (1 - smoothTransition ((z - r / 4) / (r / 2)))

/-- The path that waits at `-r/8` in the middle. -/
def waitPath (hr : 0 < r) (z : ℝ) : ℂ := passingRadius hr z * exp (waitAngle r z * I)

/-- The path that waits and meanwhile goes round as a strand of a clasp. -/
def loopPath (hr : 0 < r) (z : ℝ) : ℂ :=
  waitPath hr z * -PlaneMotion.twistDiff (z / (r / 8) + 1 / 2)

variable (hr : 0 < r)

theorem passingBump_eq_zero {z : ℝ} (hz : 3 * r / 4 ≤ |z|) : passingBump hr z = 0 :=
  (passingBump hr).zero_of_le_dist (by simpa [passingBump, Real.dist_eq] using hz)

theorem passingBump_pos {z : ℝ} (hz : |z| < 3 * r / 4) : 0 < passingBump hr z :=
  (passingBump hr).pos_of_mem_ball (by simpa [passingBump, Real.dist_eq] using hz)

theorem passingBump_eq_one {z : ℝ} (hz : |z| ≤ r / 4) : passingBump hr z = 1 :=
  (passingBump hr).one_of_mem_closedBall (by simpa [passingBump, Real.dist_eq] using hz)

theorem passingRadius_sq_pos (z : ℝ) :
    0 < (1 - passingBump hr z) * z ^ 2 + passingBump hr z * (r / 8) ^ 2 := by
  have h0 : 0 ≤ passingBump hr z := (passingBump hr).nonneg
  have h1 : passingBump hr z ≤ 1 := (passingBump hr).le_one
  rcases h0.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg _)) (by positivity)
  · have hz : 3 * r / 4 ≤ |z| := le_of_not_gt fun hz => (passingBump_pos hr hz).ne h
    have : z ≠ 0 := fun e => by rw [e, abs_zero] at hz; linarith
    rw [← h]
    simpa using (sq_pos_of_ne_zero this)

theorem passingRadius_pos (z : ℝ) : 0 < passingRadius hr z :=
  Real.sqrt_pos.2 (passingRadius_sq_pos hr z)

theorem contDiff_passingRadius : ContDiff ℝ ∞ (passingRadius hr) :=
  (((contDiff_const.sub (passingBump hr).contDiff).mul (contDiff_id.pow 2)).add
    ((passingBump hr).contDiff.mul contDiff_const)).sqrt fun z => (passingRadius_sq_pos hr z).ne'

theorem passingRadius_ends {z : ℝ} (hz : 3 * r / 4 ≤ |z|) : passingRadius hr z = |z| := by
  simp [passingRadius, passingBump_eq_zero hr hz, Real.sqrt_sq_eq_abs]

theorem passingRadius_le {z : ℝ} (hz : |z| ≤ r) : passingRadius hr z ≤ r := by
  rw [passingRadius, Real.sqrt_le_left hr.le]
  have h1 : z ^ 2 ≤ r ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hr])
  have h2 : (r / 8) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hb := (passingBump hr).nonneg (x := z)
  have hb' := (passingBump hr).le_one (x := z)
  nlinarith

/-- A path given by radius and angle. -/
theorem isPassing_polar {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hends : ∀ z : ℝ, 3 * r / 4 ≤ |z| → exp (θ z * I) = if 0 < z then 1 else -1) :
    IsPassing r fun z => passingRadius hr z * exp (θ z * I) where
  contDiff := (ofRealCLM.contDiff.comp (contDiff_passingRadius hr)).mul
    ((ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp
  ends z hz := by
    rw [passingRadius_ends hr hz, hends z hz]
    rcases lt_or_ge 0 z with h | h
    · simp [h, abs_of_pos h]
    · simp [not_lt.2 h, abs_of_nonpos h]
  norm_le z hz := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (passingRadius_pos hr z)]
    linarith [passingRadius_le hr hz]
  ne_zero z := mul_ne_zero (by simpa using (passingRadius_pos hr z).ne') (exp_ne_zero _)

/-- Paths at the same radius whose angles agree near the ends are joined. -/
theorem passingJoined_polar {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (hends : ∀ z : ℝ, 3 * r / 4 ≤ |z| →
      θ' z = θ z ∧ exp (θ z * I) = if 0 < z then 1 else -1) :
    PassingJoined r (fun z => passingRadius hr z * exp (θ z * I))
      fun z => passingRadius hr z * exp (θ' z * I) :=
  .rel _ _ ⟨fun s z => passingRadius hr z * exp (((1 - s) * θ z + s * θ' z : ℝ) * I),
    (ofRealCLM.contDiff.comp ((contDiff_passingRadius hr).comp contDiff_snd)).mul
      ((ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
        (contDiff_fst.mul (hθ'.comp contDiff_snd)))).mul contDiff_const).cexp,
    fun s _ => isPassing_polar hr
      ((contDiff_const.mul hθ).add (contDiff_const.mul hθ')) fun z hz => by
        rw [(hends z hz).1, ← add_mul, sub_add_cancel, one_mul]
        exact (hends z hz).2,
    funext fun z => by simp, funext fun z => by simp⟩

/-- The step of an angle from one end to the other, strictly inside in the middle. -/
private def sideStep (r z : ℝ) : ℝ := smoothTransition ((z + 3 * r / 4) / (3 * r / 2))

private theorem contDiff_sideStep : ContDiff ℝ ∞ (sideStep r) :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

include hr in
private theorem sideStep_ends {z : ℝ} (hz : 3 * r / 4 ≤ |z|) :
    sideStep r z = if 0 < z then 1 else 0 := by
  split_ifs with h
  · rw [abs_of_pos h] at hz
    exact smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  · rw [abs_of_nonpos (not_lt.1 h)] at hz
    exact smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

include hr in
private theorem sideStep_mem {z : ℝ} (hz : |z| < 3 * r / 4) : sideStep r z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  refine ⟨smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)), ?_⟩
  have h := smoothTransition.pos_of_pos (x := 1 - (z + 3 * r / 4) / (3 * r / 2))
    (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith)))
  rw [smoothTransition_one_sub] at h
  exact sub_pos.1 h

include hr in
private theorem exp_side_ends {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℝ} (hz : 3 * r / 4 ≤ |z|) :
    exp ((π * (1 - ε * sideStep r z) : ℝ) * I) = if 0 < z then 1 else -1 := by
  rw [sideStep_ends hr hz]
  rcases hε with rfl | rfl <;> split_ifs <;> push_cast <;> norm_num [exp_pi_mul_I]
  rw [show (π : ℂ) * 2 * I = 2 * π * I by ring, exp_two_pi_mul_I]

/-- Passing on a side is joined to the path of that half of the plane given by radius and angle. -/
private theorem passingJoined_side {σ ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hσ : 0 < ε * σ)
    (hσr : |σ| ≤ r) :
    PassingJoined r (sidePath hr σ)
      fun z => passingRadius hr z * exp ((π * (1 - ε * sideStep r z) : ℝ) * I) := by
  set θ : ℝ → ℝ := fun z => π * (1 - ε * sideStep r z)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_sideStep))
  have hP := isPassing_polar hr hθ fun z hz => exp_side_ends hr hε hz
  set P : ℝ → ℂ := fun z => passingRadius hr z * exp (θ z * I)
  have hs : ContDiff ℝ ∞ (sidePath hr σ) :=
    ofRealCLM.contDiff.add ((ofRealCLM.contDiff.comp
      (contDiff_const.mul (passingBump hr).contDiff)).mul contDiff_const)
  have hse : ∀ z : ℝ, 3 * r / 4 ≤ |z| → sidePath hr σ z = z := fun z hz => by
    simp [sidePath, passingBump_eq_zero hr hz]
  have him : ∀ z, |z| < 3 * r / 4 → 0 < ε * (P z).im := fun z hz => by
    obtain ⟨h0, h1⟩ := sideStep_mem hr hz
    have hR := passingRadius_pos hr z
    have hsin : 0 < Real.sin (π * sideStep r z) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
        (by nlinarith [Real.pi_pos])
    have : (P z).im = passingRadius hr z * Real.sin (θ z) := by
      simp [P, mul_im, exp_ofReal_mul_I_im]
    rw [this, show θ z = π - ε * (π * sideStep r z) by ring, Real.sin_pi_sub]
    rcases hε with rfl | rfl
    · simpa using mul_pos hR hsin
    · simpa using mul_pos hR hsin
  refine .rel _ _ ⟨fun s z => (1 - s : ℝ) • sidePath hr σ z + s • P z,
    ((contDiff_const.sub contDiff_fst).smul (hs.comp contDiff_snd)).add
      (contDiff_fst.smul (hP.contDiff.comp contDiff_snd)), fun s hs' => ?_, by simp, by simp [P, θ]⟩
  refine ⟨(hs.const_smul (1 - s)).add (hP.contDiff.const_smul s), fun z hz => ?_, fun z hz => ?_,
    fun z => ?_⟩ <;> beta_reduce
  · rw [hse z hz, hP.ends z hz, ← add_smul, sub_add_cancel, one_smul]
  · have hb : |σ * passingBump hr z| ≤ r := by
      rw [abs_mul, abs_of_nonneg (passingBump hr).nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg σ) (passingBump hr).le_one).trans hσr
    have h1 : ‖sidePath hr σ z‖ ≤ 2 * r := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs] at hb ⊢
      rw [← abs_mul] at *
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hs'.2), abs_of_nonneg hs'.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs'.2),
      mul_le_mul_of_nonneg_left (hP.norm_le z hz) hs'.1]
  · rcases lt_or_ge |z| (3 * r / 4) with hz | hz
    · intro e
      have h := congrArg (fun w : ℂ => ε * w.im) e
      simp [sidePath, mul_add] at h
      rcases eq_or_lt_of_le hs'.1 with h0 | h0
      · have := mul_pos hσ (passingBump_pos hr hz)
        subst h0
        nlinarith
      · nlinarith [mul_pos h0 (him z hz),
          mul_nonneg (sub_nonneg.2 hs'.2) (mul_pos hσ (passingBump_pos hr hz)).le]
    · rw [hse z hz, hP.ends z hz, ← add_smul, sub_add_cancel, one_smul]
      exact ofReal_ne_zero.2 fun e => by rw [e, abs_zero] at hz; linarith

private theorem contDiff_waitAngle : ContDiff ℝ ∞ (waitAngle r) :=
  contDiff_const.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

include hr in
private theorem waitAngle_ends {z : ℝ} (hz : 3 * r / 4 ≤ |z|) :
    waitAngle r z = π * (1 - sideStep r z) := by
  rw [sideStep_ends hr hz, waitAngle]
  split_ifs with h
  · rw [abs_of_pos h] at hz
    rw [smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  · rw [abs_of_nonpos (not_lt.1 h)] at hz
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

theorem isPassing_waitPath : IsPassing r (waitPath hr) :=
  isPassing_polar hr contDiff_waitAngle fun z hz => by
    rw [waitAngle_ends hr hz]
    simpa using exp_side_ends hr (ε := 1) (.inl rfl) hz

/-- Passing on the positive side is joined to waiting. -/
theorem passingJoined_waitPath {σ : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r) :
    PassingJoined r (sidePath hr σ) (waitPath hr) :=
  .trans _ _ _ (passingJoined_side hr (ε := 1) (.inl rfl) (by simpa using hσ)
      (by rwa [abs_of_pos hσ]))
    (passingJoined_polar hr
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_sideStep)))
      contDiff_waitAngle fun z hz =>
        ⟨by simpa using waitAngle_ends hr hz, exp_side_ends hr (.inl rfl) hz⟩)

/-- In the middle the path waits. -/
theorem waitPath_middle {z : ℝ} (hz : |z| ≤ r / 4) : waitPath hr z = ((-(r / 8) : ℝ) : ℂ) := by
  rw [waitPath, passingRadius, passingBump_eq_one hr hz, waitAngle,
    smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 hz).2]) (by linarith))]
  simp [Real.sqrt_sq (by linarith : 0 ≤ r / 8), exp_pi_mul_I]

/-- In the middle the loop is that of a clasp. -/
theorem loopPath_middle {z : ℝ} (hz : |z| ≤ r / 4) :
    loopPath hr z = ((r / 8 : ℝ) : ℂ) * PlaneMotion.twistDiff (z / (r / 8) + 1 / 2) := by
  rw [loopPath, waitPath_middle hr hz]
  push_cast
  ring

/-- Away from the middle the loop waits. -/
theorem loopPath_outside {z : ℝ} (hz : r / 16 ≤ |z|) : loopPath hr z = waitPath hr z := by
  have : z / (r / 8) + 1 / 2 ∉ Ioo (0 : ℝ) 1 := by
    rintro ⟨h1, h2⟩
    have h3 : |z / (r / 8)| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos (by linarith : 0 < r / 8), div_lt_iff₀ (by linarith)] at h3
    linarith
  rw [loopPath, (PlaneMotion.diff_ends this).2, neg_neg, mul_one]

include hr in
private theorem exp_turn {z : ℝ} (hz : r / 16 ≤ |z|) :
    exp ((2 * π * smoothTransition (z / (r / 8) + 1 / 2) : ℝ) * I) = 1 := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz
    rw [smoothTransition.one_of_one_le, mul_one]
    · push_cast
      exact exp_two_pi_mul_I
    · have : 1 / 2 ≤ z / (r / 8) := (le_div_iff₀ (by linarith)).2 (by linarith)
      linarith
  · rw [abs_of_neg h] at hz
    rw [smoothTransition.zero_of_nonpos]
    · simp
    · have : z / (r / 8) ≤ -(1 / 2) := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith

/-- Passing on the negative side is joined to the loop. -/
theorem passingJoined_loopPath {σ : ℝ} (hσ : σ < 0) (hσr : -r ≤ σ) :
    PassingJoined r (sidePath hr σ) (loopPath hr) := by
  set τ : ℝ → ℝ := fun z => 2 * π * smoothTransition (z / (r / 8) + 1 / 2)
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.div_const _).add contDiff_const))
  refine .trans _ _ _ (passingJoined_side hr (ε := -1) (.inr rfl) (by linarith)
    (by rw [abs_of_neg hσ]; linarith)) (.trans _ _ _ (passingJoined_polar hr
      (θ' := fun z => waitAngle r z + τ z)
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_sideStep)))
      (contDiff_waitAngle.add hτ) fun z hz => ⟨?_, exp_side_ends hr (.inr rfl) hz⟩) ?_)
  · rw [waitAngle_ends hr hz, sideStep_ends hr hz]
    simp only [τ]
    split_ifs with h
    · rw [abs_of_pos h] at hz
      rw [smoothTransition.one_of_one_le]
      · ring
      · have : 1 / 2 ≤ z / (r / 8) := (le_div_iff₀ (by linarith)).2 (by linarith)
        linarith
    · rw [abs_of_nonpos (not_lt.1 h)] at hz
      rw [smoothTransition.zero_of_nonpos]
      · ring
      · have : z / (r / 8) ≤ -(1 / 2) := (div_le_iff₀ (by linarith)).2 (by linarith)
        linarith
  -- the round loop becomes the loop of the clasp
  set T : ℝ → ℝ → ℂ := fun s z =>
    ((s / 4 : ℝ) : ℂ) + ((1 - s / 4 : ℝ) : ℂ) * exp (τ z * I)
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖T s z‖ ≤ 1 ∧ T s z ≠ 0 := fun s hs z => by
    have h1 : ‖((s / 4 : ℝ) : ℂ)‖ = s / 4 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    have h2 : ‖((1 - s / 4 : ℝ) : ℂ) * exp (τ z * I)‖ = 1 - s / 4 := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [hs.2])]
    refine ⟨(norm_add_le _ _).trans (by linarith), fun e => ?_⟩
    have := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg, h1, h2] at this
    linarith [hs.2]
  refine .rel _ _ ⟨fun s z => waitPath hr z * T s z,
    ((isPassing_waitPath hr).contDiff.comp contDiff_snd).mul
      ((ofRealCLM.contDiff.comp (contDiff_fst.div_const 4)).add
        ((ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_fst.div_const 4))).mul
          ((ofRealCLM.contDiff.comp (hτ.comp contDiff_snd)).mul contDiff_const).cexp)),
    fun s hs => ?_, funext fun z => ?_, funext fun z => ?_⟩
  · refine ⟨(isPassing_waitPath hr).contDiff.mul ((contDiff_const).add
      (contDiff_const.mul ((ofRealCLM.contDiff.comp hτ).mul contDiff_const).cexp)),
      fun z hz => ?_, fun z hz => ?_,
      fun z => mul_ne_zero ((isPassing_waitPath hr).ne_zero z) (hT s hs z).2⟩ <;> beta_reduce
    · have h1 : exp (τ z * I) = 1 := exp_turn hr (by linarith)
      rw [(isPassing_waitPath hr).ends z hz, show T s z = 1 by simp [T, h1], mul_one]
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hT s hs z).1).trans
        ((isPassing_waitPath hr).norm_le z hz)
  · simp [T, waitPath, add_mul, exp_add, mul_assoc]
  · simp only [T, loopPath, PlaneMotion.twistDiff, τ]
    push_cast
    ring

end Canon.SlabTangle
