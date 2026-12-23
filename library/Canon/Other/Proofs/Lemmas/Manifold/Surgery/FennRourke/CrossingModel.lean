import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A full twist of two crossing strands

Two straight strands through the cylinder of a full twist, one tilted against the other, are after
the twist deformed within the cylinder, and without meeting, to strands with the same horizontal
shadow that pass each other on the opposite sides.

## Main definitions

* `Canon.CrossingModel.between`: the family of differences of the two strands.
* `Canon.CrossingModel.point`: a point of the cylinder in the coordinates of either handedness.

## Main results

* `Canon.CrossingModel.fullTwist_point`
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The difference of the straight strands at the height `z`. -/
def straight (z : ℝ) : ℂ := ⟨1, z / 2⟩

/-- The first coordinate of the difference of the switched strands. -/
def side (z : ℝ) : ℝ := 1 - 2 * smoothTransition (2 - 4 * z ^ 2)

/-- The difference of the switched strands. -/
def switched (z : ℝ) : ℂ := ⟨side z, z / 2⟩

/-- A logarithm of the twisted difference. -/
def logTwisted (z : ℝ) : ℂ :=
  Complex.log (straight z) + ((-(2 * π * smoothTransition ((z + 1) / 2)) : ℝ) : ℂ) * Complex.I

/-- The logarithm of the switched difference that continues the one of the twisted. -/
def logSwitched (z : ℝ) : ℂ := Complex.log (-switched z) - (π : ℂ) * Complex.I

/-- The family of differences from the twisted strands to the switched ones. -/
def between (u z : ℝ) : ℂ :=
  Complex.exp ((1 - u : ℝ) * logTwisted z + (u : ℝ) * logSwitched z)

lemma side_zero : side 0 = -1 := by
  rw [side, smoothTransition.one_of_one_le (by norm_num)]; norm_num

lemma side_of_one_le {z : ℝ} (hz : 1 ≤ |z|) : side z = 1 := by
  rw [side, smoothTransition.zero_of_nonpos (by nlinarith [sq_abs z])]; norm_num

lemma switched_eq_straight {z : ℝ} (hz : 1 ≤ |z|) : switched z = straight z := by
  rw [switched, straight, side_of_one_le hz]

lemma straight_mem_slitPlane (z : ℝ) : straight z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (.inl one_pos)

lemma neg_switched_mem_slitPlane (z : ℝ) : -switched z ∈ Complex.slitPlane := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact Complex.mem_slitPlane_iff.2 (.inl (by simp [switched, side_zero]))
  · exact Complex.mem_slitPlane_iff.2 (.inr (by simp [switched, hz]))

lemma contDiff_straight : ContDiff ℝ ∞ straight :=
  Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk (contDiff_id.div_const 2))

lemma contDiff_switched : ContDiff ℝ ∞ switched :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))))).prodMk
        (contDiff_id.div_const 2))

lemma contDiff_clog_comp {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h : ∀ z, f z ∈ Complex.slitPlane) :
    ContDiff ℝ ∞ fun z => Complex.log (f z) :=
  contDiff_iff_contDiffAt.2 fun z =>
    ((Complex.contDiffAt_log (h z)).restrict_scalars ℝ).comp z hf.contDiffAt

lemma contDiff_between : ContDiff ℝ ∞ fun p : ℝ × ℝ => between p.1 p.2 := by
  have h₁ : ContDiff ℝ ∞ logTwisted :=
    (contDiff_clog_comp contDiff_straight straight_mem_slitPlane).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const 2))).neg)).mul contDiff_const)
  have h₂ : ContDiff ℝ ∞ logSwitched :=
    (contDiff_clog_comp contDiff_switched.neg neg_switched_mem_slitPlane).sub contDiff_const
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
    (h₁.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (h₂.comp contDiff_snd))).cexp

lemma between_zero (z : ℝ) : between 0 z = straight z *
    Complex.exp (((-(2 * π * smoothTransition ((z + 1) / 2)) : ℝ) : ℂ) * Complex.I) := by
  have : straight z ≠ 0 := Complex.slitPlane_ne_zero (straight_mem_slitPlane z)
  simp [between, logTwisted, Complex.exp_add, Complex.exp_log this]

lemma exp_logSwitched (z : ℝ) : Complex.exp (logSwitched z) = switched z := by
  rw [logSwitched, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero
    (neg_switched_mem_slitPlane z)), Complex.exp_pi_mul_I]
  simp

lemma between_one (z : ℝ) : between 1 z = switched z := by
  simp [between, exp_logSwitched]

/-- Away from the middle the logarithms agree. -/
lemma logTwisted_eq {z : ℝ} (hz : 1 ≤ |z|) : logTwisted z = logSwitched z := by
  have hre : (straight z).re = 1 := rfl
  refine Complex.ext ?_ ?_
  · simp [logTwisted, logSwitched, Complex.log_re, switched_eq_straight hz]
  rcases le_abs'.1 hz with h | h
  · simp [logTwisted, logSwitched, Complex.log_im, switched_eq_straight hz,
      smoothTransition.zero_of_nonpos (show (z + 1) / 2 ≤ 0 by linarith),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := straight z)
        (show z / 2 < 0 by linarith)]
  · simp [logTwisted, logSwitched, Complex.log_im, switched_eq_straight hz,
      smoothTransition.one_of_one_le (show 1 ≤ (z + 1) / 2 by linarith),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := straight z)
        (show 0 < z / 2 by linarith)]
    ring

lemma between_eq_straight (u : ℝ) {z : ℝ} (hz : 1 ≤ |z|) : between u z = straight z := by
  rw [between, logTwisted_eq hz, ← add_mul, ← Complex.ofReal_add, sub_add_cancel,
    Complex.ofReal_one, one_mul, exp_logSwitched, switched_eq_straight hz]

lemma between_ne_zero (u z : ℝ) : between u z ≠ 0 := Complex.exp_ne_zero _

lemma sq_norm_straight_le {z : ℝ} (hz : |z| ≤ 2) :
    ‖straight z‖ ^ 2 ≤ 2 ∧ ‖switched z‖ ^ 2 ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h0 := smoothTransition.nonneg (2 - 4 * z ^ 2)
  have h3 := smoothTransition.le_one (2 - 4 * z ^ 2)
  simp only [Complex.sq_norm, Complex.normSq_apply, straight, switched, side]
  constructor <;> nlinarith

/-- The strands stay inside the cylinder of radius one. -/
lemma norm_between_lt {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : |z| ≤ 2) :
    ‖between u z‖ < 2 := by
  obtain ⟨h1, h2⟩ := sq_norm_straight_le hz
  have hs : ∀ w : ℂ, w ≠ 0 → ‖w‖ ^ 2 ≤ 2 → Real.log ‖w‖ < Real.log 2 := fun w hw h =>
    Real.log_lt_log (norm_pos_iff.2 hw) (by nlinarith [norm_nonneg w])
  have a := hs _ (Complex.slitPlane_ne_zero (straight_mem_slitPlane z)) h1
  have b := hs _ (neg_ne_zero.1 (Complex.slitPlane_ne_zero (neg_switched_mem_slitPlane z))) h2
  rw [between, Complex.norm_exp, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_lt_exp]
  simp [logTwisted, logSwitched, Complex.log_re]
  rcases hu.1.eq_or_lt with rfl | h0
  · simpa using a
  · nlinarith [mul_lt_mul_of_pos_left b h0,
      mul_le_mul_of_nonneg_left a.le (sub_nonneg.2 hu.2)]

/-- The point at the height `z` over `P`, in coordinates of the handedness `-m`. -/
def point (m : ℤ) (P : ℂ) (z : ℝ) : E := !₂[P.re, -(m : ℝ) * P.im, z]

lemma point_apply_two (m : ℤ) (P : ℂ) (z : ℝ) : point m P z 2 = z := by simp [point]

lemma contDiff_point {m : ℤ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → ℂ}
    {z : X → ℝ} (hP : ContDiff ℝ ∞ P) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun x => point m (P x) (z x) :=
  contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [point]
    exacts [Complex.reCLM.contDiff.comp hP,
      (contDiff_const.mul (Complex.imCLM.contDiff.comp hP)).neg, hz]

lemma radius_point {m : ℤ} (hm : m = 1 ∨ m = -1) (P : ℂ) (z : ℝ) :
    point m P z 0 ^ 2 + point m P z 1 ^ 2 = ‖P‖ ^ 2 := by
  rcases hm with rfl | rfl <;> simp [point, Complex.sq_norm, Complex.normSq_apply] <;> ring

/-- In either handedness the twist of the sign opposite to it turns the plane clockwise. -/
lemma fullTwist_point {m : ℤ} (hm : m = 1 ∨ m = -1) {P : ℂ} (hP : ‖P‖ < 1) (z : ℝ) :
    fullTwist m (point m P z) = point m
      (P * Complex.exp (((-(2 * π * smoothTransition ((z + 1) / 2)) : ℝ) : ℂ) * Complex.I)) z := by
  have hr : point m P z 0 ^ 2 + point m P z 1 ^ 2 < 1 := by
    rw [radius_point hm]; nlinarith [norm_nonneg P]
  rw [fullTwist, if_pos hr]
  simp only [rotateVertical, point, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rcases hm with rfl | rfl <;> ext j <;> fin_cases j <;> simp <;> ring

end Canon.CrossingModel
