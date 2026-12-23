/-
An arc across an annulus, its image under a Dehn twist, and the isotopy to any Dehn twist.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.PlaneTwist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The arcs of the twist

The cylinder over the circle is the annulus between the radii `1` and `2`, through
`(u, w) ↦ (1 + u) w`.  The Dehn twist whose angle is linear in the square of the radius grows
from `0` to `2π` counterclockwise, so it is a positive one; it sends the segment from `1` to `2`
to a smooth arc that meets it only in the two ends, there in other directions.  Inside the
annulus it is isotopic to every positive Dehn twist, fixing the two circles.

## Main definitions

* `ShortProofs.TuraevViroExtended.linearDehnTwist`: the Dehn twist with linear angle.
* `ShortProofs.TuraevViroExtended.twistArc`: the segment and its image.

## Main results

* `ShortProofs.TuraevViroExtended.twistArc_meet`: the arcs meet only in their ends, at angles.
* `ShortProofs.TuraevViroExtended.exists_annulus_isotopy`: the isotopy to a Dehn twist.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The closed annulus between the radii `1` and `2`. -/
def twistAnnulus : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

/-- The angle of the twist: linear in the square `t` of the radius, from `0` to `2π`. -/
def dehnAngle (t : ℝ) : ℝ := 2 * Real.pi * ((t - 1) / 3)

/-- The angle of the twist is smooth. -/
theorem contDiff_dehnAngle : ContDiff ℝ ∞ dehnAngle :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)

/-- The family of twists by multiples of the linear angle. -/
def dehnPath (p : ℝ × ℂ) : ℂ :=
  planeTwist 0 (p.1 • dehnAngle) p.2

/-- The family is smooth. -/
theorem contDiff_dehnPath : ContDiff ℝ ∞ dehnPath :=
  contDiff_planeTwist_smul 0 contDiff_dehnAngle

/-- The twist by the opposite multiple is the inverse. -/
theorem dehnPath_inverse (s : ℝ) (z : ℂ) :
    dehnPath (-s, dehnPath (s, z)) = z ∧ dehnPath (s, dehnPath (-s, z)) = z := by
  simp only [dehnPath, neg_smul]
  exact ⟨planeTwist_neg _ _ _, planeTwist_neg' _ _ _⟩

/-- **The Dehn twist with linear angle.** -/
def linearDehnTwist : ℂ ≃ₜ ℂ where
  toFun z := dehnPath (1, z)
  invFun z := dehnPath (-1, z)
  left_inv z := (dehnPath_inverse 1 z).1
  right_inv z := (dehnPath_inverse 1 z).2
  continuous_toFun := contDiff_dehnPath.continuous.comp (Continuous.prodMk_right 1)
  continuous_invFun := contDiff_dehnPath.continuous.comp (Continuous.prodMk_right (-1))

/-- The twist is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_linearDehnTwist : PlaneDiffeo.IsOrientedDiffeo linearDehnTwist := by
  obtain ⟨F, hF, hFe⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy contDiff_dehnPath
    (Ψ := fun p => dehnPath (-p.1, p.2))
    (contDiff_dehnPath.comp (contDiff_fst.neg.prodMk contDiff_snd)) dehnPath_inverse
    fun z => by simp [dehnPath, planeTwist]
  rwa [show linearDehnTwist = F from Homeomorph.ext fun z => (hFe z).symm]

/-- The twist turns a point by the angle at its radius. -/
theorem linearDehnTwist_apply (z : ℂ) :
    linearDehnTwist z = Complex.exp ((dehnAngle (‖z‖ ^ 2) : ℂ) * Complex.I) * z := by
  change planeTwist 0 _ z = _
  rw [planeTwist_of_eq (θ := dehnAngle (‖z‖ ^ 2)) (by simp)]
  simp

/-- The twist keeps the annulus. -/
theorem linearDehnTwist_mem_iff (z : ℂ) :
    linearDehnTwist z ∈ twistAnnulus ↔ z ∈ twistAnnulus := by
  simp only [twistAnnulus, mem_ofPred_eq, linearDehnTwist_apply, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The twist fixes the two circles. -/
theorem linearDehnTwist_circle {z : ℂ} (h : ‖z‖ = 1 ∨ ‖z‖ = 2) : linearDehnTwist z = z := by
  rw [linearDehnTwist_apply]
  rcases h with h | h <;> rw [h] <;> norm_num [dehnAngle]

/-- The arc number `k`: the segment from `1` to `2` twisted `k` times. -/
def twistArc (k : Fin 2) (t : ℝ) : ℂ :=
  Complex.exp (((k : ℕ) * dehnAngle ((1 + t) ^ 2) : ℝ) * Complex.I) * ((1 + t : ℝ) : ℂ)

/-- The arc number `0` is the segment. -/
theorem twistArc_zero (t : ℝ) : twistArc 0 t = ((1 + t : ℝ) : ℂ) := by simp [twistArc]

/-- The arc number `1` is the image of the segment. -/
theorem twistArc_one (t : ℝ) : twistArc 1 t = linearDehnTwist (twistArc 0 t) := by
  simp [twistArc, linearDehnTwist_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    -Complex.ofReal_add]

/-- The arcs are smooth. -/
theorem contDiff_twistArc (k : Fin 2) : ContDiff ℝ ∞ (twistArc k) :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_dehnAngle.comp ((contDiff_const.add contDiff_id).pow 2)))).mul contDiff_const)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id))

/-- The tangents of the arcs. -/
theorem hasDerivAt_twistArc (k : Fin 2) (t : ℝ) :
    HasDerivAt (twistArc k) (Complex.exp (((k : ℕ) * dehnAngle ((1 + t) ^ 2) : ℝ) * Complex.I) *
      (1 + (k : ℕ) * ((4 * Real.pi / 3 * (1 + t) ^ 2 : ℝ) : ℂ) * Complex.I)) t := by
  have hx : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have hF : HasDerivAt dehnAngle (2 * Real.pi / 3) ((1 + t) ^ 2) := by
    exact ((((hasDerivAt_id ((1 + t) ^ 2)).sub_const 1).div_const 3).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  have h := (((hF.comp t (hx.fun_pow 2)).const_mul ((k : ℕ) : ℝ)).ofReal_comp.mul_const
    Complex.I).cexp.fun_mul hx.ofReal_comp
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- The arcs are regular. -/
theorem deriv_twistArc_ne_zero (k : Fin 2) (t : ℝ) : deriv (twistArc k) t ≠ 0 := by
  rw [(hasDerivAt_twistArc k t).deriv]
  refine mul_ne_zero (Complex.exp_ne_zero _) fun h => ?_
  simpa [-Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_pow] using congrArg Complex.re h

/-- The arcs start at `1`. -/
theorem twistArc_start (k : Fin 2) : twistArc k 0 = 1 := by simp [twistArc, dehnAngle]

/-- The arcs end at `2`. -/
theorem twistArc_end (k : Fin 2) : twistArc k 1 = 2 := by
  rw [twistArc, show ((k : ℕ) * dehnAngle ((1 + 1) ^ 2) : ℝ) = (k : ℕ) * (2 * Real.pi) by
    norm_num [dehnAngle]]
  push_cast
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  norm_num

/-- The tangents at the ends: their slopes are distinct multiples of one number. -/
theorem deriv_twistArc_ends (k : Fin 2) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    deriv (twistArc k) t = 1 + (k : ℕ) * ((4 * Real.pi / 3 * (1 + t) ^ 2 : ℝ) : ℂ) * Complex.I := by
  have e : Complex.exp (((k : ℕ) * dehnAngle ((1 + t) ^ 2) : ℝ) * Complex.I) = 1 := by
    rcases ht with rfl | rfl
    · simp [dehnAngle]
    · rw [show ((k : ℕ) * dehnAngle ((1 + 1) ^ 2) : ℝ) = (k : ℕ) * (2 * Real.pi) by
        norm_num [dehnAngle]]
      push_cast
      rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [(hasDerivAt_twistArc k t).deriv, e, one_mul]

/-- The arcs cross the two circles, whose tangents at the ends are vertical. -/
theorem twistArc_transversal (k : Fin 2) :
    (deriv (twistArc k) 0).re ≠ 0 ∧ (deriv (twistArc k) 1).re ≠ 0 := by
  rw [deriv_twistArc_ends k (.inl rfl), deriv_twistArc_ends k (.inr rfl)]
  simp [-Complex.ofReal_div, -Complex.ofReal_mul]

/-- Between its ends an arc runs strictly between the two circles. -/
theorem norm_twistArc_mem (k : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 < ‖twistArc k t‖ ∧ ‖twistArc k t‖ < 2 := by
  rw [twistArc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [ht.1])]
  constructor <;> linarith [ht.1, ht.2]

/-- **The two arcs meet only in their ends, in distinct directions.** -/
theorem twistArc_meet (i j : Fin 2) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i s = twistArc j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (twistArc i) s ≠ r • ((1 - 2 * t) • deriv (twistArc j) t) := by
  intro s hs t ht h hne
  have hst : s = t := by
    have := congrArg norm h
    simp only [twistArc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + s by linarith [hs.1]),
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + t by linarith [ht.1])] at this
    linarith
  subst hst
  have hij : i ≠ j := fun e => hne (by rw [e])
  have he : s = 0 ∨ s = 1 := by
    by_contra hs'
    push Not at hs'
    have hne1 : twistArc 1 s ≠ twistArc 0 s := fun e => by
      have hc : Real.cos (dehnAngle ((1 + s) ^ 2)) = 1 := by
        have := congrArg Complex.re e
        simp [twistArc, -Complex.ofReal_add, Complex.mul_re, Complex.exp_ofReal_mul_I_re] at this
        exact mul_right_cancel₀ (by linarith [hs.1] : (1 + s) ≠ 0) (by linarith)
      have h0 := hs.1.lt_of_ne' hs'.1
      have h1 := hs.2.lt_of_ne hs'.2
      have hq : 0 < ((1 + s) ^ 2 - 1) / 3 ∧ ((1 + s) ^ 2 - 1) / 3 < 1 := by
        constructor <;> nlinarith
      have := (Real.cos_eq_one_iff_of_lt_of_lt (x := dehnAngle ((1 + s) ^ 2))
        (by unfold dehnAngle; nlinarith [Real.pi_pos])
        (by unfold dehnAngle; nlinarith [Real.pi_pos])).1 hc
      unfold dehnAngle at this
      nlinarith [Real.pi_pos]
    fin_cases i <;> fin_cases j
    exacts [hij rfl, hne1 h.symm, hne1 h, hij rfl]
  refine ⟨he, he, fun r _ hr => hij ?_⟩
  have hs2 : (1 - 2 * s) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  rw [smul_comm, smul_right_inj hs2, deriv_twistArc_ends i he, deriv_twistArc_ends j he] at hr
  have hre := congrArg Complex.re hr
  have him := congrArg Complex.im hr
  simp [-Complex.ofReal_div, -Complex.ofReal_mul] at hre him
  subst hre
  refine Fin.ext (Nat.cast_injective (R := ℝ) ?_)
  have : (4 * Real.pi / 3 * (1 + s) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + s := by linarith [hs.1]
    positivity
  exact mul_right_cancel₀ this (by linarith)

/-- **The linear Dehn twist differs from a positive Dehn twist of the annulus by an isotopy**
which fixes the two circles pointwise. -/
theorem exists_annulus_isotopy {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∃ K : ℝ × ℂ → ℂ, Continuous K ∧ (∀ z, K (0, z) = z) ∧
      (∀ z, Complex.exp ((2 * Real.pi * g (‖K (1, z)‖ - 1) : ℝ) * Complex.I) * K (1, z) =
        linearDehnTwist z) ∧
      (∀ s, BijOn (fun z => K (s, z)) twistAnnulus twistAnnulus) ∧
      ∀ s z, ‖z‖ = 1 ∨ ‖z‖ = 2 → K (s, z) = z := by
  set F : ℝ → ℝ := fun t => dehnAngle t - 2 * Real.pi * g (√t - 1) with hF
  have hn : ∀ (f : ℝ → ℝ) (z : ℂ), ‖planeTwist 0 f z‖ = ‖z‖ := fun f z => by
    simpa using norm_planeTwist_sub 0 f z
  refine ⟨fun p => planeTwist 0 (p.1 • F) p.2, ?_, fun z => by simp [planeTwist],
    fun z => ?_, fun s => ?_, fun s z hz => ?_⟩
  · have := contDiff_dehnAngle.continuous
    simp only [planeTwist, Pi.smul_apply, smul_eq_mul, hF]
    fun_prop
  · simp only [hn]
    rw [planeTwist_of_eq (θ := F (‖z‖ ^ 2)) (by simp), linearDehnTwist_apply, sub_zero, zero_add,
      ← mul_assoc, ← Complex.exp_add, hF]
    simp only [Real.sqrt_sq (norm_nonneg z)]
    congr 2
    push_cast
    ring
  · refine ⟨fun z hz => by simpa [twistAnnulus, hn] using hz, fun a _ b _ e => ?_,
      fun z hz => ⟨planeTwist 0 (-(s • F)) z, by simpa [twistAnnulus, hn] using hz,
        planeTwist_neg' _ _ _⟩⟩
    simpa only [planeTwist_neg] using congrArg (planeTwist 0 (-(s • F))) e
  · refine planeTwist_of_eq_zero ?_
    simp only [Pi.smul_apply, sub_zero, Real.sqrt_sq (norm_nonneg z), hF, smul_eq_mul]
    rcases hz with h | h <;> norm_num [h, dehnAngle, h0, h1]

end ShortProofs.TuraevViroExtended
