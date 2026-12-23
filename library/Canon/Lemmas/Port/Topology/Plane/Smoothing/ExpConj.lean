import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Topology.Plane.Smoothing.RegularPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
# Maps of the plane in logarithmic coordinates

A map of the plane that commutes with the translation by `2πi` and is the identity far to the left
is the same as a map of the plane fixing a neighbourhood of the origin, by the exponential. The
translations of the imaginary part by a periodic amount give the twists of the plane.

## Main definitions

* `Port.expConj T`: the map `exp ∘ T ∘ log`.
* `Port.twistLog μ v`: the shear of logarithmic coordinates whose conjugate is a twist.
-/

noncomputable section

open Complex Set Filter Function
open scoped Topology Real ContDiff

namespace Port

/-- The map of the plane given in logarithmic coordinates by `T`, fixing the origin. -/
def expConj (T : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 0 else exp (T (log z))

/-- A map of logarithmic coordinates: it commutes with the period of the exponential and is the
identity far to the left. -/
structure IsShiftMap (T : ℂ → ℂ) : Prop where
  shift : ∀ u, T (u + 2 * π * I) = T u + 2 * π * I
  eq_self : ∃ c : ℝ, ∀ u : ℂ, u.re ≤ c → T u = u

namespace IsShiftMap

variable {T : ℂ → ℂ} (h : IsShiftMap T)
include h

/-- A shift map commutes with all multiples of the period. -/
lemma shift_int (u : ℂ) (n : ℤ) : T (u + n * (2 * π * I)) = T u + n * (2 * π * I) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show u + ((k + 1 : ℤ) : ℂ) * (2 * π * I) = u + (k : ℤ) * (2 * π * I) + 2 * π * I by
      push_cast; ring, h.shift, ih]
    push_cast; ring
  | pred k ih =>
    have := h.shift (u + ((-k - 1 : ℤ) : ℂ) * (2 * π * I))
    rw [show u + ((-k - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I = u + (-k : ℤ) * (2 * π * I) by
      push_cast; ring, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- The conjugate by the exponential on an exponential. -/
lemma expConj_exp (u : ℂ) : expConj T (exp u) = exp (T u) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero u))
  rw [expConj, if_neg (exp_ne_zero u), hn, h.shift_int, exp_periodic.int_mul n]

/-- The conjugate by the exponential is the identity near zero. -/
lemma exists_eventually_eq_self : ∀ᶠ z in 𝓝 (0 : ℂ), expConj T z = z := by
  obtain ⟨c, hc⟩ := h.eq_self
  filter_upwards [Metric.ball_mem_nhds 0 (Real.exp_pos c)] with z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [expConj]
  rw [expConj, if_neg hz0, hc, exp_log hz0]
  rw [log_re, Real.log_le_iff_le_exp (norm_pos_iff.2 hz0)]
  exact (mem_ball_zero_iff.1 hz).le

/-- The conjugate by the exponential near a point through a logarithm there. -/
lemma eventuallyEq_comp_log {ψ : ℂ → ℂ} {z : ℂ} (hψ : ∀ᶠ y in 𝓝 z, exp (ψ y) = y) :
    expConj T =ᶠ[𝓝 z] fun y => exp (T (ψ y)) :=
  hψ.mono fun y hy => by
    show expConj T y = exp (T (ψ y))
    conv_lhs => rw [← hy]
    exact h.expConj_exp _

/-- The conjugate by the exponential is continuous. -/
lemma continuous (hT : Continuous T) : Continuous (expConj T) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_id.congr (h.exists_eventually_eq_self.mono fun _ e => e.symm)
  obtain ⟨ψ, hψ, -, -, hr⟩ := (IsRegularAt.exp (log z)).exists_inverse
  rw [exp_log hz] at hψ hr
  exact ((continuous_exp.comp hT).continuousAt.comp hψ.continuousAt).congr
    (h.eventuallyEq_comp_log hr).symm

/-- Regularity passes to the conjugate at an exponential. -/
lemma isRegularAt_exp {u : ℂ} (hT : IsRegularAt T u) : IsRegularAt (expConj T) (exp u) := by
  obtain ⟨ψ, hψ, hψu, -, hr⟩ := (IsRegularAt.exp u).exists_inverse
  have h1 : IsRegularAt (exp ∘ T) (ψ (exp u)) := hψu.symm ▸ (IsRegularAt.exp _).comp hT
  exact (h1.comp hψ).congr_of_eventuallyEq (h.eventuallyEq_comp_log hr)

/-- The conjugate of a regular shift map is regular everywhere. -/
lemma isRegularAt (hT : ∀ u, IsRegularAt T u) (z : ℂ) : IsRegularAt (expConj T) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact IsRegularAt.id.congr_of_eventuallyEq h.exists_eventually_eq_self
  exact exp_log hz ▸ h.isRegularAt_exp (hT (log z))

/-- The conjugate of a bijective shift map is bijective. -/
lemma bijective (hT : Bijective T) : Bijective (expConj T) := by
  constructor
  · intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]
    · simp [expConj, ha, hb] at hab
      exact absurd hab.symm (exp_ne_zero _)
    · simp [expConj, ha, hb] at hab
    · rw [← exp_log ha, ← exp_log hb, h.expConj_exp, h.expConj_exp] at hab
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hab
      rw [← h.shift_int] at hn
      rw [← exp_log ha, ← exp_log hb, hT.1 hn, exp_periodic.int_mul n]
  · intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp [expConj]⟩
    obtain ⟨u, hu⟩ := hT.2 (log w)
    exact ⟨exp u, by rw [h.expConj_exp, hu, exp_log hw]⟩

/-- A bijective continuous map of logarithmic coordinates gives a homeomorphism of the plane. -/
def homeomorph (hT : Continuous T) (hb : Bijective T) : ℂ ≃ₜ ℂ :=
  (Equiv.ofBijective _ (h.bijective hb)).toHomeomorphOfContinuousOpen (h.continuous hT) fun _ hO =>
    isOpen_image_of_continuousOn_injOn hO (h.continuous hT).continuousOn (h.bijective hb).1.injOn

/-- The homeomorphism of a shift map is its conjugate by the exponential. -/
@[simp]
lemma homeomorph_apply (hT : Continuous T) (hb : Bijective T) (z : ℂ) :
    h.homeomorph hT hb z = expConj T z := rfl

end IsShiftMap

/-- The shear of logarithmic coordinates moving the imaginary part `θ` by `μ r * v θ` on the line
with real part `r`. -/
def twistLog (μ v : ℝ → ℝ) (u : ℂ) : ℂ := u + (μ u.re * v u.im : ℝ) * I

variable {μ v : ℝ → ℝ}

/-- Twisting keeps the real part. -/
lemma twistLog_re (u : ℂ) : (twistLog μ v u).re = u.re := by simp [twistLog]

/-- The imaginary part of a twisted point. -/
lemma twistLog_im (u : ℂ) : (twistLog μ v u).im = u.im + μ u.re * v u.im := by simp [twistLog]

/-- A periodic twist is a shift map. -/
lemma isShiftMap_twistLog (hv : Periodic v (2 * π)) {c : ℝ} (hμ : ∀ r ≤ c, μ r = 0) :
    IsShiftMap (twistLog μ v) := by
  refine ⟨fun u => ?_, c, fun u hu => ?_⟩
  · apply Complex.ext <;> simp [twistLog_re, twistLog_im, hv u.im, add_right_comm]
  · simp [twistLog, hμ _ hu]

/-- A continuous twist is continuous. -/
lemma continuous_twistLog (hμ : Continuous μ) (hv : Continuous v) : Continuous (twistLog μ v) :=
  continuous_id.add ((continuous_ofReal.comp ((hμ.comp continuous_re).mul
    (hv.comp continuous_im))).mul continuous_const)

/-- A twist by a circle homeomorphism is bijective. -/
lemma bijective_twistLog (hv : Continuous v) (hp : Periodic v (2 * π))
    (hmono : StrictMono fun θ => θ + v θ) (hμ : ∀ r, μ r ∈ Icc (0 : ℝ) 1) :
    Bijective (twistLog μ v) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hp.isBounded_of_continuous
    Real.two_pi_pos.ne' hv)
  have hC' : ∀ θ, |v θ| ≤ C := fun θ => hC _ (mem_range_self θ)
  have hfib : ∀ r, StrictMono (fun θ => θ + μ r * v θ) ∧
      Surjective (fun θ => θ + μ r * v θ) := fun r => by
    obtain ⟨h0, h1⟩ := hμ r
    have hb : ∀ θ, |μ r * v θ| ≤ C := fun θ => by
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hC' θ)
    refine ⟨fun a b hab => ?_, Continuous.surjective (by fun_prop) ?_ ?_⟩
    · have := hmono hab
      rcases h0.eq_or_lt with e | e
      · simp only [← e]; linarith
      · show a + μ r * v a < b + μ r * v b
        nlinarith [mul_lt_mul_of_pos_left this e,
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hab.le)]
    · exact tendsto_atTop_mono (fun θ => by simp only [id_eq]; linarith [(abs_le.1 (hb θ)).1])
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -C)))
    · exact tendsto_atBot_mono (fun θ => by simp only [id_eq]; linarith [(abs_le.1 (hb θ)).2])
        (tendsto_id.atBot_add (tendsto_const_nhds (x := C)))
  refine ⟨fun a b hab => ?_, fun w => ?_⟩
  · have hre : a.re = b.re := by simpa [twistLog_re] using congrArg re hab
    refine Complex.ext hre ((hfib a.re).1.injective ?_)
    have := congrArg im hab
    simp only [twistLog_im] at this
    rwa [← hre] at this
  · obtain ⟨θ, hθ⟩ := (hfib w.re).2 w.im
    exact ⟨⟨w.re, θ⟩, Complex.ext (twistLog_re _) ((twistLog_im _).trans hθ)⟩

/-- A smooth twist with positive derivative is regular. -/
lemma isRegularAt_twistLog (hμ : ContDiff ℝ ∞ μ) (hv : ContDiff ℝ ∞ v) {u : ℂ}
    (hd : 0 < 1 + μ u.re * deriv v u.im) : IsRegularAt (twistLog μ v) u := by
  have hs : ContDiff ℝ ∞ (twistLog μ v) := contDiff_id.add ((ofRealCLM.contDiff.comp
    ((hμ.comp reCLM.contDiff).mul (hv.comp imCLM.contDiff))).mul contDiff_const)
  have h1 : HasFDerivAt (fun u : ℂ => μ u.re * v u.im)
      (μ u.re • (deriv v u.im • imCLM) + v u.im • (deriv μ u.re • reCLM)) u :=
    ((hμ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt u reCLM.hasFDerivAt).mul
      ((hv.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt u imCLM.hasFDerivAt)
  have h2 := (hasFDerivAt_id u).add ((ofRealCLM.hasFDerivAt.comp u h1).mul_const I)
  refine .of_injective rfl hs.contDiffAt ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
  rw [show fderiv ℝ (twistLog μ v) u = _ from h2.fderiv] at hw
  have hre := congrArg re hw
  have him := congrArg im hw
  simp at hre him
  refine Complex.ext hre ?_
  simp only [hre, mul_zero, add_zero] at him
  have : w.im * (1 + μ u.re * deriv v u.im) = 0 := by linear_combination him
  exact (mul_eq_zero.1 this).resolve_right hd.ne'

end Port
