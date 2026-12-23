/-
A function on the pants of Seifert blocks with one saddle and radial ends.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The height on the base of Seifert blocks

The pants of Seifert blocks are the disc of radius `4` without `0` and `3/4`. The function
`planeHeight` is the logarithmic potential of the two holes away from the ends, and near the ends
it is a constant plus or minus the square of the distance from the core of the solid torus in the
coordinates of the blocks. Its only critical point is the saddle `3/8`.

## Main definitions

* `Manifold3.SeifertBlocks.Sweep.planeHeight`

## Main results

* `Manifold3.SeifertBlocks.Sweep.contDiffAt_planeHeight`
* `Manifold3.SeifertBlocks.Sweep.fderiv_planeHeight_ne_zero`
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3.SeifertBlocks.Sweep

/-- The second hole of the pants. -/
def hole : ℂ := ((3 / 4 : ℝ) : ℂ)

/-- The logarithmic potential of the two holes. -/
def potential (z : ℂ) : ℝ :=
  -(Real.log (‖z‖ ^ 2) + Real.log (‖z - hole‖ ^ 2)) / 2

/-- The height at an inner end, in the squared radius. -/
def innerEnd (n : ℝ) : ℝ :=
  6 - 8 * n / (1 - 8 * n)

/-- The height at the outer end, in the squared radius. -/
def outerEnd (n : ℝ) : ℝ :=
  -6 + (16 - n) / (7 * n - 16)

/-- The cut-off at an inner end, in the squared radius. -/
def innerCut (n : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 64 - n) * (256 / 3))

/-- The cut-off at the outer end, in the squared radius. -/
def outerCut (n : ℝ) : ℝ :=
  Real.smoothTransition ((n - 9) * (4 / 13))

/-- The height on the base. -/
def planeHeight (z : ℂ) : ℝ :=
  potential z + innerCut (‖z‖ ^ 2) * (innerEnd (‖z‖ ^ 2) - potential z) +
    innerCut (‖z - hole‖ ^ 2) * (innerEnd (‖z - hole‖ ^ 2) - potential z) +
    outerCut (‖z‖ ^ 2) * (outerEnd (‖z‖ ^ 2) - potential z)

/-- The distance of the holes. -/
theorem norm_hole : ‖hole‖ = 3 / 4 := by
  rw [hole, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

/-- A point of the pants has positive distance from both holes and radius below `4`. -/
theorem pos_of_mem_domain {z : ℂ} (hz : z ∈ domain) :
    0 < ‖z‖ ∧ 0 < ‖z - hole‖ ∧ ‖z‖ < 4 :=
  ⟨norm_pos_iff.2 fun h => hz.2 (Or.inl h),
    norm_pos_iff.2 fun h => hz.2 (Or.inr (sub_eq_zero.1 h)), mem_ball_zero_iff.1 hz.1⟩

/-- The radii at the two holes add up to at least their distance. -/
theorem three_quarters_le (z : ℂ) : 3 / 4 ≤ ‖z‖ + ‖z - hole‖ := by
  have h := norm_sub_le z (z - hole)
  rwa [sub_sub_cancel, norm_hole] at h

/-- Outside a disc of radius `1/8` the inner cut-off vanishes. -/
theorem innerCut_of_le {n : ℝ} (hn : 1 / 64 ≤ n) : innerCut n = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- Inside a disc of radius `1/16` the inner cut-off is one. -/
theorem innerCut_of_ge {n : ℝ} (hn : n ≤ 1 / 256) : innerCut n = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Inside the disc of radius `3` the outer cut-off vanishes. -/
theorem outerCut_of_le {n : ℝ} (hn : n ≤ 9) : outerCut n = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Outside the disc of radius `7/2` the outer cut-off is one. -/
theorem outerCut_of_ge {n : ℝ} (hn : 49 / 4 ≤ n) : outerCut n = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- A non-zero cut-off at the first hole excludes the other two ends. -/
theorem cuts_zero_of_near_zero {z : ℂ} (hz : ‖z‖ < 3 / 8) :
    innerCut (‖z - hole‖ ^ 2) = 0 ∧ outerCut (‖z‖ ^ 2) = 0 := by
  have := three_quarters_le z
  exact ⟨innerCut_of_le (by nlinarith), outerCut_of_le (by nlinarith [norm_nonneg z])⟩

/-- A non-zero cut-off at the second hole excludes the other two ends. -/
theorem cuts_zero_of_near_hole {z : ℂ} (hz : ‖z - hole‖ < 3 / 8) :
    innerCut (‖z‖ ^ 2) = 0 ∧ outerCut (‖z‖ ^ 2) = 0 := by
  have := three_quarters_le z
  have h := norm_add_le (z - hole) hole
  rw [sub_add_cancel, norm_hole] at h
  exact ⟨innerCut_of_le (by nlinarith), outerCut_of_le (by nlinarith [norm_nonneg z])⟩

/-- Far out both inner cut-offs vanish. -/
theorem cuts_zero_of_far {z : ℂ} (hz : 2 < ‖z‖) :
    innerCut (‖z‖ ^ 2) = 0 ∧ innerCut (‖z - hole‖ ^ 2) = 0 := by
  have h := norm_sub_norm_le z hole
  rw [norm_hole] at h
  exact ⟨innerCut_of_le (by nlinarith), innerCut_of_le (by nlinarith)⟩

/-- Near the first hole only its end counts. -/
theorem planeHeight_eventuallyEq_zero {z : ℂ} (hz : ‖z‖ < 3 / 8) :
    planeHeight =ᶠ[𝓝 z] fun y =>
      potential y + innerCut (‖y‖ ^ 2) * (innerEnd (‖y‖ ^ 2) - potential y) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
  simp [planeHeight, cuts_zero_of_near_zero hy]

/-- Near the second hole only its end counts. -/
theorem planeHeight_eventuallyEq_hole {z : ℂ} (hz : ‖z - hole‖ < 3 / 8) :
    planeHeight =ᶠ[𝓝 z] fun y =>
      potential y + innerCut (‖y - hole‖ ^ 2) * (innerEnd (‖y - hole‖ ^ 2) - potential y) := by
  filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
    hz] with y (hy : ‖y - hole‖ < 3 / 8)
  simp [planeHeight, cuts_zero_of_near_hole hy]

/-- Far out only the outer end counts. -/
theorem planeHeight_eventuallyEq_outer {z : ℂ} (hz : 2 < ‖z‖) :
    planeHeight =ᶠ[𝓝 z] fun y =>
      potential y + outerCut (‖y‖ ^ 2) * (outerEnd (‖y‖ ^ 2) - potential y) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
  simp [planeHeight, cuts_zero_of_far hy]

/-- Away from the ends the height is the potential. -/
theorem planeHeight_eventuallyEq_middle {z : ℂ} (h0 : 1 / 8 < ‖z‖) (h1 : 1 / 8 < ‖z - hole‖)
    (h3 : ‖z‖ < 3) : planeHeight =ᶠ[𝓝 z] potential := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h0,
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h1,
    (isOpen_lt continuous_norm continuous_const).mem_nhds h3] with y (hy0 : 1 / 8 < ‖y‖)
    (hy1 : 1 / 8 < ‖y - hole‖) (hy3 : ‖y‖ < 3)
  rw [planeHeight, innerCut_of_le (by nlinarith), innerCut_of_le (by nlinarith),
    outerCut_of_le (by nlinarith [norm_nonneg y])]
  simp

/-- Deep in the first end the height is exact. -/
theorem planeHeight_of_near_zero {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 1 / 256) :
    planeHeight z = innerEnd (‖z‖ ^ 2) := by
  rw [(planeHeight_eventuallyEq_zero (z := z) (by nlinarith [norm_nonneg z])).eq_of_nhds,
    innerCut_of_ge hz]
  ring

/-- Deep in the second end the height is exact. -/
theorem planeHeight_of_near_hole {z : ℂ} (hz : ‖z - hole‖ ^ 2 ≤ 1 / 256) :
    planeHeight z = innerEnd (‖z - hole‖ ^ 2) := by
  rw [(planeHeight_eventuallyEq_hole (z := z) (by nlinarith [norm_nonneg (z - hole)])).eq_of_nhds,
    innerCut_of_ge hz]
  ring

/-- Deep in the outer end the height is exact. -/
theorem planeHeight_of_far {z : ℂ} (hz : 49 / 4 ≤ ‖z‖ ^ 2) :
    planeHeight z = outerEnd (‖z‖ ^ 2) := by
  rw [(planeHeight_eventuallyEq_outer (z := z) (by nlinarith [norm_nonneg z])).eq_of_nhds,
    outerCut_of_ge hz]
  ring

/-- The differential of the potential. -/
theorem hasFDerivAt_potential {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ hole) :
    HasFDerivAt potential
      (-((‖z‖ ^ 2)⁻¹ • innerSL ℝ z + (‖z - hole‖ ^ 2)⁻¹ • innerSL ℝ (z - hole))) z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by simpa using h0
  have hn' : ‖z - hole‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using h1
  have ha := (hasFDerivAt_id z).norm_sq.log hn
  have hb := ((hasFDerivAt_id z).sub_const hole).norm_sq.log hn'
  refine ((ha.add hb).mul_const (-(1 / 2) : ℝ)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
  · ext v
    simp
    ring
  · exact Eventually.of_forall fun y => by simp [potential]; ring

/-- The potential is smooth away from the holes. -/
theorem contDiffAt_potential {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ hole) :
    ContDiffAt ℝ ∞ potential z :=
  ((((contDiff_norm_sq ℝ).contDiffAt).log (by simpa using h0)).add
    ((((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)).log
      (by simpa [sub_eq_zero] using h1))).neg.div_const 2

/-- The inner end is smooth below its pole. -/
theorem contDiffAt_innerEnd {n : ℝ} (hn : n < 1 / 8) : ContDiffAt ℝ ∞ innerEnd n := by
  have : 1 - 8 * n ≠ 0 := by linarith
  unfold innerEnd
  fun_prop (disch := assumption)

/-- The outer end is smooth above its pole. -/
theorem contDiffAt_outerEnd {n : ℝ} (hn : 4 < n) : ContDiffAt ℝ ∞ outerEnd n := by
  have : 7 * n - 16 ≠ 0 := by linarith
  unfold outerEnd
  fun_prop (disch := assumption)

/-- The inner cut-off is smooth. -/
theorem contDiff_innerCut : ContDiff ℝ ∞ innerCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

/-- The outer cut-off is smooth. -/
theorem contDiff_outerCut : ContDiff ℝ ∞ outerCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

/-- The height is smooth on the pants. -/
theorem contDiffAt_planeHeight {z : ℂ} (hz : z ∈ domain) : ContDiffAt ℝ ∞ planeHeight z := by
  obtain ⟨h0, h1, -⟩ := pos_of_mem_domain hz
  have hp : ContDiffAt ℝ ∞ potential z :=
    contDiffAt_potential (norm_pos_iff.1 h0) (sub_ne_zero.1 (norm_pos_iff.1 h1))
  have hn : ∀ p : ℂ, ContDiffAt ℝ ∞ (fun y => ‖y - p‖ ^ 2) z := fun p =>
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hin : ∀ p : ℂ, ‖z - p‖ ^ 2 < 1 / 8 → ContDiffAt ℝ ∞
      (fun y => potential y + innerCut (‖y - p‖ ^ 2) * (innerEnd (‖y - p‖ ^ 2) - potential y))
      z := fun p h => hp.add (((contDiff_innerCut.contDiffAt).comp z (hn p)).mul
        (((ContDiffAt.comp (g := innerEnd) z (contDiffAt_innerEnd h) (hn p))).sub hp))
  rcases lt_or_ge ‖z‖ (1 / 4) with hA | hA
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (planeHeight_eventuallyEq_zero (by linarith))
    simpa using hin 0 (by rw [sub_zero]; nlinarith)
  rcases lt_or_ge ‖z - hole‖ (1 / 4) with hB | hB
  · exact (hin hole (by nlinarith)).congr_of_eventuallyEq
      (planeHeight_eventuallyEq_hole (by linarith))
  rcases lt_or_ge ‖z‖ 3 with hC | hC
  · exact hp.congr_of_eventuallyEq
      (planeHeight_eventuallyEq_middle (by linarith) (by linarith) hC)
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (planeHeight_eventuallyEq_outer (by linarith))
    exact hp.add (((contDiff_outerCut.contDiffAt).comp z ((contDiff_norm_sq ℝ).contDiffAt)).mul
      (((contDiffAt_outerEnd (by nlinarith)).comp z ((contDiff_norm_sq ℝ).contDiffAt)).sub hp))

/-- The radial derivative of a blend of two decreasing functions is negative when the cut-off
moves towards the smaller one. -/
theorem blend_deriv_neg {c dc A dA B dB : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hA : dA < 0)
    (hB : dB < 0) (hmove : dc * (B - A) ≤ 0) :
    dA + (dc * (B - A) + c * (dB - dA)) < 0 := by
  nlinarith [mul_nonneg hc0 (neg_nonneg.2 hB.le), mul_nonneg (sub_nonneg.2 hc1)
    (neg_nonneg.2 hA.le), mul_nonneg hc0 hc0]

/-- Near an inner end the height decreases along the radius. -/
theorem fderiv_inner_neg {z p q : ℂ} (hpq : p = 0 ∧ q = hole ∨ p = hole ∧ q = 0)
    (hz : 0 < ‖z - p‖) (hz' : ‖z - p‖ ≤ 1 / 8) :
    fderiv ℝ (fun y => potential y +
      innerCut (‖y - p‖ ^ 2) * (innerEnd (‖y - p‖ ^ 2) - potential y)) z (z - p) < 0 := by
  have hsum : 3 / 4 ≤ ‖z - p‖ + ‖z - q‖ := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> have := three_quarters_le z <;> simp at * <;>
      linarith
  have hq : 5 / 8 ≤ ‖z - q‖ := by linarith
  have h0 : z ≠ 0 ∧ z ≠ hole := by
    have hzp : z ≠ p := sub_ne_zero.1 (norm_pos_iff.1 hz)
    have hzq : z ≠ q := sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  have hpot : potential z = -(Real.log (‖z - p‖ ^ 2) + Real.log (‖z - q‖ ^ 2)) / 2 := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [potential, add_comm]
  have hdpot : fderiv ℝ potential z (z - p) = -(1 + ⟪z - q, z - p⟫ / ‖z - q‖ ^ 2) := by
    rw [(hasFDerivAt_potential h0.1 h0.2).fderiv]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [sub_zero, neg_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_self_eq_norm_sq] at hz ⊢
      rw [inv_mul_cancel₀ (pow_pos hz 2).ne']
      ring
    · simp only [sub_zero, neg_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_self_eq_norm_sq]
      rw [inv_mul_cancel₀ (pow_pos hz 2).ne']
      ring
  have hA : fderiv ℝ potential z (z - p) < 0 := by
    rw [hdpot]
    have h := abs_real_inner_le_norm (z - q) (z - p)
    have hb : -1 < ⟪z - q, z - p⟫ / ‖z - q‖ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [abs_le.1 h, mul_lt_mul_of_pos_left
        (show ‖z - p‖ < ‖z - q‖ by linarith) (show 0 < ‖z - q‖ by linarith)]
    linarith
  set n := ‖z - p‖ ^ 2 with hn
  have hn0 : 0 < n := pow_pos hz 2
  have hn1 : n ≤ 1 / 64 := by nlinarith
  have hnd : HasFDerivAt (fun y : ℂ => ‖y - p‖ ^ 2) (2 • innerSL ℝ (z - p)) z := by
    simpa using ((hasFDerivAt_id z).sub_const p).norm_sq
  have hE : HasDerivAt innerEnd (-(8 / (1 - 8 * n) ^ 2)) n := by
    have hne : 1 - 8 * n ≠ 0 := by linarith
    refine ((((hasDerivAt_id n).const_mul (8 : ℝ)).div
      (((hasDerivAt_id n).const_mul (8 : ℝ)).const_sub 1) hne).const_sub 6).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
    ring
  have hC : HasDerivAt innerCut (deriv innerCut n) n :=
    (contDiff_innerCut.differentiable (by simp) n).hasDerivAt
  have hP := hasFDerivAt_potential h0.1 h0.2
  have hD := hP.add ((hC.comp_hasFDerivAt z hnd).mul ((hE.comp_hasFDerivAt z hnd).sub hP))
  rw [show (fun y => potential y + innerCut (‖y - p‖ ^ 2) *
    (innerEnd (‖y - p‖ ^ 2) - potential y)) = potential +
      (innerCut ∘ fun y : ℂ => ‖y - p‖ ^ 2) * (innerEnd ∘ (fun y : ℂ => ‖y - p‖ ^ 2) - potential)
    from rfl, hD.fderiv]
  rw [hP.fderiv] at hA
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply, Pi.sub_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat, ← hn] at hA ⊢
  set dA := -((‖z‖ ^ 2)⁻¹ • innerSL ℝ z + (‖z - hole‖ ^ 2)⁻¹ • innerSL ℝ (z - hole)) with hdA
  have hdC : deriv innerCut n ≤ 0 :=
    Antitone.deriv_nonpos (fun x y hxy => Real.smoothTransition.monotone (by linarith))
  have hmove : deriv innerCut n * (2 * n) * (innerEnd n - potential z) ≤ 0 := by
    rcases lt_or_ge n (1 / 256) with hs | hs
    · have : innerCut =ᶠ[𝓝 n] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs] with m hm using innerCut_of_ge hm.le
      rw [this.deriv_eq, deriv_const, zero_mul, zero_mul]
    · refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hdC (by linarith)) ?_
      have h1 : Real.log (1 / 256) ≤ Real.log n := Real.log_le_log (by norm_num) hs
      have h2 : Real.log (1 / 4) ≤ Real.log (‖z - q‖ ^ 2) :=
        Real.log_le_log (by norm_num) (by nlinarith)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one,
        show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow] at h1
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2
      have h3 : 8 * n / (1 - 8 * n) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hpot, innerEnd]
      push_cast at h1 h2
      linarith [Real.log_two_lt_d9]
  have hB : -(8 / (1 - 8 * n) ^ 2) * (2 * n) < 0 := by
    have : 0 < 8 / (1 - 8 * n) ^ 2 := div_pos (by norm_num) (by nlinarith)
    nlinarith
  have key := blend_deriv_neg (c := innerCut n) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _) hA hB (by linarith [hmove])
  linarith [key]

/-- Near the outer end the height decreases along the radius. -/
theorem fderiv_outer_neg {z : ℂ} (hz : 3 ≤ ‖z‖) (hz' : ‖z‖ < 4) :
    fderiv ℝ (fun y => potential y +
      outerCut (‖y‖ ^ 2) * (outerEnd (‖y‖ ^ 2) - potential y)) z z < 0 := by
  have hsub := norm_sub_norm_le z hole
  rw [norm_hole] at hsub
  have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : z ≠ hole := sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
  have hinner : 0 ≤ ⟪z - hole, z⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have := abs_le.1 (abs_real_inner_le_norm hole z)
    rw [norm_hole] at this
    nlinarith
  set n := ‖z‖ ^ 2 with hn
  have hn1 : 9 ≤ n := by nlinarith
  have hn2 : n < 16 := by nlinarith [norm_nonneg z]
  have hP := hasFDerivAt_potential h0 h1
  have hA : -((‖z‖ ^ 2)⁻¹ * ⟪z, z⟫ + (‖z - hole‖ ^ 2)⁻¹ * ⟪z - hole, z⟫) < 0 := by
    rw [real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by positivity)]
    have : 0 ≤ (‖z - hole‖ ^ 2)⁻¹ * ⟪z - hole, z⟫ := by positivity
    linarith
  have hnd : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa using (hasFDerivAt_id z).norm_sq
  have hE : HasDerivAt outerEnd (-(96 / (7 * n - 16) ^ 2)) n := by
    have hne : 7 * n - 16 ≠ 0 := by linarith
    refine ((((hasDerivAt_id n).const_sub (16 : ℝ)).div
      (((hasDerivAt_id n).const_mul (7 : ℝ)).sub_const 16) hne).const_add (-6)).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
    ring
  have hC : HasDerivAt outerCut (deriv outerCut n) n :=
    (contDiff_outerCut.differentiable (by simp) n).hasDerivAt
  have hD := hP.add ((hC.comp_hasFDerivAt z hnd).mul ((hE.comp_hasFDerivAt z hnd).sub hP))
  rw [show (fun y => potential y + outerCut (‖y‖ ^ 2) *
    (outerEnd (‖y‖ ^ 2) - potential y)) = potential +
      (outerCut ∘ fun y : ℂ => ‖y‖ ^ 2) * (outerEnd ∘ (fun y : ℂ => ‖y‖ ^ 2) - potential)
    from rfl, hD.fderiv]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.sub_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat,
    ← hn] at hA ⊢
  have hdC : 0 ≤ deriv outerCut n :=
    Monotone.deriv_nonneg (fun x y hxy => Real.smoothTransition.monotone (by linarith))
  have hmove : deriv outerCut n * (2 * n) * (outerEnd n - potential z) ≤ 0 := by
    rcases lt_or_ge (49 / 4) n with hs | hs
    · have : outerCut =ᶠ[𝓝 n] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs] with m hm using outerCut_of_ge (le_of_lt hm)
      rw [this.deriv_eq, deriv_const, zero_mul, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdC (by linarith)) ?_
      have h1 : Real.log n ≤ Real.log (16 : ℝ) := Real.log_le_log (by linarith) (by linarith)
      have hle := norm_sub_le z hole
      rw [norm_hole] at hle
      have hsq : ‖z - hole‖ ^ 2 ≤ 32 := by nlinarith [norm_nonneg (z - hole)]
      have h2 : Real.log (‖z - hole‖ ^ 2) ≤ Real.log (32 : ℝ) :=
        Real.log_le_log (by nlinarith) hsq
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have h32 : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
      have h3 : (16 - n) / (7 * n - 16) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [outerEnd, potential, ← hn]
      linarith [Real.log_two_lt_d9]
  have hB : -(96 / (7 * n - 16) ^ 2) * (2 * n) < 0 := by
    have : 0 < 96 / (7 * n - 16) ^ 2 := div_pos (by norm_num) (by nlinarith)
    nlinarith
  have key := blend_deriv_neg (c := outerCut n) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _) hA hB (by linarith [hmove])
  linarith [key]

/-- The potential has no critical point but the midpoint of the holes. -/
theorem fderiv_potential_ne_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ hole)
    (hs : z ≠ ((3 / 8 : ℝ) : ℂ)) : fderiv ℝ potential z ≠ 0 := by
  rw [(hasFDerivAt_potential h0 h1).fderiv]
  intro h
  set v := (‖z‖ ^ 2)⁻¹ • z + (‖z - hole‖ ^ 2)⁻¹ • (z - hole) with hv
  have hv0 : v = 0 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
    simp only [neg_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, zero_apply,
      neg_eq_zero] at this
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← hv] at this
    exact inner_self_eq_zero.1 this
  have hc : ∀ w : ℂ, w ≠ 0 → ((‖w‖ ^ 2)⁻¹ • w : ℂ) = (starRingEnd ℂ w)⁻¹ := fun w hw => by
    rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, ← Complex.normSq_eq_norm_sq,
      Complex.real_smul, mul_comm]
  rw [hv, hc z h0, hc _ (sub_ne_zero.2 h1), ← map_inv₀, ← map_inv₀, ← map_add] at hv0
  have h2 : z⁻¹ + (z - hole)⁻¹ = 0 := (map_eq_zero (starRingEnd ℂ)).1 hv0
  rw [inv_add_inv h0 (sub_ne_zero.2 h1), div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · refine hs ?_
    rw [hole] at h2
    push_cast at h2 ⊢
    linear_combination h2 / 2
  · exact mul_ne_zero h0 (sub_ne_zero.2 h1) h2

/-- **The only critical point of the height on the pants is the saddle.** -/
theorem fderiv_planeHeight_ne_zero {z : ℂ} (hz : z ∈ domain) (hs : z ≠ ((3 / 8 : ℝ) : ℂ)) :
    fderiv ℝ planeHeight z ≠ 0 := by
  obtain ⟨h0, h1, h4⟩ := pos_of_mem_domain hz
  intro hzero
  rcases le_or_gt ‖z‖ (1 / 8) with hA | hA
  · have := fderiv_inner_neg (z := z) (p := 0) (q := hole) (Or.inl ⟨rfl, rfl⟩)
      (by rwa [sub_zero]) (by rwa [sub_zero])
    simp only [sub_zero] at this
    rw [← (planeHeight_eventuallyEq_zero (by linarith)).fderiv_eq, hzero] at this
    simp at this
  rcases le_or_gt ‖z - hole‖ (1 / 8) with hB | hB
  · have := fderiv_inner_neg (z := z) (p := hole) (q := 0) (Or.inr ⟨rfl, rfl⟩) h1 hB
    rw [← (planeHeight_eventuallyEq_hole (by linarith)).fderiv_eq, hzero] at this
    simp at this
  rcases le_or_gt 3 ‖z‖ with hC | hC
  · have := fderiv_outer_neg hC h4
    rw [← (planeHeight_eventuallyEq_outer (by linarith)).fderiv_eq, hzero] at this
    simp at this
  exact fderiv_potential_ne_zero (norm_pos_iff.1 h0) (sub_ne_zero.1 (norm_pos_iff.1 h1)) hs
    (by rw [← (planeHeight_eventuallyEq_middle hA hB hC).fderiv_eq]; exact hzero)

end Manifold3.SeifertBlocks.Sweep
