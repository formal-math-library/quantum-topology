import Canon.Other.Proofs.Lemmas.Manifold.Link.WindowPush
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Twists of the plane that keep the circles about the origin

A function of the direction times a function of the logarithm of the radius is smooth on the
plane when the second one has compact support. Turning each circle about the origin by an angle
that varies slowly along it is a diffeomorphism of the plane.
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Real

namespace Canon

/-- A function of the direction times a function of the logarithm of the radius. -/
def polarProd (B : ℂ → ℝ) (g : ℝ → ℝ) (z : ℂ) : ℝ := B (z / (‖z‖ : ℂ)) * g (Real.log ‖z‖)

/-- The map that turns each point about the origin by the angle `A`. -/
def radialTwist (A : ℂ → ℝ) (z : ℂ) : ℂ := z * exp (A z * I)

/-- At a point `e ^ τ` times a unit vector the two variables separate. -/
lemma polarProd_exp_mul (B : ℂ → ℝ) (g : ℝ → ℝ) {u : ℂ} (hu : ‖u‖ = 1) (τ : ℝ) :
    polarProd B g ((Real.exp τ : ℂ) * u) = B u * g τ := by
  have hn : ‖(Real.exp τ : ℂ) * u‖ = Real.exp τ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos τ).le, hu, mul_one]
  rw [polarProd, hn, Real.log_exp, mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀]
  exact ofReal_ne_zero.2 (Real.exp_pos τ).ne'

/-- Such a product is smooth if the factor of the radius has compact support and the factor of
the direction vanishes at zero. -/
lemma contDiff_polarProd {B : ℂ → ℝ} {g : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) (hB0 : B 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    ContDiff ℝ ∞ (polarProd B g) ∧ polarProd B g =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨a, ha⟩ := hgs.isCompact.bddBelow
  have h0 : polarProd B g =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos a)] with z hz
    rw [mem_ball_zero_iff] at hz
    by_cases h : z = 0
    · simp [polarProd, h, hB0]
    · have hlt : Real.log ‖z‖ < a := by
        rw [← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.2 h)]; exact hz
      rw [polarProd, image_eq_zero_of_notMem_tsupport fun hm => (ha hm).not_gt hlt, mul_zero]
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h0⟩
  by_cases hz : z = 0
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hz ▸ h0)
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
  refine (hB.contDiffAt.comp z ?_).mul (hg.contDiffAt.comp z
    ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z hn))
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul ((ofRealCLM.contDiff.contDiffAt.comp z hn).inv
    (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))

variable {A : ℂ → ℝ}

lemma norm_radialTwist (z : ℂ) : ‖radialTwist A z‖ = ‖z‖ := by
  rw [radialTwist, norm_mul, norm_exp_ofReal_mul_I, mul_one]

lemma norm_mul_exp_sub_le (z : ℂ) (a b : ℝ) :
    ‖z * exp (a * I) - z * exp (b * I)‖ ≤ ‖z‖ * |a - b| := by
  have e : z * exp (a * I) - z * exp (b * I) =
      z * exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_assoc, ← exp_add]
    push_cast
    ring_nf
  rw [e, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)

/-- If the angle varies slowly along each circle, the twist is a diffeomorphism: it is bijective
and its differential is injective. -/
theorem radialTwist_properties (hA : ContDiff ℝ ∞ A)
    (hslow : ∀ z w : ℂ, ‖z‖ = ‖w‖ → ‖z‖ * |A z - A w| ≤ 1 / 2 * ‖z - w‖) :
    ContDiff ℝ ∞ (radialTwist A) ∧ Bijective (radialTwist A) ∧
      ∀ z, Injective (fderiv ℝ (radialTwist A) z) := by
  have hexp : ContDiff ℝ ∞ fun z => exp ((A z : ℂ) * I) :=
    ((contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      ((ofRealCLM.contDiff.comp hA).mul contDiff_const)
  refine ⟨contDiff_id.mul hexp, ⟨fun z w h => ?_, fun y => ?_⟩, fun z => ?_⟩
  · have hn : ‖z‖ = ‖w‖ := by rw [← norm_radialTwist (A := A) z, h, norm_radialTwist]
    by_contra hne
    have hp : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h1 : z - w = z * exp ((0 : ℝ) * I) - z * exp ((A z - A w : ℝ) * I) := by
      have e : w = z * exp ((A z - A w : ℝ) * I) := by
        rw [ofReal_sub, sub_mul, exp_sub, ← mul_div_assoc, eq_div_iff (exp_ne_zero _)]
        exact h.symm
      rw [← e]; simp
    have h2 := norm_mul_exp_sub_le z 0 (A z - A w)
    rw [← h1, zero_sub, abs_neg] at h2
    linarith [h2.trans (hslow z w hn)]
  · -- the inverse is the fixed point of a contraction of the circle
    set S := sphere (0 : ℂ) ‖y‖
    let T : S → S := fun z => ⟨y * exp ((-A z : ℝ) * I), by
      simp only [S, mem_sphere_zero_iff_norm, norm_mul, norm_exp_ofReal_mul_I, mul_one]⟩
    have hT : ContractingWith (1 / 2 : NNReal) T :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => by
        simp only [T, Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one,
          NNReal.coe_ofNat]
        refine (norm_mul_exp_sub_le y _ _).trans ?_
        rw [show -A z - -A w = A w - A z by ring, abs_sub_comm,
          ← mem_sphere_zero_iff_norm.1 z.2]
        exact hslow z w ((mem_sphere_zero_iff_norm.1 z.2).trans
          (mem_sphere_zero_iff_norm.1 w.2).symm)⟩
    have : Nonempty S := ⟨⟨y, mem_sphere_zero_iff_norm.2 rfl⟩⟩
    have : CompleteSpace S := isClosed_sphere.completeSpace_coe
    refine ⟨(ContractingWith.fixedPoint T hT : S), ?_⟩
    have hfix : y * exp ((-A (ContractingWith.fixedPoint T hT : S) : ℝ) * I) =
        (ContractingWith.fixedPoint T hT : S) := congrArg Subtype.val hT.fixedPoint_isFixedPt
    rw [radialTwist]
    conv_lhs => arg 1; rw [← hfix]
    rw [mul_assoc, ← exp_add]
    simp
  · -- along the circle the angle has derivative at most one half
    have hd := (hA.differentiable (by simp) z).hasFDerivAt
    have hrot : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z * exp (t * I)) (z * (exp (t * I) * I)) t :=
      fun t => by
        have h := (((hasDerivAt_id t).ofReal_comp).mul_const I).cexp.const_mul z
        simpa using h
    have hcirc : |fderiv ℝ A z (z * I)| ≤ 1 / 2 := by
      by_cases hz : z = 0
      · simp [hz]
      have h0 : z * exp (((0 : ℝ) : ℂ) * I) = z := by simp
      have hder : HasDerivAt (fun t : ℝ => A (z * exp (t * I))) (fderiv ℝ A z (z * I)) 0 := by
        have := (h0.symm ▸ hd).comp_hasDerivAt (0 : ℝ) (hrot 0)
        exact this.congr_deriv (by simp)
      have hlip : LipschitzWith (1 / 2 : NNReal) fun t : ℝ => A (z * exp (t * I)) :=
        LipschitzWith.of_dist_le_mul fun s t => by
          rw [Real.dist_eq, Real.dist_eq]
          have hn : ∀ t : ℝ, ‖z * exp (t * I)‖ = ‖z‖ := fun t => by
            rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
          have h := hslow _ _ ((hn s).trans (hn t).symm)
          rw [hn] at h
          have h' := h.trans (mul_le_mul_of_nonneg_left (norm_mul_exp_sub_le z s t) (by norm_num))
          show |A (z * exp (s * I)) - A (z * exp (t * I))| ≤ 1 / 2 * |s - t|
          exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.2 hz)
      have h := norm_deriv_le_of_lipschitz (x₀ := (0 : ℝ)) hlip
      rw [hder.deriv, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
      exact h
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hf : HasFDerivAt (radialTwist A)
        ((z • (exp ((A z : ℂ) * I) • (ofRealCLM.comp (fderiv ℝ A z)).smulRight I)) +
          exp ((A z : ℂ) * I) • ContinuousLinearMap.id ℝ ℂ) z := by
      refine ((hasFDerivAt_id z).mul
        (((ofRealCLM.hasFDerivAt.comp z hd).mul_const I).cexp)).congr_fderiv ?_
      ext v
      simp [mul_comm, mul_left_comm]
    rw [hf.fderiv] at hv
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at hv
    set c := fderiv ℝ A z v with hc
    have hv' : v = (-c) • (z * I) := by
      have h : exp ((A z : ℂ) * I) * (v + z * ((c : ℂ) * I)) = 0 := by
        rw [← hv]; ring
      rw [mul_eq_zero, or_iff_right (exp_ne_zero _)] at h
      rw [Complex.real_smul, eq_neg_of_add_eq_zero_left h, ofReal_neg]
      ring
    have hcc : c = -c * fderiv ℝ A z (z * I) := by
      conv_lhs => rw [hc, hv', map_smul, smul_eq_mul]
    have : c = 0 := by
      by_contra h
      have h1 : fderiv ℝ A z (z * I) = -1 := by
        field_simp at hcc
        linarith
      rw [h1] at hcirc
      norm_num at hcirc
    rw [hv', this, neg_zero, zero_smul]

end Canon

end
