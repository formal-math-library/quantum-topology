/-
The gradient-like field of the diagram of `S² × S¹` with two crossings is compatible with it.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereCurve
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Models.FurtherTheory.SpinClass.FingerGradientZeros
import Canon.Models.FloerAnalysis.SphereCircleFinger

/-!
# The trajectories and the compatibility

On a trajectory through the torus the height is `tanh s` and `x₁` is its value `h` on the torus
times `√(1 - tanh² s)`.  Below the torus `1 - cos t` decreases, and above it `1 - cos (t - δ)`
increases, for the turn `δ = h (1 + turn (tanh s))` still to come.  So of the trajectories through
the torus those from the saddle over `1` meet it in `t = 0` and those to the saddle over `1` meet
it in `t = h`.

## Main results

* `FurtherTheory.FingerGradient.isCompatibleField`: the field is compatible with the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Real Module
open HeegaardFloer Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open FloerAnalysis.SphereCircleFinger (lowerCircle upperCircle)

noncomputable section

namespace FurtherTheory.FingerGradient

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The height along a trajectory from the torus. -/
def profile (t : ℝ) : ℝ := 1 - 2 / (exp (2 * t) + 1)

theorem profile_zero : profile 0 = 0 := by simp [profile]; norm_num

theorem hasDerivAt_profile (t : ℝ) : HasDerivAt profile (1 - profile t ^ 2) t := by
  have h : 0 < exp (2 * t) + 1 := by positivity
  have he : HasDerivAt (fun s => exp (2 * s) + 1) (exp (2 * t) * 2) t :=
    (((hasDerivAt_id t).const_mul 2).exp.add_const 1).congr_deriv (by simp)
  refine (((hasDerivAt_const t (2 : ℝ)).div he h.ne').const_sub 1).congr_deriv ?_
  rw [profile]
  field_simp
  ring

theorem abs_profile_lt (t : ℝ) : |profile t| < 1 := by
  have h : 0 < exp (2 * t) + 1 := by positivity
  have h1 : 0 < 2 / (exp (2 * t) + 1) := by positivity
  have h2 : 2 / (exp (2 * t) + 1) < 2 := by
    rw [div_lt_iff₀ h]
    linarith [exp_pos (2 * t)]
  rw [profile, abs_lt]
  constructor <;> linarith

theorem profile_nonpos {t : ℝ} (ht : t ≤ 0) : profile t ≤ 0 := by
  have h : 0 < exp (2 * t) + 1 := by positivity
  rw [profile, sub_nonpos, le_div_iff₀ h]
  linarith [exp_le_one_iff.2 (show 2 * t ≤ 0 by linarith)]

theorem profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profile t := by
  have h : 0 < exp (2 * t) + 1 := by positivity
  rw [profile, sub_nonneg, div_le_iff₀ h]
  linarith [one_le_exp (show (0 : ℝ) ≤ 2 * t by linarith)]

theorem tendsto_profile_atBot : Tendsto profile atBot (𝓝 (-1)) := by
  have h : Tendsto (fun t => exp (2 * t)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have := ((tendsto_const_nhds (x := (2 : ℝ))).div (h.add_const 1) (by norm_num)).const_sub 1
  norm_num at this
  exact this

theorem tendsto_profile_atTop : Tendsto profile atTop (𝓝 1) := by
  have h : Tendsto (fun t => exp (2 * t) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have := (h.inv_tendsto_atTop.const_mul 2).const_sub (1 : ℝ)
  simp only [mul_zero, sub_zero] at this
  exact this.congr fun t => by simp [profile, div_eq_mul_inv]

variable {γ : ℝ → Space} (hγ : IsMIntegralCurve γ field)

include hγ

/-- A trajectory in `ℝ³ × ℂ`. -/
theorem hasDerivAt_incl (t : ℝ) :
    HasDerivAt (fun t => incl (γ t)) (velocity (incl (γ t))) t := by
  have h := ((contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hγ t))
  have hf : HasFDerivAt (fun t => incl (γ t)) (_ : ℝ →L[ℝ] E3 × ℂ) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 h
  refine hf.hasDerivAt.congr_deriv ?_
  rw [← mfderiv_incl_field]
  show (show E3 × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) incl (γ t) ((1 : ℝ) • field (γ t))) = _
  rw [one_smul]

theorem hasDerivAt_coord (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun t => (incl (γ t)).1 i) (climb (incl (γ t)).1 i) t :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ E3 ℂ)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_incl hγ t)

theorem hasDerivAt_circle (t : ℝ) :
    HasDerivAt (fun t => (incl (γ t)).2)
      ((angleSpeed (incl (γ t)) : ℂ) * Complex.I * (incl (γ t)).2) t :=
  (ContinuousLinearMap.snd ℝ E3 ℂ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_incl hγ t)

/-- On a trajectory through the torus the height is the profile. -/
theorem coord_two_eq (h0 : (incl (γ 0)).1 2 = 0) (t : ℝ) : (incl (γ t)).1 2 = profile t := by
  have hc : Continuous fun t => -((incl (γ t)).1 2 + profile t) :=
    ((continuous_iff_continuousAt.2 fun t => (hasDerivAt_coord hγ 2 t).continuousAt).add
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_profile t).continuousAt)).neg
  have hd : ∀ t, HasDerivAt (fun t => (incl (γ t)).1 2 - profile t)
      (-((incl (γ t)).1 2 + profile t) * ((incl (γ t)).1 2 - profile t)) t := fun t =>
    ((hasDerivAt_coord hγ 2 t).sub (hasDerivAt_profile t)).congr_deriv (by simp [climb]; ring)
  have h := FloerAnalysis.LinearEquation.eq_zero hc hd (t₀ := 0)
    (by rw [h0, profile_zero, sub_zero]) t
  linarith

/-- On a trajectory through the torus `x₁` is its value there times `√(1 - z²)`. -/
theorem coord_one_eq (h0 : (incl (γ 0)).1 2 = 0) (t : ℝ) :
    (incl (γ t)).1 1 = (incl (γ 0)).1 1 * √(1 - profile t ^ 2) := by
  have hpos : ∀ t, 0 < 1 - profile t ^ 2 := fun t => by
    have := abs_lt.1 (abs_profile_lt t)
    nlinarith
  have hd : ∀ t, HasDerivAt (fun t => (incl (γ t)).1 1 / √(1 - profile t ^ 2)) 0 t := fun t => by
    refine ((hasDerivAt_coord hγ 1 t).div ((((hasDerivAt_profile t).pow 2).const_sub 1).sqrt
      (hpos t).ne') (sqrt_ne_zero'.2 (hpos t))).congr_deriv ?_
    simp [climb, coord_two_eq hγ h0 t]
    have := sqrt_ne_zero'.2 (hpos t)
    field_simp
    rw [sq_sqrt (hpos t).le]
    ring_nf
    simp
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  rw [profile_zero, zero_pow two_ne_zero, sub_zero, sqrt_one, div_one] at this
  rw [← this, div_mul_cancel₀ _ (sqrt_ne_zero'.2 (hpos t))]

/-- Below the torus `1 - cos t` decreases. -/
theorem antitoneOn_lower (h0 : (incl (γ 0)).1 2 = 0) :
    AntitoneOn (fun t => 1 - (incl (γ t)).2.re) (Iic 0) := by
  have hd : ∀ t, HasDerivAt (fun t => 1 - (incl (γ t)).2.re)
      (angleSpeed (incl (γ t)) * (incl (γ t)).2.im) t := fun t =>
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circle hγ t)).const_sub
      1).congr_deriv (by simp)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    fun t ht => ?_
  rw [interior_Iic] at ht
  have hz : (incl (γ t)).1 2 ≤ 0 := coord_two_eq hγ h0 t ▸ profile_nonpos ht.le
  rw [angleSpeed, turnSpeed_eq_zero (Or.inl (by linarith)), zero_mul, add_zero, mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (cut_nonpos hz) (mul_self_nonneg _)

/-- Below the torus a trajectory from `1` stays over `1`. -/
theorem lower_eq_one (h0 : (incl (γ 0)).1 2 = 0) (hc : (incl (γ 0)).2 = 1) {t : ℝ} (ht : t ≤ 0) :
    (incl (γ t)).2 = 1 := by
  have hd : ∀ t, HasDerivAt (fun t => (1 - (incl (γ t)).2.re) * exp (2 * t))
      ((angleSpeed (incl (γ t)) * (incl (γ t)).2.im + 2 * (1 - (incl (γ t)).2.re)) * exp (2 * t))
      t := fun t =>
    (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circle hγ t)).const_sub
      1).mul (((hasDerivAt_id t).const_mul 2).exp)).congr_deriv (by simp; ring)
  have hm : MonotoneOn (fun t => (1 - (incl (γ t)).2.re) * exp (2 * t)) (Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      fun t ht => mul_nonneg ?_ (exp_pos _).le
    rw [interior_Iic] at ht
    have hz : (incl (γ t)).1 2 ≤ 0 := coord_two_eq hγ h0 t ▸ profile_nonpos ht.le
    rw [angleSpeed, turnSpeed_eq_zero (Or.inl (by linarith)), zero_mul, add_zero]
    have hs := sum_sq_circle (γ t)
    have hcut := abs_le.1 (abs_cut_le ((incl (γ t)).1 2))
    nlinarith [mul_self_nonneg ((incl (γ t)).2.im), sq_nonneg (1 - (incl (γ t)).2.re)]
  have h := hm ht self_mem_Iic ht
  simp only [hc, Complex.one_re, sub_self, zero_mul] at h
  have hre : (incl (γ t)).2.re = 1 := by
    have := nonpos_of_mul_nonpos_left h (exp_pos _)
    nlinarith [sum_sq_circle (γ t)]
  exact Complex.ext hre (by simpa using (by nlinarith [sum_sq_circle (γ t)] :
    (incl (γ t)).2.im = 0))

/-- The point of the circle turned back by the turn still to come. -/
theorem hasDerivAt_corrected (h0 : (incl (γ 0)).1 2 = 0) (t : ℝ) :
    HasDerivAt (fun t => 1 - ((incl (γ t)).2 *
        Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).re)
      (cut (profile t) * (incl (γ t)).2.im *
        ((incl (γ t)).2 *
          Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).im) t := by
  set h := (incl (γ 0)).1 1
  have hδ : HasDerivAt (fun t => h * (turn (profile t) + 1))
      (h * (deriv turn (profile t) * (1 - profile t ^ 2))) t :=
    (((contDiff_turn.differentiable (by simp) _).hasDerivAt.comp t
      (hasDerivAt_profile t)).add_const 1).const_mul h
  have hE := ((hδ.ofReal_comp.mul_const Complex.I).neg).cexp
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_circle hγ t).mul hE)).const_sub 1).congr_deriv ?_
  have hA : angleSpeed (incl (γ t)) = cut (profile t) * (incl (γ t)).2.im +
      h * (deriv turn (profile t) * (1 - profile t ^ 2)) := by
    have hp : 0 ≤ 1 - profile t ^ 2 := by
      have := abs_lt.1 (abs_profile_lt t)
      nlinarith
    rw [angleSpeed, coord_two_eq hγ h0, coord_one_eq hγ h0, turnSpeed]
    linear_combination h * deriv turn (profile t) * sq_sqrt hp
  rw [hA]
  simp
  ring

/-- Above the torus `1 - cos (t - δ)` increases. -/
theorem monotoneOn_upper (h0 : (incl (γ 0)).1 2 = 0) :
    MonotoneOn (fun t => 1 - ((incl (γ t)).2 *
      Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).re)
      (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (hasDerivAt_corrected hγ h0 t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_corrected hγ h0 t).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  by_cases h : profile t ≤ 1 / 2
  · rw [cut_eq_zero (abs_le.2 ⟨by linarith [profile_nonneg ht.le], h⟩), zero_mul, zero_mul]
  · rw [turn_eq_neg_one (by linarith), neg_add_cancel, mul_zero, Complex.ofReal_zero, zero_mul,
      neg_zero, Complex.exp_zero, mul_one, mul_assoc]
    exact mul_nonneg (cut_nonneg (profile_nonneg ht.le)) (mul_self_nonneg _)

/-- Above the torus a trajectory from `exp (i h)` turns back by the turn. -/
theorem upper_eq_one (h0 : (incl (γ 0)).1 2 = 0)
    (hc : (incl (γ 0)).2 = Complex.exp (((incl (γ 0)).1 1 : ℝ) * Complex.I)) {t : ℝ}
    (ht : 3 / 8 ≤ profile t) (ht0 : 0 ≤ t) : (incl (γ t)).2 = 1 := by
  have hd : ∀ t, HasDerivAt (fun t => (1 - ((incl (γ t)).2 *
        Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).re) *
          exp (-(2 * t)))
      ((cut (profile t) * (incl (γ t)).2.im * ((incl (γ t)).2 *
          Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).im -
        2 * (1 - ((incl (γ t)).2 *
          Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).re)) *
        exp (-(2 * t))) t := fun t =>
    ((hasDerivAt_corrected hγ h0 t).mul
      (((hasDerivAt_id t).const_mul 2).neg.exp)).congr_deriv (by simp; ring)
  have hm : AntitoneOn (fun t => (1 - ((incl (γ t)).2 *
      Complex.exp (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))).re) *
        exp (-(2 * t))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      fun t ht => mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    rw [interior_Ici] at ht
    have hcut := abs_le.1 (abs_cut_le (profile t))
    by_cases h : profile t ≤ 1 / 2
    · rw [cut_eq_zero (abs_le.2 ⟨by linarith [profile_nonneg ht.le], h⟩), zero_mul, zero_mul,
        zero_sub, neg_nonpos]
      have hn : ‖(incl (γ t)).2 * Complex.exp
          (-(((incl (γ 0)).1 1 * (turn (profile t) + 1) : ℝ) * Complex.I))‖ = 1 := by
        rw [norm_mul, Complex.norm_exp]
        simp [incl, Circle.norm_coe]
      linarith [(Complex.re_le_norm _).trans hn.le]
    · rw [turn_eq_neg_one (by linarith), neg_add_cancel, mul_zero, Complex.ofReal_zero, zero_mul,
        neg_zero, Complex.exp_zero, mul_one]
      nlinarith [mul_self_nonneg ((incl (γ t)).2.im), sum_sq_circle (γ t),
        sq_nonneg (1 - (incl (γ t)).2.re)]
  have h := hm self_mem_Ici ht0 ht0
  simp only [profile_zero, turn_eq_zero (show (0 : ℝ) ≤ 1 / 8 by norm_num), zero_add, mul_one,
    hc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Complex.one_re, sub_self,
    zero_mul] at h
  rw [turn_eq_neg_one ht, neg_add_cancel, mul_zero, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one] at h
  have hre : (incl (γ t)).2.re = 1 := by
    have := nonpos_of_mul_nonpos_left h (exp_pos _)
    nlinarith [sum_sq_circle (γ t)]
  exact Complex.ext hre (by simpa using (by nlinarith [sum_sq_circle (γ t)] :
    (incl (γ t)).2.im = 0))

/-- A trajectory through the torus tends to a pole on the sphere. -/
theorem tendsto_sphere (h0 : (incl (γ 0)).1 2 = 0) {l : Filter ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hl : Tendsto profile l (𝓝 σ)) :
    Tendsto (fun t => (incl (γ t)).1) l (𝓝 (EuclideanSpace.single 2 σ)) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : Tendsto (fun t => √(1 - profile t ^ 2)) l (𝓝 0) := by
    have := ((hl.pow 2).const_sub 1).sqrt
    rwa [hσ2, sub_self, sqrt_zero] at this
  have hb : ∀ i : Fin 3, i ≠ 2 → ∀ t, |(incl (γ t)).1 i| ≤ √(1 - profile t ^ 2) := fun i hi t => by
    refine abs_le_sqrt ?_
    have := sum_sq (γ t)
    rw [coord_two_eq hγ h0] at this
    fin_cases i
    · simp only [Fin.zero_eta]
      nlinarith
    · simp only [Fin.mk_one]
      nlinarith
    · exact absurd rfl hi
  have hp : Tendsto (fun t => fun i => (incl (γ t)).1 i) l
      (𝓝 fun i => (EuclideanSpace.single 2 σ : E3) i) := tendsto_pi_nhds.2 fun i => by
    fin_cases i
    · simpa using squeeze_zero_norm (fun t => hb 0 (by decide) t) hs
    · simpa using squeeze_zero_norm (fun t => hb 1 (by decide) t) hs
    · simpa [coord_two_eq hγ h0] using hl
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hp

omit hγ

/-- The zero over `σ e₂` and `ν`. -/
def critical (σ ν : ℝ) (hσ : σ = 1 ∨ σ = -1) (hν : ν = 1 ∨ ν = -1) : Space :=
  (⟨EuclideanSpace.single 2 σ, by rcases hσ with rfl | rfl <;> simp⟩,
    ⟨(ν : ℂ), mem_sphere_zero_iff_norm.2 (by rcases hν with rfl | rfl <;> simp)⟩)

theorem incl_critical (σ ν : ℝ) (hσ : σ = 1 ∨ σ = -1) (hν : ν = 1 ∨ ν = -1) :
    incl (critical σ ν hσ hν) = (EuclideanSpace.single 2 σ, (ν : ℂ)) := rfl

/-- A point of the product is determined by its point of `ℝ³ × ℂ`. -/
theorem incl_injective : Function.Injective incl := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The inclusion reads limits. -/
theorem tendsto_of_incl {l : Filter ℝ} {γ : ℝ → Space} {p : Space}
    (h1 : Tendsto (fun t => (incl (γ t)).1) l (𝓝 (incl p).1))
    (h2 : Tendsto (fun t => (incl (γ t)).2) l (𝓝 (incl p).2)) : Tendsto γ l (𝓝 p) :=
  (tendsto_subtype_rng.2 h1).prodMk_nhds (tendsto_subtype_rng.2 h2)

/-- The zeros are the four points over the poles and `±1`. -/
theorem field_eq_zero_iff_critical (p : Space) : field p = 0 ↔
    (p = critical (-1) (-1) (Or.inr rfl) (Or.inr rfl) ∨
      p = critical (-1) 1 (Or.inr rfl) (Or.inl rfl)) ∨
    (p = critical 1 (-1) (Or.inl rfl) (Or.inr rfl) ∨
      p = critical 1 1 (Or.inl rfl) (Or.inl rfl)) := by
  rw [field_eq_zero_iff]
  constructor
  · rintro ⟨h2, hi⟩
    have hs := sum_sq p
    have hc := sum_sq_circle p
    have h0 : (incl p).1 0 = 0 := by nlinarith
    have h1 : (incl p).1 1 = 0 := by nlinarith
    have hr : (incl p).2.re ^ 2 = 1 := by nlinarith
    have key : ∀ σ ν hσ hν, (incl p).1 2 = σ → (incl p).2.re = ν → p = critical σ ν hσ hν :=
      fun σ ν hσ hν hσ' hν' => incl_injective (Prod.ext
        (by ext i; fin_cases i <;> simp [incl_critical, h0, h1, hσ'])
        (Complex.ext (by simp [incl_critical, hν']) (by simp [incl_critical, hi])))
    rcases sq_eq_one_iff.1 h2 with h | h <;> rcases sq_eq_one_iff.1 hr with h' | h'
    exacts [Or.inr (Or.inr (key _ _ _ _ h h')), Or.inr (Or.inl (key _ _ _ _ h h')),
      Or.inl (Or.inr (key _ _ _ _ h h')), Or.inl (Or.inl (key _ _ _ _ h h'))]
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp [incl_critical]

/-- Every point is on a trajectory. -/
theorem exists_trajectory (q : Space) : ∃ γ : ℝ → Space, γ 0 = q ∧ IsMIntegralCurve γ field := by
  have : CompactSpace Space := inferInstance
  exact Manifold.exists_isMIntegralCurve_of_compactSpace (contMDiff_field.of_le (by simp)) q

/-- The lower circle is where the trajectories come from the saddle over `1`. -/
theorem range_lowerCircle (i : Fin 1) : range (lowerCircle i) =
    {q ∈ lower ∩ upper | ∃ γ : ℝ → Space, IsMIntegralCurve γ field ∧ γ 0 = q ∧
      Tendsto γ atBot (𝓝 (critical (-1) 1 (Or.inr rfl) (Or.inl rfl)))} := by
  have hset : range (lowerCircle i) = Manifold3.circleSet lowerCircle := by
    ext q
    rw [Manifold3.mem_circleSet]
    exact ⟨fun ⟨u, hu⟩ => ⟨i, u, hu⟩, fun ⟨_, u, hu⟩ => ⟨u, hu⟩⟩
  rw [hset]
  ext q
  constructor
  · intro hq
    have hS := FloerAnalysis.SphereCircleFinger.mem_torus_of_mem_circles (Or.inl hq)
    have h1 := (FloerAnalysis.SphereCircleFinger.mem_lowerCircle hS).1 hq
    obtain ⟨γ, rfl, hγ⟩ := exists_trajectory q
    have h0 : (incl (γ 0)).1 2 = 0 := le_antisymm hS.1 hS.2
    refine ⟨hS, γ, hγ, rfl, tendsto_of_incl ?_ ?_⟩
    · rw [incl_critical]
      exact tendsto_sphere hγ h0 (Or.inr rfl) tendsto_profile_atBot
    · rw [incl_critical, Complex.ofReal_one]
      refine tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => ?_)
      exact (lower_eq_one hγ h0 (by simp [incl, h1]) ht).symm
  · rintro ⟨hS, γ, hγ, rfl, hlim⟩
    have h0 : (incl (γ 0)).1 2 = 0 := le_antisymm hS.1 hS.2
    have hl : Tendsto (fun t => 1 - (incl (γ t)).2.re) atBot (𝓝 0) := by
      have := (((Complex.continuous_re.comp (continuous_snd.comp
        contMDiff_incl.continuous)).tendsto _).comp hlim).const_sub 1
      simpa [incl_critical] using this
    have hle : 1 - (incl (γ 0)).2.re ≤ 0 :=
      ge_of_tendsto hl ((eventually_le_atBot 0).mono fun t ht =>
        antitoneOn_lower hγ h0 ht self_mem_Iic ht)
    have hre : (incl (γ 0)).2.re = 1 := by nlinarith [sum_sq_circle (γ 0)]
    refine (FloerAnalysis.SphereCircleFinger.mem_lowerCircle hS).2 (Subtype.ext ?_)
    show (incl (γ 0)).2 = 1
    exact Complex.ext hre (by simpa using (by nlinarith [sum_sq_circle (γ 0)] :
      (incl (γ 0)).2.im = 0))

/-- The upper circle is where the trajectories go to the saddle over `1`. -/
theorem range_upperCircle (i : Fin 1) : range (upperCircle i) =
    {q ∈ lower ∩ upper | ∃ γ : ℝ → Space, IsMIntegralCurve γ field ∧ γ 0 = q ∧
      Tendsto γ atTop (𝓝 (critical 1 1 (Or.inl rfl) (Or.inl rfl)))} := by
  have hset : range (upperCircle i) = Manifold3.circleSet upperCircle := by
    ext q
    rw [Manifold3.mem_circleSet]
    exact ⟨fun ⟨u, hu⟩ => ⟨i, u, hu⟩, fun ⟨_, u, hu⟩ => ⟨u, hu⟩⟩
  have hlate : ∀ᶠ t in atTop, 3 / 8 ≤ profile t ∧ 0 ≤ t :=
    (tendsto_profile_atTop.eventually (Ici_mem_nhds (by norm_num))).and (eventually_ge_atTop 0)
  rw [hset]
  ext q
  constructor
  · intro hq
    have hS := FloerAnalysis.SphereCircleFinger.mem_torus_of_mem_circles (Or.inr hq)
    have h1 := (FloerAnalysis.SphereCircleFinger.mem_upperCircle hS).1 hq
    obtain ⟨γ, rfl, hγ⟩ := exists_trajectory q
    have h0 : (incl (γ 0)).1 2 = 0 := le_antisymm hS.1 hS.2
    refine ⟨hS, γ, hγ, rfl, tendsto_of_incl ?_ ?_⟩
    · rw [incl_critical]
      exact tendsto_sphere hγ h0 (Or.inl rfl) tendsto_profile_atTop
    · rw [incl_critical, Complex.ofReal_one]
      refine tendsto_const_nhds.congr' (hlate.mono fun t ht => ?_)
      refine (upper_eq_one hγ h0 ?_ ht.1 ht.2).symm
      show ((γ 0).2 : ℂ) = _
      rw [h1, Circle.coe_exp]
      rfl
  · rintro ⟨hS, γ, hγ, rfl, hlim⟩
    have h0 : (incl (γ 0)).1 2 = 0 := le_antisymm hS.1 hS.2
    set h := (incl (γ 0)).1 1 with hh
    have hl : Tendsto (fun t => 1 - ((incl (γ t)).2 * Complex.exp
        (-((h * (turn (profile t) + 1) : ℝ) * Complex.I))).re) atTop (𝓝 0) := by
      have := (((Complex.continuous_re.comp (continuous_snd.comp
        contMDiff_incl.continuous)).tendsto _).comp hlim).const_sub 1
      have e : 1 - (incl (critical 1 1 (Or.inl rfl) (Or.inl rfl))).2.re = 0 := by
        rw [incl_critical]
        simp
      rw [← e]
      refine this.congr' (hlate.mono fun t ht => ?_)
      simp [turn_eq_neg_one ht.1]
    have hle : 1 - ((incl (γ 0)).2 * Complex.exp (-((h : ℂ) * Complex.I))).re ≤ 0 := by
      refine ge_of_tendsto hl (hlate.mono fun t ht => ?_)
      have := monotoneOn_upper hγ h0 self_mem_Ici ht.2 ht.2
      simpa [← hh, profile_zero, turn_eq_zero (show (0 : ℝ) ≤ 1 / 8 by norm_num)] using this
    set D := (incl (γ 0)).2 * Complex.exp (-((h : ℂ) * Complex.I)) with hD
    have hn : ‖D‖ = 1 := by
      rw [hD, norm_mul, Complex.norm_exp]
      simp [incl, Circle.norm_coe]
    have hsq := Complex.sq_norm D
    rw [hn, Complex.normSq_apply] at hsq
    have hre : D.re = 1 := le_antisymm ((Complex.re_le_norm D).trans hn.le) (by linarith)
    have hD1 : D = 1 := Complex.ext hre (by simpa using (by nlinarith : D.im = 0))
    refine (FloerAnalysis.SphereCircleFinger.mem_upperCircle hS).2 (Subtype.ext ?_)
    rw [Circle.coe_exp]
    show (incl (γ 0)).2 = Complex.exp ((h : ℂ) * Complex.I)
    calc (incl (γ 0)).2 = D * Complex.exp ((h : ℂ) * Complex.I) := by
          rw [hD, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [hD1, one_mul]

/-- **The field is compatible with the diagram.** -/
theorem isCompatibleField : IsGeneratorSpinClass.IsCompatibleField lower upper lowerCircle
    upperCircle field := by
  refine ⟨contMDiff_field, critical (-1) (-1) (Or.inr rfl) (Or.inr rfl),
    critical 1 (-1) (Or.inl rfl) (Or.inr rfl),
    fun _ => critical (-1) 1 (Or.inr rfl) (Or.inl rfl),
    fun _ => critical 1 1 (Or.inl rfl) (Or.inl rfl), height, 0, ?_, ?_,
    fun i j _ => Subsingleton.elim i j, fun i j _ => Subsingleton.elim i j, ?_, ?_, fun q => ?_,
    ⟨?_, fun _ => ?_, fun _ => ?_, ?_⟩, contMDiff_height, height_increases,
    ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, range_lowerCircle, range_upperCircle⟩
  · rintro q (rfl | ⟨i, rfl⟩) <;> simp [lower, upper, critical]
  · rintro q (rfl | ⟨i, rfl⟩) <;> simp [lower, upper, critical]
  · rintro ⟨i, h⟩
    have := congrArg (fun q : Space => (q.2 : ℂ).re) h
    simp [critical] at this
    norm_num at this
  · rintro ⟨i, h⟩
    have := congrArg (fun q : Space => (q.2 : ℂ).re) h
    simp [critical] at this
    norm_num at this
  · rw [field_eq_zero_iff_critical]
    simp only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
  · exact hasStandardZero (Or.inr rfl) (Or.inr rfl) (incl_critical ..) (Equiv.refl _)
      fun i => by fin_cases i <;> norm_num
  · exact hasStandardZero (Or.inr rfl) (Or.inl rfl) (incl_critical ..) (Equiv.swap 0 2)
      fun i => by fin_cases i <;> simp [Equiv.swap_apply_def]
  · exact hasStandardZero (Or.inl rfl) (Or.inl rfl) (incl_critical ..) (Equiv.refl _)
      fun i => by fin_cases i <;> norm_num
  · exact hasStandardZero (Or.inl rfl) (Or.inr rfl) (incl_critical ..) (Equiv.refl _)
      fun i => by fin_cases i <;> norm_num
  · exact (height_sign q).1 (le_antisymm hq.1 hq.2)
  · exact (height_sign q).2.1 (not_le.1 hq.2)
  · exact (height_sign q).2.2 (not_le.1 hq.2)

end FurtherTheory.FingerGradient

end
