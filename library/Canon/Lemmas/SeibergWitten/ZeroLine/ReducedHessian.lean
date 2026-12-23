/-
The linearised equations near a line of zeros without the second part of the spinor.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.NearEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.SliceError

/-!
# The linearised equations without `β`

Near the ray of vortices the part `β` of the solutions along a line of zeros is small. For `β = 0`
the linearised equations on the planes are the linearised vortex equation of the slow part and its
adjoint for the fast part. They are `hessian κ 0 g`, with the potential `g` of the solution.

## Main results

* `SeibergWitten.ZeroLine.exists_integral_mixed_eq`: the products of the derivatives along the base
  with these equations.
* `SeibergWitten.ZeroLine.exists_integral_fast_le`: the fast part in a plane.
* `SeibergWitten.ZeroLine.exists_integral_slow_le`: the slow part in a plane.
* `SeibergWitten.ZeroLine.integral_norm_fderiv_base_sq_le`: the derivatives along the base.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

section Terms

variable (m : ℂ) (g : ℂ → ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ)

theorem hessian_zero : hessian κ 0 g x y z = WithLp.toLp 2
    (adjointLinearised κ (realConnection g) (profileSection g) y z,
      linearised κ (realConnection g) (profileSection g) x z) := by
  have h1 : betaSection 0 g z = 0 := zero_mul _
  have h2 (a : EuclideanSpace ℂ (Fin 2)) : bracketFirst κ a !₂[0, 0] = 0 := by
    ext i
    fin_cases i <;> simp [bracketFirst]
  have h3 : (!₂[0, 0] : EuclideanSpace ℂ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [hessian, hessianFirst, hessianSecond, h1, h2, add_zero, mul_zero, zero_mul, zero_mul, h3,
    smul_zero, sub_zero]

/-- The terms with the part `β` of the solution. -/
theorem norm_hessian_sub_hessian_zero_sq (hκ : 0 ≤ κ) :
    ‖hessian κ m g x y z - hessian κ 0 g x y z‖ ^ 2 =
      2 * κ * ‖betaSection m g z‖ ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) := by
  rw [hessian_zero, hessian, hessianFirst, hessianSecond, ← WithLp.toLp_sub, Prod.mk_sub_mk,
    add_sub_cancel_left, sub_sub_cancel_left, WithLp.prod_norm_sq_eq_of_L2]
  have h1 (v : EuclideanSpace ℂ (Fin 2)) :
      ‖(√(2 * κ) : ℂ) • v‖ ^ 2 = 2 * κ * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
    rw [norm_smul, mul_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, bracketFirst, h1, h1, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [mul_pow]
  ring

end Terms

/-- The derivative of the equations in the constant. -/
private theorem exists_norm_deriv_hessian_zero_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ}
    {G : ℝ → ℂ → ℝ}, m ≠ 0 → (∀ c, IsPotential κ c m (G c)) →
      ∀ {x y : ℂ → EuclideanSpace ℂ (Fin 2)}, ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → ∀ (c : ℝ) (z : ℂ),
        ‖(deriv (fun s => hessian κ 0 (G s) x y z) c).fst‖ ≤
            C * (‖z‖ + (√(fieldSize c m z))⁻¹) * ‖y z‖ ∧
          ‖(deriv (fun s => hessian κ 0 (G s) x y z) c).snd‖ ≤
            C * (‖z‖ + (√(fieldSize c m z))⁻¹) * ‖x z‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_le hκ
  refine ⟨(2 * √(2 * κ) + 1) * C, by positivity, fun {m G} hm hG {x y} hx hy c z => ?_⟩
  have h1 := (contDiff_hessian_family (κ := κ) (m := 0) (x := fun _ : ℝ => x) (y := fun _ => y)
    (contDiff_of_isPotential hκ hm hG) (hx.comp contDiff_snd) (hy.comp contDiff_snd)).comp
      (contDiff_id.prodMk (contDiff_const (c := z)))
  have h2 : HasDerivAt (fun s => hessian κ 0 (G s) x y z) _ c :=
    (h1.differentiable (by simp) c).hasDerivAt
  have h3 : HasDerivAt (fun s => (hessian κ 0 (G s) x y z).fst) _ c :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp_hasDerivAt c h2
  have h4 : HasDerivAt (fun s => (hessian κ 0 (G s) x y z).snd) _ c :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp_hasDerivAt c h2
  rw [← h2.deriv] at h3 h4
  constructor
  · refine h3.le_of_lip' (by positivity) ?_
    filter_upwards [h hm hG c z] with s hs
    rw [hessian_zero, hessian_zero]
    refine (norm_linearised_sub_le (κ := κ) y hs.1 hs.2.1).2.trans_eq ?_
    rw [Real.norm_eq_abs]
    ring
  · refine h4.le_of_lip' (by positivity) ?_
    filter_upwards [h hm hG c z] with s hs
    rw [hessian_zero, hessian_zero]
    refine (norm_linearised_sub_le (κ := κ) x hs.1 hs.2.1).1.trans_eq ?_
    rw [Real.norm_eq_abs]
    ring

/-- **The products with the derivatives along the base.** Only the derivative of the constant is
left in their integral. -/
theorem exists_integral_mixed_eq (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {c : ℂ → ℝ}
    {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, IsPotential κ (c b) m (g b)) →
      ∀ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → ∃ E : ℂ × ℂ → ℝ, Integrable E ∧
          ∫ p : ℂ × ℂ, ((inner ℂ (baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2)
              (hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst).re +
            (inner ℂ (baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2)
              (hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).snd).re) = ∫ p, E p ∧
          ∀ p, |E p| ≤ C * ‖fderiv ℝ c p.1‖ * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹) *
            (‖x p.1 p.2‖ * ‖y p.1 p.2‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_deriv_hessian_zero_le hκ
  refine ⟨2 * C, by positivity, fun {m c g} hm hc hg x y hx hy hxc hyc => ?_⟩
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun b => G (c b) := funext fun b => (hG (c b)).eq hκ hm (hg b)
  have hGs := contDiff_of_isPotential hκ hm hG
  set E : ℂ → ℂ × ℂ → ℝ := fun σ p => fderiv ℝ c p.1 σ * (inner ℂ (twist σ (x p.1 p.2) (y p.1 p.2))
    (deriv (fun s => hessian κ 0 (G s) (x p.1) (y p.1) p.2) (c p.1))).re with hE
  have h1 (σ : ℂ) := two_mul_integral_inner_twist (κ := κ) (m := 0) hGs hc hx hy hxc hyc σ σ
  have h2 (σ : ℂ) := integrable_mixed (κ := κ) (m := 0) hGs hc hx hy hxc hyc σ σ
  have h3 (p : ℂ × ℂ) : (inner ℂ (baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2)
      (hessian κ 0 (G (c p.1)) (x p.1) (y p.1) p.2).fst).re +
        (inner ℂ (baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2)
          (hessian κ 0 (G (c p.1)) (x p.1) (y p.1) p.2).snd).re =
      (inner ℂ (twist 1 (baseDeriv x 1 p.1 p.2) (baseDeriv y 1 p.1 p.2))
        (hessian κ 0 (G (c p.1)) (x p.1) (y p.1) p.2)).re +
      (inner ℂ (twist I (baseDeriv x I p.1 p.2) (baseDeriv y I p.1 p.2))
        (hessian κ 0 (G (c p.1)) (x p.1) (y p.1) p.2)).re := by
    simp only [twist, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      inner_add_left, inner_sub_left, conj_I, map_one, one_smul, add_re, sub_re, neg_smul,
      inner_neg_left, neg_re]
    ring
  simp only [h3]
  refine ⟨fun p => -(1 / 2) * (E 1 p + E I p), ((h1 1).1.add (h1 I).1).const_mul _, ?_, fun p => ?_⟩
  · rw [integral_add (h2 1) (h2 I), integral_const_mul, integral_add (h1 1).1 (h1 I).1]
    linarith [(h1 1).2, (h1 I).2]
  · have h4 (σ : ℂ) (hσ : ‖σ‖ = 1) : |E σ p| ≤ ‖fderiv ℝ c p.1‖ *
        (2 * C * (‖p.2‖ + (√(fieldSize (c p.1) m p.2))⁻¹) * (‖x p.1 p.2‖ * ‖y p.1 p.2‖)) := by
      obtain ⟨h5, h6⟩ := h hm hG (contDiff_slice hx p.1) (contDiff_slice hy p.1) (c p.1) p.2
      rw [hE, abs_mul]
      refine mul_le_mul (((fderiv ℝ c p.1).le_opNorm σ).trans_eq (by rw [hσ, mul_one])) ?_
        (abs_nonneg _) (norm_nonneg _)
      refine (abs_re_le_norm _).trans ?_
      rw [twist, WithLp.prod_inner_apply]
      refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
        (norm_inner_le_norm _ _)).trans ?_)
      simp only [norm_smul, hσ, norm_conj, one_mul]
      have h7 := mul_le_mul_of_nonneg_left h5 (norm_nonneg (x p.1 p.2))
      have h8 := mul_le_mul_of_nonneg_left h6 (norm_nonneg (y p.1 p.2))
      refine (add_le_add h7 h8).trans_eq ?_
      ring
    rw [abs_mul, abs_neg, abs_of_pos one_half_pos]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h4 1 norm_one)
      (h4 I norm_I))) one_half_pos.le).trans_eq ?_
    ring

section Plane

/-- **The fast part** in a plane. -/
theorem exists_integral_fast_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ},
    m ≠ 0 → IsPotential κ c m g → ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y →
      HasCompactSupport y → ∫ z, (fieldSize c m z * ‖y z‖ ^ 2 + ‖fderiv ℝ y z‖ ^ 2) ≤
        C * ∫ z, (‖adjointLinearised κ (realConnection g) (profileSection g) y z‖ ^ 2 +
          ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_integral_norm_betaSection_le hκ
  refine ⟨C * (2 + 4 * κ), by positivity, fun {c m g} hm hg y hy hyc => ?_⟩
  have h1 := h hm hg 0 y contDiff_const hy .zero hyc
  have hF : Continuous (fieldSize c m) :=
    (continuous_const.add (continuous_const.mul continuous_norm)).add continuous_const
  have hi {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => f z * ‖y z‖ ^ 2 :=
    (hf.mul (hy.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hyc.mono fun z hz hz' => hz (by simp [hz']))
  have hd : Integrable fun z => ‖fderiv ℝ y z‖ ^ 2 :=
    integrable_norm_sq (hy.continuous_fderiv (by simp)) (hyc.fderiv ℝ)
  have h0 (z : ℂ) : ‖hessian κ 0 g 0 y z‖ ^ 2 =
      ‖adjointLinearised κ (realConnection g) (profileSection g) y z‖ ^ 2 := by
    rw [hessian_zero, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      (linearised_of_eventuallyEq_zero .rfl).1, norm_zero, zero_pow two_ne_zero, add_zero]
  have hH (m : ℂ) := integrable_comp_hessian (κ := κ) (m := m) (x := 0) hg.contDiff contDiff_const
    hy .zero hyc (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have h2 := hH 0
  simp only [h0] at h2
  have hb : Integrable fun z => ‖betaSection m g z‖ ^ 2 * ‖y z‖ ^ 2 :=
    hi ((contDiff_sections hg.contDiff).2.continuous.norm.pow 2)
  refine (integral_mono ((hi hF).fun_add hd) ((hb.fun_add (hi hF)).fun_add hd)
    fun z => ?_).trans (le_trans (by simpa using h1) ?_)
  · dsimp only
    linarith [mul_nonneg (sq_nonneg ‖betaSection m g z‖) (sq_nonneg ‖y z‖)]
  · rw [mul_assoc, ← integral_const_mul (2 + 4 * κ)]
    refine mul_le_mul_of_nonneg_left (integral_mono (hH m) ((h2.fun_add hb).const_mul _)
      fun z => ?_) hC.le
    have h3 := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (hessian κ m g 0 y z -
      hessian κ 0 g 0 y z) (hessian κ 0 g 0 y z)) 2).trans add_sq_le
    rw [sub_add_cancel, norm_hessian_sub_hessian_zero_sq _ _ _ _ _ hκ.le, h0, Pi.zero_apply,
      norm_zero, zero_pow two_ne_zero, zero_add] at h3
    refine h3.trans ?_
    have h4 := mul_nonneg (show 0 ≤ 4 * κ by positivity)
      (sq_nonneg ‖adjointLinearised κ (realConnection g) (profileSection g) y z‖)
    have h5 := mul_nonneg (sq_nonneg ‖betaSection m g z‖) (sq_nonneg ‖y z‖)
    linarith

/-- **The slow part** in a plane. -/
theorem exists_integral_slow_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ},
    m ≠ 0 → IsPotential κ c m g → ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x →
      HasCompactSupport x → ∫ z, ‖fderiv ℝ x z‖ ^ 2 ≤
        C * ∫ z, (‖linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 +
          fieldSize c m z * ‖x z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sections_sq_le hκ
  refine ⟨(16 + 8 * κ) * (1 + C), by positivity, fun {c m g} hm hg x hx hxc => ?_⟩
  have hF : Continuous (fieldSize c m) :=
    (continuous_const.add (continuous_const.mul continuous_norm)).add continuous_const
  have h0 := integrable_norm_wirtinger_sq (contDiff_apply hx 0) (hasCompactSupport_apply hxc 0)
  have h1 := integrable_norm_wirtinger_sq (contDiff_apply hx 1) (hasCompactSupport_apply hxc 1)
  have h2 := integral_norm_fderiv_sq_le (contDiff_apply hx 0) (hasCompactSupport_apply hxc 0)
  have h3 := integral_norm_fderiv_sq_le (contDiff_apply hx 1) (hasCompactSupport_apply hxc 1)
  rw [← integral_norm_wirtinger_sq (contDiff_apply hx 0) (hasCompactSupport_apply hxc 0)] at h2
  have e0 (z : ℂ) : ‖hessian κ 0 g x 0 z‖ ^ 2 =
      ‖linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 := by
    rw [hessian_zero, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      (linearised_of_eventuallyEq_zero .rfl).2, norm_zero, zero_pow two_ne_zero, zero_add]
  have h4 := integrable_comp_hessian (κ := κ) (m := 0) (y := 0) hg.contDiff hx contDiff_const hxc
    .zero (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have h5 : Integrable fun z => fieldSize c m z * ‖x z‖ ^ 2 :=
    (hF.mul (hx.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hxc.mono fun z hz hz' => hz (by simp [hz']))
  have h6 {i : Fin 2} : Integrable fun z => ‖fderiv ℝ (fun w => x w i) z‖ ^ 2 :=
    integrable_norm_sq ((contDiff_apply hx i).continuous_fderiv (by simp))
      ((hasCompactSupport_apply hxc i).fderiv ℝ)
  have h7 : ∫ z, ‖fderiv ℝ x z‖ ^ 2 ≤ (∫ z, ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2) +
      ∫ z, ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2 := by
    rw [← integral_add h6 h6]
    exact integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (h6.add h6)
      (.of_forall fun z => norm_fderiv_sq_le_add (hx.differentiable (by simp) z))
  simp only [← e0]
  refine h7.trans ((add_le_add h2 h3).trans ?_)
  rw [← integral_add h0.1 h1.2, ← integral_const_mul]
  refine integral_mono (h0.1.add h1.2) ((h4.add h5).const_mul _) fun z => ?_
  obtain ⟨h8, -, h9⟩ := h hm hg z
  have h10 := norm_wirtinger_sq_add_le (m := 0) (x := x) (y := 0) hκ.le
    (hg.contDiff.differentiable (by simp) z) h8 h9
  rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h10
  refine h10.trans ?_
  rw [mul_assoc (16 + 8 * κ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h11 := mul_nonneg (fieldSize_pos hm c z).le (sq_nonneg ‖x z‖)
  linarith [mul_nonneg hC.le (sq_nonneg ‖hessian κ 0 g x 0 z‖)]

end Plane

section Base

variable {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
  (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
include hx

theorem continuous_base :
    (Continuous fun p : ℂ × ℂ => baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2) ∧
      Continuous fun p : ℂ × ℂ => baseDeriv x 1 p.1 p.2 - I • baseDeriv x I p.1 p.2 := by
  have h1 := (contDiff_baseDeriv hx 1).continuous
  have h2 : Continuous fun p : ℂ × ℂ => I • baseDeriv x I p.1 p.2 :=
    (contDiff_baseDeriv hx I).continuous.const_smul I
  exact ⟨h1.add h2, h1.sub h2⟩

variable (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
include hxc

theorem hasCompactSupport_base :
    (HasCompactSupport fun p : ℂ × ℂ => baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2) ∧
      HasCompactSupport fun p : ℂ × ℂ => baseDeriv x 1 p.1 p.2 - I • baseDeriv x I p.1 p.2 := by
  have h1 := hasCompactSupport_baseDeriv hx hxc 1
  have h2 : HasCompactSupport fun p : ℂ × ℂ => I • baseDeriv x I p.1 p.2 :=
    (hasCompactSupport_baseDeriv hx hxc I).comp_left (g := fun v => I • v) (smul_zero I)
  exact ⟨h1.add h2, h1.sub h2⟩

/-- **The derivatives along the base** are bounded by each half of them. -/
theorem integral_norm_fderiv_base_sq_le :
    ∫ p : ℂ × ℂ, ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 ≤
        ∫ p : ℂ × ℂ, ‖baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2‖ ^ 2 ∧
      ∫ p : ℂ × ℂ, ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 ≤
        ∫ p : ℂ × ℂ, ‖baseDeriv x 1 p.1 p.2 - I • baseDeriv x I p.1 p.2‖ ^ 2 := by
  have hi (v : ℂ) : Integrable fun p : ℂ × ℂ => ‖baseDeriv x v p.1 p.2‖ ^ 2 :=
    integrable_norm_sq (contDiff_baseDeriv hx v).continuous (hasCompactSupport_baseDeriv hx hxc v)
  have h1 : (Integrable fun p : ℂ × ℂ =>
      (inner ℂ (baseDeriv x 1 p.1 p.2) (I • baseDeriv x I p.1 p.2)).re) ∧
      ∫ p : ℂ × ℂ, (inner ℂ (baseDeriv x 1 p.1 p.2) (I • baseDeriv x I p.1 p.2)).re = 0 := by
    refine ⟨(((contDiff_baseDeriv hx 1).continuous.inner (𝕜 := ℂ)
      ((contDiff_baseDeriv hx I).const_smul I).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_baseDeriv hx hxc 1).mono fun p hp hp' => hp
          ((congrArg (inner ℂ · _) hp').trans (inner_zero_left _)))).re, ?_⟩
    simp only [fun (v : ℂ) (p : ℂ × ℂ) => baseDeriv_eq hx v p.1 p.2]
    exact integral_inner_I_smul hx hxc
  have h2 : ∫ p : ℂ × ℂ, ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 ≤
      (∫ p : ℂ × ℂ, ‖baseDeriv x 1 p.1 p.2‖ ^ 2) + ∫ p : ℂ × ℂ, ‖baseDeriv x I p.1 p.2‖ ^ 2 := by
    rw [← integral_add (hi 1) (hi I)]
    exact integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) ((hi 1).add (hi I))
      (.of_forall fun p => opNorm_sq_le _)
  constructor
  · refine h2.trans_eq ?_
    have h3 (p : ℂ × ℂ) : ‖baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2‖ ^ 2 =
        ‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
          2 * (inner ℂ (baseDeriv x 1 p.1 p.2) (I • baseDeriv x I p.1 p.2)).re := by
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_I, one_mul, RCLike.re_to_complex]
      ring
    simp only [h3]
    rw [integral_add ((hi 1).fun_add (hi I)) (h1.1.const_mul 2), integral_add (hi 1) (hi I),
      integral_const_mul, h1.2, mul_zero, add_zero]
  · refine h2.trans_eq ?_
    have h3 (p : ℂ × ℂ) : ‖baseDeriv x 1 p.1 p.2 - I • baseDeriv x I p.1 p.2‖ ^ 2 =
        ‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 -
          2 * (inner ℂ (baseDeriv x 1 p.1 p.2) (I • baseDeriv x I p.1 p.2)).re := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_I, one_mul, RCLike.re_to_complex]
      ring
    simp only [h3]
    rw [integral_sub ((hi 1).fun_add (hi I)) (h1.1.const_mul 2), integral_add (hi 1) (hi I),
      integral_const_mul, h1.2, mul_zero, sub_zero]

/-- **The two halves** of the derivatives along the base are adjoint. -/
theorem integral_inner_base (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2) :
    ∫ p : ℂ × ℂ, (inner ℂ (y p.1 p.2) (baseDeriv x 1 p.1 p.2 - I • baseDeriv x I p.1 p.2)).re =
      -∫ p : ℂ × ℂ,
        (inner ℂ (baseDeriv y 1 p.1 p.2 + I • baseDeriv y I p.1 p.2) (x p.1 p.2)).re := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  have h1 {σ : ℂ} (v : ℂ) : (Integrable fun p : ℂ × ℂ =>
      (inner ℂ (y p.1 p.2) (σ • baseDeriv x v p.1 p.2)).re) ∧
      (Integrable fun p : ℂ × ℂ => (inner ℂ (baseDeriv y v p.1 p.2) (σ • x p.1 p.2)).re) ∧
      ∫ p : ℂ × ℂ, (inner ℂ (y p.1 p.2) (σ • baseDeriv x v p.1 p.2)).re =
        -∫ p : ℂ × ℂ, (inner ℂ (baseDeriv y v p.1 p.2) (σ • x p.1 p.2)).re := by
    have h2 : ContDiff ℝ 1 fun p : ℂ × ℂ => inner ℂ (y p.1 p.2) (σ • x p.1 p.2) :=
      (hy.inner ℂ (hx.const_smul σ)).of_le (by simp)
    have h3 : HasCompactSupport fun p : ℂ × ℂ => inner ℂ (y p.1 p.2) (σ • x p.1 p.2) :=
      hxc.mono fun p hp hp' => hp (by simp [show x p.1 p.2 = 0 from hp'])
    have h4 : Integrable fun p : ℂ × ℂ => (inner ℂ (y p.1 p.2) (σ • baseDeriv x v p.1 p.2)).re :=
      ((hy.continuous.inner (𝕜 := ℂ) ((contDiff_baseDeriv hx
        v).const_smul σ).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_baseDeriv hx hxc v).mono fun p hp hp' => hp
            (by simp [show baseDeriv x v p.1 p.2 = 0 from hp']))).re
    have h5 : Integrable fun p : ℂ × ℂ => (inner ℂ (baseDeriv y v p.1 p.2) (σ • x p.1 p.2)).re :=
      (((contDiff_baseDeriv hy v).continuous.inner (𝕜 := ℂ)
        (hx.const_smul σ).continuous).integrable_of_hasCompactSupport
          (hxc.mono fun p hp hp' => hp (by simp [show x p.1 p.2 = 0 from hp']))).re
    refine ⟨h4, h5, eq_neg_of_add_eq_zero_left ?_⟩
    have h6 := AngularForm.integral_fderiv_apply_eq_zero (μ := volume) h2 h3 (v, 0)
    have h7 (p : ℂ × ℂ) : fderiv ℝ (fun p : ℂ × ℂ => inner ℂ (y p.1 p.2) (σ • x p.1 p.2)) p
        (v, 0) = inner ℂ (y p.1 p.2) (σ • baseDeriv x v p.1 p.2) +
          inner ℂ (baseDeriv y v p.1 p.2) (σ • x p.1 p.2) := by
      have h8 : HasFDerivAt (fun p : ℂ × ℂ => σ • x p.1 p.2) _ p :=
        (hx.differentiable (by simp) p).hasFDerivAt.const_smul σ
      rw [fderiv_inner_apply ℂ (hy.differentiable (by simp) p) h8.differentiableAt, h8.fderiv,
        baseDeriv_eq hx, baseDeriv_eq hy]
      rfl
    have h8 := integral_re (((h2.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (μ := volume) (h3.fderiv_apply ℝ (v, 0)))
    rw [h6, map_zero] at h8
    simp only [h7, map_add, RCLike.re_to_complex] at h8
    rwa [integral_add h4 h5] at h8
  obtain ⟨a1, a2, a3⟩ := h1 (σ := 1) 1
  obtain ⟨b1, b2, b3⟩ := h1 (σ := I) I
  simp only [one_smul] at a1 a2 a3
  have h4 (p : ℂ × ℂ) : (inner ℂ (baseDeriv y 1 p.1 p.2 + I • baseDeriv y I p.1 p.2)
      (x p.1 p.2)).re = (inner ℂ (baseDeriv y 1 p.1 p.2) (x p.1 p.2)).re -
        (inner ℂ (baseDeriv y I p.1 p.2) (I • x p.1 p.2)).re := by
    rw [inner_add_left, inner_smul_left, inner_smul_right, conj_I, add_re, neg_mul, neg_re]
    ring
  simp only [inner_sub_right, sub_re, h4]
  rw [integral_sub a1 b1, integral_sub a2 b2, a3, b3]
  ring

end Base

end SeibergWitten.ZeroLine
