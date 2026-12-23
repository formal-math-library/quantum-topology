/-
The linearised equations near a line of zeros are invertible on functions with a symmetry.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Static
import Canon.Lemmas.SeibergWitten.ZeroLine.WeightedBound

/-!
# The estimate for functions with the half turn

Let `S (x, y)` be the linearised equations on the plane at a solution along a line of zeros with the
constants `c` and `m`. For odd `x` and even `y` with compact support the derivatives of `x` and `y`,
and `x` and `y` with the weight `fieldSize c m`, are bounded by `S (x, y)`. The constant does not
depend on `c` and `m`.

## Main results

* `SeibergWitten.ZeroLine.exists_integral_weight_le_of_le`: the estimate for all `x` and `y`, if `c`
  is not large.
* `SeibergWitten.ZeroLine.exists_integral_weight_le`: the estimate for odd `x` and even `y`.
-/

open MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c l : ℝ} {m z : ℂ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The density is large off the core. -/
theorem growth_le_add (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hc : 0 < c) (hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3) (z : ℂ) :
    growth c m z ≤ (4 + 2 * κ) * (c * (1 + c * ‖z‖ ^ 2)⁻¹ ^ 2) +
        (2 + 8 / κ) * density m g z ∧
      (c * ‖z‖ * (1 + c * ‖z‖ ^ 2)⁻¹) ^ 2 ≤ (2 + 8 / κ) * density m g z := by
  set t := c * ‖z‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hw := density_nonneg m g z
  have h1 : κ * t * growth c m z ≤ (8 + 2 * κ * t) * density m g z := by
    have h2 := mul_le_mul_of_nonneg_left (h.le_exp hκ hm hc z) (sq_nonneg ‖z‖)
    rw [← (norm_sections_sq m g z).1, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hκ hc).le
    have h4 : κ * c * (‖profileSection g z‖ ^ 2 * (2 * (4 / (κ * c) + ‖z‖ ^ 2))) =
        (8 + 2 * κ * t) * ‖profileSection g z‖ ^ 2 := by
      rw [ht]
      field_simp
      ring
    have h5 : ‖profileSection g z‖ ^ 2 ≤ density m g z := le_add_of_nonneg_right (sq_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 8 + 2 * κ * t by positivity)
    rw [ht] at *
    linarith
  have hK : κ * (2 + 8 / κ) = 2 * κ + 8 := by field_simp
  constructor
  · rcases le_total 1 t with h2 | h2
    · have h3 : growth c m z ≤ (2 + 8 / κ) * density m g z := by
        refine le_of_mul_le_mul_left ?_ (show 0 < κ * t by positivity)
        have h4 := mul_le_mul_of_nonneg_right h2 hw
        have h5 : κ * t * ((2 + 8 / κ) * density m g z) = t * (2 * κ + 8) * density m g z := by
          rw [← hK]
          ring
        rw [h5]
        linarith
      exact h3.trans (le_add_of_nonneg_left (by positivity))
    · have h3 : growth c m z ≤ c * (1 + κ / 2) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h4 := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖z‖)
        have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ * c ^ 2 by positivity)
        have h6 : 0 ≤ 2 * κ * c ^ 2 + κ ^ 2 * c ^ 2 := by positivity
        rw [growth_sq]
        rw [ht] at h5
        linarith
      have h4 : (1 / 2) ^ 2 ≤ (1 + t)⁻¹ ^ 2 := by
        gcongr
        rw [one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (4 + 2 * κ) * c by positivity)
      have h6 : 0 ≤ (2 + 8 / κ) * density m g z := by positivity
      linarith
  · have h2 : c * t ≤ (2 + 8 / κ) * density m g z * (1 + t) := by
      refine le_of_mul_le_mul_left ?_ hκ
      have h3 := mul_le_mul_of_nonneg_left (le_growth c m z) (mul_nonneg hκ.le ht0)
      have h4 : κ * ((2 + 8 / κ) * density m g z * (1 + t)) =
          (2 * κ + 8) * density m g z * (1 + t) := by
        rw [← hK]
        ring
      have h5 : 0 ≤ 2 * κ * density m g z + 8 * (density m g z * t) := by positivity
      rw [h4]
      linarith
    have h3 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h4 : (c * ‖z‖ * (1 + t)⁻¹) ^ 2 = c * t * (1 + t)⁻¹ * (1 + t)⁻¹ := by
      rw [ht]
      ring
    have h5 : 0 ≤ c * t * (1 + t)⁻¹ := by positivity
    rw [h4]
    refine (mul_le_of_le_one_right h5 h3).trans ?_
    rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)]

/-- The bound of `y₀`. -/
theorem integral_growth_mul_norm_sq_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hc : 0 < c) (hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) :
    ∫ z, growth c m z * ‖y z 0‖ ^ 2 ≤ ((4 + 2 * κ) * ((2 + 8 / κ) / (2 * κ) + 4) +
      (2 + 8 / κ) / (2 * κ)) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) h.contDiff hx hy hxc hyc
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have h1 := integral_mul_norm_sq_le (contDiff_apply hy 0) (hasCompactSupport_apply hyc 0) hc
  have hn {W : ℂ → ℝ} (hW : Continuous W) : Integrable fun z => W z * ‖y z 0‖ ^ 2 := by
    have h2 : HasCompactSupport fun z => ‖y z 0‖ ^ 2 :=
      hyc.comp_left (g := fun a : EuclideanSpace ℂ (Fin 2) => ‖a 0‖ ^ 2) (by simp)
    exact (hW.mul ((contDiff_apply hy 0).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      h2.mul_left
  have hq : Continuous fun z : ℂ => (1 + c * ‖z‖ ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun z : ℂ => 1 + c * ‖z‖ ^ 2).inv₀ fun z => by positivity
  have h2 (z : ℂ) : (c * ‖z‖ * (1 + c * ‖z‖ ^ 2)⁻¹) ^ 2 * ‖y z 0‖ ^ 2 +
      ‖2 * wirtingerBar (fun w => y w 0) z‖ ^ 2 ≤ (2 + 8 / κ) * (density m g z * ‖y z 0‖ ^ 2) +
        2 * (‖hessian κ m g x y z‖ ^ 2 + 2 * κ * ‖productVariation m g x y z‖ ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_right (growth_le_add hκ hm h hc hl z).2 (sq_nonneg ‖y z 0‖)
    have h5 := norm_wirtingerBar_apply_sq_le (m := m) (g := g) (x := x) (y := y) (z := z) hκ.le
    have h6 : ‖(hessian κ m g x y z).fst 0‖ ^ 2 ≤ ‖hessian κ m g x y z‖ ^ 2 := by
      rw [norm_hessian_sq, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    linarith
  have h3 (z : ℂ) : growth c m z * ‖y z 0‖ ^ 2 ≤ (4 + 2 * κ) *
      (c * (1 + c * ‖z‖ ^ 2)⁻¹ ^ 2 * ‖y z 0‖ ^ 2) +
        (2 + 8 / κ) * (density m g z * ‖y z 0‖ ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_right (growth_le_add hκ hm h hc hl z).1 (sq_nonneg ‖y z 0‖)
    linarith
  have h4 := h1.trans (integral_mono_of_nonneg (.of_forall fun z => by positivity)
    ((hi2.const_mul (2 + 8 / κ)).fun_add ((hi3.fun_add (hi1.const_mul (2 * κ))).const_mul 2))
      (.of_forall h2))
  have h5 := integral_mono (hn (contDiff_growth hc m).continuous)
    (((hn (continuous_const.mul (hq.pow 2))).const_mul (4 + 2 * κ)).fun_add
      (hi2.const_mul (2 + 8 / κ))) h3
  rw [integral_add (hi2.const_mul _) ((hi3.fun_add (hi1.const_mul _)).const_mul _),
    integral_const_mul, integral_const_mul, integral_add hi3 (hi1.const_mul _),
    integral_const_mul] at h4
  rw [integral_add ((hn (continuous_const.mul (hq.pow 2))).const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul] at h5
  have h6 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
  rw [integral_add hi1 hi2] at h6
  have h7 : 0 ≤ ∫ z, ‖productVariation m g x y z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h8 : 0 ≤ ∫ z, density m g z * ‖y z 0‖ ^ 2 :=
    integral_nonneg fun z => mul_nonneg (density_nonneg m g z) (sq_nonneg _)
  have h9 : (2 + 8 / κ) * ∫ z, density m g z * ‖y z 0‖ ^ 2 ≤
      (2 + 8 / κ) / (2 * κ) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hκ.le h7]
  have h10 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add h9 (show _ ≤
    4 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 by linarith [mul_nonneg hκ.le h8])))
      (show 0 ≤ 4 + 2 * κ by positivity)
  refine h5.trans ((add_le_add h10 h9).trans_eq ?_)
  ring

/-- The derivative of a pair is bounded by the derivatives of its components. -/
theorem norm_fderiv_sq_le_add (hx : DifferentiableAt ℝ x z) : ‖fderiv ℝ x z‖ ^ 2 ≤
    ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 + ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2 := by
  refine (Real.le_sqrt (norm_nonneg _) (by positivity)).1 (ContinuousLinearMap.opNorm_le_bound _
    (Real.sqrt_nonneg _) fun v => ?_)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← fderiv_coordinate hx, ← fderiv_coordinate hx,
    ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity), add_mul, ← mul_pow, ← mul_pow]
  gcongr <;> exact ContinuousLinearMap.le_opNorm _ _

/-- The size of the perturbation is bounded by the growth. -/
theorem fieldSize_le (hκ : 0 < κ) (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3)
    (z : ℂ) : fieldSize c m z ≤ (3 + κ) * growth l m z := by
  have h1 : ‖m‖ ^ (2 / 3 : ℝ) ≤ (1 + κ) * l := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg m)]
    norm_num
    have h2 : κ ≤ (1 + κ) ^ 3 := by nlinarith [mul_pos hκ hκ, mul_pos hκ (mul_pos hκ hκ)]
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos hl0 3).le
    rw [mul_pow]
    linarith [sq_nonneg ‖m‖]
  have h2 : ‖m‖ * ‖z‖ ≤ growth l m z := Real.le_sqrt_of_sq_le (by
    rw [mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg l))
  have h3 := le_growth l m z
  rw [fieldSize]
  linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + κ by positivity)]

/-- The estimate from the bounds of the functions. -/
private theorem integral_weight_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) {Γ C D : ℝ}
    (hΓ0 : 0 ≤ Γ) (hΓ : ∀ z, ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * growth l m z)
    (hC : ∫ z, growth l m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) ≤ C * ∫ z, ‖hessian κ m g x y z‖ ^ 2)
    (hD : ∫ z, growth l m z * ‖y z 0‖ ^ 2 ≤ D * ∫ z, ‖hessian κ m g x y z‖ ^ 2) :
    ∫ z, (‖fderiv ℝ x z‖ ^ 2 + ‖fderiv ℝ y z‖ ^ 2 +
      fieldSize c m z * (‖x z‖ ^ 2 + ‖y z‖ ^ 2)) ≤
        (9 + (72 * κ + 6 * Γ) * C + (3 + κ) * (C + D)) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have h1 := integral_norm_fderiv_apply_le hκ hm h hl0 hc hl hx hy hxc hyc hΓ
  have hi {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x)
      (i : Fin 2) : Integrable fun z => ‖fderiv ℝ (fun w => x w i) z‖ ^ 2 := by
    have h2 : HasCompactSupport fun z => ‖fderiv ℝ (fun w => x w i) z‖ ^ 2 :=
      ((hasCompactSupport_apply hxc i).fderiv (𝕜 := ℝ)).comp_left (g := fun a => ‖a‖ ^ 2) (by simp)
    exact (((contDiff_apply hx i).continuous_fderiv (by simp)).norm.pow
      2).integrable_of_hasCompactSupport h2
  have hG := contDiff_growth hl0 m
  have hB := integrable_mul_norm_sq hG.continuous hx hy hxc hyc
  have hY : Integrable fun z => growth l m z * ‖y z 0‖ ^ 2 := by
    have h2 : HasCompactSupport fun z => ‖y z 0‖ ^ 2 :=
      hyc.comp_left (g := fun a : EuclideanSpace ℂ (Fin 2) => ‖a 0‖ ^ 2) (by simp)
    exact (hG.continuous.mul ((contDiff_apply hy 0).continuous.norm.pow
      2)).integrable_of_hasCompactSupport h2.mul_left
  have h2 := integral_mono_of_nonneg (μ := volume) (f := fun z => ‖fderiv ℝ x z‖ ^ 2 +
    ‖fderiv ℝ y z‖ ^ 2 + fieldSize c m z * (‖x z‖ ^ 2 + ‖y z‖ ^ 2))
    (.of_forall fun z => add_nonneg (by positivity)
      (mul_nonneg (by unfold fieldSize; positivity) (by positivity)))
    ((((hi hx hxc 0).fun_add (hi hx hxc 1)).fun_add ((hi hy hyc 0).fun_add (hi hy hyc 1))).fun_add
      ((hB.fun_add hY).const_mul (3 + κ))) (.of_forall fun z => ?_)
  · rw [integral_add (((hi hx hxc 0).fun_add (hi hx hxc 1)).fun_add ((hi hy hyc 0).fun_add
      (hi hy hyc 1))) ((hB.fun_add hY).const_mul _), integral_add ((hi hx hxc 0).fun_add
        (hi hx hxc 1)) ((hi hy hyc 0).fun_add (hi hy hyc 1)), integral_add (hi hx hxc 0)
          (hi hx hxc 1), integral_add (hi hy hyc 0) (hi hy hyc 1), integral_const_mul,
      integral_add hB hY] at h2
    have h3 := mul_le_mul_of_nonneg_left hC (show 0 ≤ 72 * κ + 6 * Γ by positivity)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hC hD) (show 0 ≤ 3 + κ by positivity)
    linarith
  · have h3 := norm_fderiv_sq_le_add (hx.differentiable (by simp) z)
    have h4 := norm_fderiv_sq_le_add (hy.differentiable (by simp) z)
    have h5 := mul_le_mul_of_nonneg_right (fieldSize_le hκ hl0 hc hl z)
      (add_nonneg (sq_nonneg ‖x z‖) (sq_nonneg ‖y z‖))
    have h6 : ‖y z‖ ^ 2 = ‖y z 0‖ ^ 2 + ‖y z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    dsimp only
    rw [h6] at h5 ⊢
    linarith

/-- The part `β` of the spinor is large if `c` is not large. -/
private theorem exists_le_norm_betaSection_sq (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    {t : ℝ} (ht : 2 ≤ κ * t) (hc : c < 0 ∨ |c| ^ 3 ≤ t * ‖m‖ ^ 2) : ∃ l, 0 < l ∧ |c| ≤ l ∧
      2 * ‖m‖ ^ 2 ≤ κ * l ^ 3 ∧ ∀ z, 1 / (16 * κ * t) * growth l m z ≤ ‖betaSection m g z‖ ^ 2 := by
  have ht0 : 0 < t := pos_of_mul_pos_right (two_pos.trans_le ht) hκ.le
  have hmt := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖m‖)
  rcases le_or_gt (|c| ^ 3) (t * ‖m‖ ^ 2) with h1 | h1
  · have h2 : ((t * ‖m‖ ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = t * ‖m‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : 0 < (t * ‖m‖ ^ 2) ^ (1 / 3 : ℝ) := by positivity
    have h4 := le_of_pow_le_pow_left₀ three_ne_zero h3.le (h1.trans_eq h2.symm)
    have h5 : 2 * ‖m‖ ^ 2 ≤ κ * ((t * ‖m‖ ^ 2) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [h2]
      linarith
    refine ⟨_, h3, h4, h5, fun z => (one_div_mul_eq_div _ _).trans_le ?_⟩
    exact h.le_norm_betaSection_sq hκ hm h3 h4 h5 (by linarith) h2.le z
  · have hc0 : c < 0 := hc.resolve_right h1.not_ge
    rw [abs_of_neg hc0] at h1
    have h2 : 2 * ‖m‖ ^ 2 ≤ κ * (-c) ^ 3 := by
      linarith [mul_le_mul_of_nonneg_left h1.le hκ.le]
    refine ⟨-c, neg_pos.2 hc0, (abs_of_neg hc0).le, h2, fun z => ?_⟩
    have h3 := h.le_norm_betaSection_sq_of_neg hκ hm hc0 h2 z
    refine (one_div_mul_eq_div _ _).trans_le (le_trans ?_ h3)
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) (by linarith)

/-- **The linearised equations are invertible if `c` is not large**: the derivatives of `x` and `y`,
and `x` and `y` with the weight `fieldSize c m`, are bounded by the linearised equations. -/
theorem exists_integral_weight_le_of_le (hκ : 0 < κ) {t : ℝ} (ht : 2 ≤ κ * t) : ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → c < 0 ∨ |c| ^ 3 ≤ t * ‖m‖ ^ 2 →
      ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
        HasCompactSupport x → HasCompactSupport y → ∫ z, (‖fderiv ℝ x z‖ ^ 2 +
          ‖fderiv ℝ y z‖ ^ 2 + fieldSize c m z * (‖x z‖ ^ 2 + ‖y z‖ ^ 2)) ≤
            C * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have ht0 : 0 < t := pos_of_mul_pos_right (two_pos.trans_le ht) hκ.le
  set δ := 1 / (16 * κ * t) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  refine ⟨9 + (72 * κ + 6 * (κ * (Real.log (4 / δ) + 5) ^ 2)) * (64 / (κ * δ ^ 2)) + (3 + κ) *
    (64 / (κ * δ ^ 2) + 1 / (2 * κ * δ)), by positivity,
    fun {c m g} hm h h1 x y hx hy hxc hyc => ?_⟩
  obtain ⟨l, hl0, hc, hl, hβ⟩ := exists_le_norm_betaSection_sq hκ hm h ht h1
  refine integral_weight_le hκ hm h hl0 hc hl hx hy hxc hyc (by positivity)
    (h.norm_fderiv_sq_le_of_le hκ hm hl0 hc hl hδ0 hβ)
    (integral_growth_mul_le_of_le hκ hm h hl0 hl hx hy hxc hyc hδ0 hδ1 hβ) ?_
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) h.contDiff hx hy hxc hyc
  have h2 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
  have h3 : 0 ≤ ∫ z, ‖productVariation m g x y z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  rw [integral_add hi1 hi2] at h2
  have h4 := integral_mono_of_nonneg (μ := volume)
    (f := fun z => δ * (growth l m z * ‖y z 0‖ ^ 2))
    (.of_forall fun z => mul_nonneg hδ0.le (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))) hi2
    (.of_forall fun z => by
      have h4 := mul_le_mul_of_nonneg_right ((hβ z).trans (show _ ≤ density m g z from
        le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg ‖y z 0‖)
      rwa [mul_assoc] at h4)
  rw [integral_const_mul] at h4
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith [mul_nonneg hκ.le h3, mul_le_mul_of_nonneg_left h4 hκ.le]

/-- **The linearised equations are invertible on functions with the half turn**: for the solutions
along a line of zeros the derivatives of odd `x` and even `y`, and `x` and `y` with the weight
`fieldSize c m`, are bounded by the linearised equations, with a constant for all `c` and `m`. -/
theorem exists_integral_weight_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ},
    m ≠ 0 → IsPotential κ c m g → ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ y → HasCompactSupport x → HasCompactSupport y → (∀ z, x (-z) = -x z) →
        (∀ z, y (-z) = y z) → ∫ z, (‖fderiv ℝ x z‖ ^ 2 + ‖fderiv ℝ y z‖ ^ 2 +
          fieldSize c m z * (‖x z‖ ^ 2 + ‖y z‖ ^ 2)) ≤
            C * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨C, t, hC, ht, hle⟩ := exists_integral_growth_mul_le hκ
  obtain ⟨C', hC', hle'⟩ := exists_integral_weight_le_of_le hκ ht
  refine ⟨C' + (9 + (72 * κ + 6 * (κ * (Real.log 400 + 5) ^ 2)) * C +
    (3 + κ) * (C + ((4 + 2 * κ) * ((2 + 8 / κ) / (2 * κ) + 4) + (2 + 8 / κ) / (2 * κ)))),
    by positivity, fun {c m g} hm h x y hx hy hxc hyc hxo hye => ?_⟩
  rw [add_mul]
  by_cases h1 : c < 0 ∨ |c| ^ 3 ≤ t * ‖m‖ ^ 2
  · exact (hle' hm h h1 x y hx hy hxc hyc).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨h2, h3⟩ := not_or.1 h1
    have hc0 := not_lt.1 h2
    rw [abs_of_nonneg hc0, not_le] at h3
    have hc : 0 < c := hc0.lt_of_ne fun h4 => by
      rw [← h4] at h3
      norm_num at h3
      exact h3.not_ge (mul_nonneg (pos_of_mul_pos_right (two_pos.trans_le ht) hκ.le).le
        (sq_nonneg _))
    have hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3 := by
      linarith [mul_le_mul_of_nonneg_left h3.le hκ.le,
        mul_le_mul_of_nonneg_right ht (sq_nonneg ‖m‖)]
    exact (integral_weight_le hκ hm h hc (abs_of_pos hc).le hl hx hy hxc hyc (by positivity)
      (h.norm_fderiv_sq_le_of_pos hκ hm hc hl) (hle hm h hc h3.le x y hx hy hxc hyc hxo hye)
      (integral_growth_mul_norm_sq_le hκ hm h hc hl hx hy hxc hyc)).trans
        (le_add_of_nonneg_left (by positivity))

end SeibergWitten.ZeroLine
