/-
The planar estimate for the linearised equations at the solutions along a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.SharpEstimate

/-!
# The planar estimate

Let `S (x, y)` be the linearised equations on the plane at a solution along a line of zeros with the
constants `c` and `m`.  If `c` is positive and large, then the part `α` of the spinor has a zero,
and `x` is not bounded by `S (x, y)` there.  But `x` and `y` with the weight `|β|²`, `y` with the
weight `fieldSize c m` and the derivatives of `y` are bounded by `S (x, y)`, with a constant that
does not depend on `c` and `m`.

The functions `y₁ exp g` and the conjugate of `m̄ x₀` solve a massive system.  We multiply them with
a weight that is nearly `exp (-g)` but changes slowly.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_norm_betaSection_le`: the estimate.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c : ℝ} {m : ℂ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- A weight that makes `exp g` bounded and changes slowly. -/
private theorem exists_weight (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : 0 < c)
    (hl : 8 * ‖m‖ ^ 2 ≤ κ * c ^ 3) : ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ z,
      1 ≤ ψ z ^ 2 * Real.exp (2 * g z) ∧ ψ z ^ 2 * Real.exp (2 * g z) ≤ 256 ∧
        ‖2 * wirtingerBar (fun w => (ψ w : ℂ)) z‖ ^ 2 ≤ κ / 4 * (density m g z * ψ z ^ 2) := by
  have ha : 0 < 8 / (κ * c) := by positivity
  set a := 8 / (κ * c) with haeq
  have hac : κ * c * a = 8 := by
    rw [haeq]
    field_simp
  have hG (z : ℂ) : 0 < growth c m z := hc.trans_le (le_growth c m z)
  have hT (z : ℂ) : 0 < a + ‖z‖ ^ 2 := by positivity
  obtain ⟨ψ, hs, hψ0, hψ⟩ : ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ z, 0 < ψ z) ∧
      ∀ z, ψ z ^ 2 * growth c m z = 2 * (a + ‖z‖ ^ 2) := by
    have h0 (z : ℂ) : 0 < 2 * (a + ‖z‖ ^ 2) / growth c m z := div_pos (by positivity) (hG z)
    refine ⟨fun z => √(2 * (a + ‖z‖ ^ 2) / growth c m z), ((contDiff_const.mul (contDiff_const.add
      (contDiff_norm_sq ℝ))).div (contDiff_growth hc m) fun z => (hG z).ne').sqrt
        fun z => (h0 z).ne', fun z => Real.sqrt_pos.2 (h0 z), fun z => ?_⟩
    rw [Real.sq_sqrt (h0 z).le, div_mul_cancel₀ _ (hG z).ne']
  refine ⟨ψ, hs, fun z => ?_⟩
  have hE := Real.exp_pos (2 * g z)
  have h1 := h.le_exp hκ hm hc z
  have h2 := h.exp_le hκ hm hc (abs_of_pos hc).le (by linarith [sq_nonneg ‖m‖]) z
  have h3 := hψ z
  have hGz := hG z
  have h4 : 4 / (κ * c) = a / 2 := by
    rw [haeq]
    ring
  have h5 : (4 * κ * c)⁻¹ = a / 32 := by
    rw [haeq]
    field_simp
    norm_num
  rw [h4, div_le_iff₀ (by positivity)] at h1
  rw [h5, le_div_iff₀ (by positivity)] at h2
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hGz
    rw [mul_right_comm, h3]
    linarith [mul_pos hE ha]
  · refine le_of_mul_le_mul_right ?_ hGz
    rw [mul_right_comm, h3]
    linarith [mul_nonneg hE.le (sq_nonneg ‖z‖)]
  · have hd {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z (hf.differentiable (by simp) z)
    have h6 : (fun w : ℂ => (ψ w * ψ w : ℂ) * growth c m w) =
        fun w : ℂ => (2 * a + 2 * (w * conj w) : ℂ) := funext fun w => by
      rw [← sq, mul_conj']
      exact_mod_cast (hψ w).trans (mul_add _ _ _)
    have h7 := congrFun (congrArg wirtingerBar h6) z
    have hid := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z) differentiableAt_fun_id
    have hw : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_fun_id
    have hwc : DifferentiableAt ℝ (fun w : ℂ => conj w) z := conjCLE.differentiableAt
    rw [(wirtinger_mul ((hd hs).fun_mul (hd hs)) (hd (contDiff_growth hc m))).2,
      (wirtinger_mul (hd hs) (hd hs)).2, (wirtinger_add (differentiableAt_const _)
        ((hw.fun_mul hwc).const_mul _)).2, (wirtinger_const_mul _ (hw.fun_mul hwc)).2,
      (wirtinger_mul hw hwc).2, (wirtinger_conj hw).2, hid.1, hid.2,
      (wirtinger_of_differentiableAt (differentiableAt_const _)).2, deriv_id''] at h7
    simp only [map_one, zero_mul, mul_one, zero_add] at h7
    have h8 := wirtingerBar_growth hc m z
    have h9 : 2 * wirtingerBar (fun w => (ψ w : ℂ)) z * (ψ z * growth c m z ^ 3 : ℝ) =
        z * ((2 * growth c m z ^ 2 - (a + ‖z‖ ^ 2) * ‖m‖ ^ 2 : ℝ) : ℂ) := by
      have h10 : (ψ z : ℂ) ^ 2 * growth c m z = 2 * (a + ‖z‖ ^ 2) := by exact_mod_cast h3
      push_cast
      linear_combination (growth c m z : ℂ) ^ 2 * h7 - (ψ z : ℂ) ^ 2 * growth c m z / 2 * h8 -
        ‖m‖ ^ 2 * z / 2 * h10
    have h10 : ‖2 * wirtingerBar (fun w => (ψ w : ℂ)) z‖ * (ψ z * growth c m z) ≤ 2 * ‖z‖ := by
      have h11 := congrArg norm h9
      have h12 : |2 * growth c m z ^ 2 - (a + ‖z‖ ^ 2) * ‖m‖ ^ 2| ≤ 2 * growth c m z ^ 2 := by
        have h13 : a * ‖m‖ ^ 2 ≤ c ^ 2 := by
          refine le_of_mul_le_mul_left ?_ (mul_pos hκ hc)
          rw [← mul_assoc, hac]
          linarith
        have h14 := growth_sq c m z
        have h15 : 0 ≤ (a + ‖z‖ ^ 2) * ‖m‖ ^ 2 := by positivity
        exact abs_le.2 ⟨by linarith [sq_nonneg (growth c m z)], by linarith⟩
      rw [norm_mul, norm_mul z, norm_real, norm_real, Real.norm_eq_abs (_ - _),
        Real.norm_of_nonneg (mul_pos (hψ0 z) (pow_pos hGz 3)).le] at h11
      refine le_of_mul_le_mul_right ?_ (pow_pos hGz 2)
      have h13 := mul_le_mul_of_nonneg_left h12 (norm_nonneg z)
      linarith
    refine le_of_mul_le_mul_right ?_ (pow_pos (mul_pos (hψ0 z) hGz) 2)
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (mul_pos (hψ0 z) hGz).le) h10 2).trans ?_
    have h11 : κ / 4 * (density m g z * ψ z ^ 2) * (ψ z * growth c m z) ^ 2 =
        κ * (a + ‖z‖ ^ 2) ^ 2 * density m g z := by
      linear_combination κ / 4 * density m g z * (ψ z ^ 2 * growth c m z + 2 * (a + ‖z‖ ^ 2)) * h3
    have h12 : 4 ≤ κ * (a + ‖z‖ ^ 2) ^ 2 * Real.exp (2 * g z) := by
      have h13 : a * c ≤ (a + ‖z‖ ^ 2) * (Real.exp (2 * g z) * (2 * (a + ‖z‖ ^ 2))) := by
        refine mul_le_mul (by linarith [sq_nonneg ‖z‖]) ((le_growth c m z).trans (h1.trans ?_))
          hc.le (hT z).le
        gcongr
        linarith
      linarith [mul_le_mul_of_nonneg_left h13 hκ.le]
    have h13 : ‖z‖ ^ 2 * Real.exp (2 * g z) ≤ density m g z := by
      rw [← (norm_sections_sq m g z).1]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [h11, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h13 (by positivity))
    linarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg ‖z‖)]

section System

variable {ψ : ℂ → ℝ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z) (hg : DifferentiableAt ℝ g z)
  (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)
include hψ hg hx hy

/-- The system for `y₁ exp g` and the conjugate of `m̄ x₀`, with a weight. -/
private theorem weighted_system :
    2 * wirtinger (fun w => (ψ w : ℂ) * (Real.exp (g w) * y w 1)) z +
        I * √(2 * κ) * (ψ z * (-m * conj (x z 0))) =
      2 * conj (wirtingerBar (fun w => (ψ w : ℂ)) z) * (Real.exp (g z) * y z 1) +
        -(ψ z * Real.exp (g z)) * ((hessian κ m g x y z).fst 1 +
          I * √(2 * κ) * (profileSection g z * y z 0)) ∧
      2 * wirtingerBar (fun w => (ψ w : ℂ) * (-m * conj (x w 0))) z -
          I * √(2 * κ) * density m g z * (ψ z * (Real.exp (g z) * y z 1)) =
        2 * wirtingerBar (fun w => (ψ w : ℂ)) z * (-m * conj (x z 0)) +
          -(ψ z * Real.exp (g z)) * (betaSection m g z * conj ((hessian κ m g x y z).snd 0) +
            profileSection g z * (I * √(2 * κ) * conj (productVariation m g x y z))) := by
  obtain ⟨h1, h2⟩ := second_system (κ := κ) (m := m) hg hx hy
  have h3 : DifferentiableAt ℝ (fun w => (ψ w : ℂ)) z := ofRealCLM.differentiableAt.comp z hψ
  have h4 : DifferentiableAt ℝ (fun w => (Real.exp (g w) : ℂ) * y w 1) z :=
    (ofRealCLM.differentiableAt.comp z hg.exp).fun_mul (differentiableAt_apply hy 1)
  have h5 : DifferentiableAt ℝ (fun w => -m * conj (x w 0)) z :=
    (conjCLE.differentiableAt.comp z (differentiableAt_apply hx 0)).const_mul (-m)
  have h6 : wirtinger (fun w => (ψ w : ℂ)) z = conj (wirtingerBar (fun w => (ψ w : ℂ)) z) := by
    simpa only [conj_ofReal] using (wirtinger_conj h3).1
  rw [(wirtinger_mul h3 h4).1, (wirtinger_mul h3 h5).2, h6]
  constructor
  · linear_combination (ψ z : ℂ) * h1
  · linear_combination (ψ z : ℂ) * h2

end System

/-- The functions in the second bound are integrable. -/
private theorem integrable_second (hg : ContDiff ℝ ∞ g) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) : Integrable fun z =>
      ‖betaSection m g z‖ ^ 2 * ‖x z 0‖ ^ 2 + density m g z * ‖y z 1‖ ^ 2 := by
  have hn {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x)
      (i : Fin 2) {W : ℂ → ℝ} (hW : Continuous W) : Integrable fun z => W z * ‖x z i‖ ^ 2 := by
    have h1 : HasCompactSupport fun z => ‖x z i‖ ^ 2 :=
      hxc.comp_left (g := fun a : EuclideanSpace ℂ (Fin 2) => ‖a i‖ ^ 2) (by simp)
    exact (hW.mul ((contDiff_apply hx i).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      h1.mul_left
  exact (hn hx hxc 0 ((contDiff_sections hg).2.continuous.norm.pow 2)).fun_add
    (hn hy hyc 1 (continuous_density hg))

section Integrals

variable (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : 0 < c)
  (hl : 8 * ‖m‖ ^ 2 ≤ κ * c ^ 3) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
  (hxc : HasCompactSupport x) (hyc : HasCompactSupport y)
include hκ hm h hc hl hx hy hxc hyc

/-- The bound of `x₀` and `y₁`. -/
private theorem integral_second_le :
    κ * ∫ z, (‖betaSection m g z‖ ^ 2 * ‖x z 0‖ ^ 2 + density m g z * ‖y z 1‖ ^ 2) ≤
      2048 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨ψ, hψs, hψ⟩ := exists_weight hκ hm h hc hl
  have hψc : ContDiff ℝ ∞ fun w => (ψ w : ℂ) := ofRealCLM.contDiff.comp hψs
  let u (z : ℂ) : ℂ := ψ z * (Real.exp (g z) * y z 1)
  let v (z : ℂ) : ℂ := ψ z * (-m * conj (x z 0))
  have hu : ContDiff ℝ ∞ u :=
    hψc.mul ((ofRealCLM.contDiff.comp h.contDiff.exp).mul (contDiff_apply hy 1))
  have hv : ContDiff ℝ ∞ v :=
    hψc.mul (contDiff_const.mul (conjCLE.contDiff.comp (contDiff_apply hx 0)))
  have huc : HasCompactSupport u := (hasCompactSupport_apply hyc 1).mul_left.mul_left
  have hvc : HasCompactSupport v :=
    ((hasCompactSupport_apply hxc 0).comp_left (map_zero conj)).mul_left.mul_left
  have hs (z : ℂ) := weighted_system (κ := κ) (m := m) (hψs.differentiable (by simp) z)
    (h.contDiff.differentiable (by simp) z) (hx.differentiable (by simp) z)
    (hy.differentiable (by simp) z)
  have hE (z : ℂ) : (Real.exp (g z)) ^ 2 = Real.exp (2 * g z) := by
    rw [← Real.exp_nat_mul, Nat.cast_two]
  have hnE (z a : ℂ) : ‖-(ψ z * Real.exp (g z)) * a‖ ^ 2 ≤ 256 * ‖a‖ ^ 2 := by
    rw [norm_mul, norm_neg, norm_mul, norm_real, norm_real, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hE]
    exact mul_le_mul_of_nonneg_right (hψ z).2.1 (sq_nonneg _)
  have hnu (z : ℂ) : ‖u z‖ ^ 2 = ψ z ^ 2 * ‖(Real.exp (g z) : ℂ) * y z 1‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hnv (z : ℂ) : ‖v z‖ ^ 2 = ψ z ^ 2 * ‖-m * conj (x z 0)‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hB (z a : ℂ) : ‖2 * wirtingerBar (fun w => (ψ w : ℂ)) z‖ ^ 2 * ‖a‖ ^ 2 ≤
      κ / 4 * (density m g z * (ψ z ^ 2 * ‖a‖ ^ 2)) :=
    (mul_le_mul_of_nonneg_right (hψ z).2.2 (sq_nonneg ‖a‖)).trans_eq (by ring)
  have hD := density_nonneg m g
  have hDc := continuous_density h.contDiff (m := m)
  have hn {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport fun z => ‖f z‖ ^ 2 :=
    hf.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hi1 : Integrable fun z => ‖v z‖ ^ 2 + density m g z * ‖u z‖ ^ 2 :=
    ((hv.continuous.norm.pow 2).add (hDc.mul (hu.continuous.norm.pow
      2))).integrable_of_hasCompactSupport ((hn hvc).add (hn huc).mul_left)
  have hi2 : Integrable fun z => ‖v z‖ ^ 2 :=
    (hv.continuous.norm.pow 2).integrable_of_hasCompactSupport (hn hvc)
  have hi3 := integrable_productVariation h.contDiff hx hy hxc hyc (m := m)
  have hi4 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have hF : Integrable fun z => κ / 2 * ‖v z‖ ^ 2 + 512 * (‖(hessian κ m g x y z).snd 0‖ ^ 2 +
      2 * κ * ‖productVariation m g x y z‖ ^ 2) :=
    (hi2.const_mul _).fun_add (((integrable_comp_hessian h.contDiff hx hy hxc hyc
      (f := fun a => ‖a.snd 0‖ ^ 2) (by fun_prop) (by simp)).fun_add
        (hi3.1.const_mul (2 * κ))).const_mul 512)
  have h1 := sq_mul_integral_le hu hv huc hvc hDc hD hF (fun z => by positivity) √(2 * κ)
    (fun z => ?_)
  · rw [Real.sq_sqrt (by positivity)] at h1
    have h2 := integral_mono_of_nonneg (μ := volume) (f := fun z =>
      ‖2 * wirtinger u z + I * √(2 * κ) * v z‖ ^ 2 + (κ / 2 * ‖v z‖ ^ 2 + 512 *
        (‖(hessian κ m g x y z).snd 0‖ ^ 2 + 2 * κ * ‖productVariation m g x y z‖ ^ 2)))
      (.of_forall fun z => by positivity) ((hi1.const_mul (κ / 2)).fun_add
        ((hi4.const_mul 1024).fun_add ((hi3.1.fun_add hi3.2).const_mul (2048 * κ))))
      (.of_forall fun z => ?_)
    · rw [integral_add (hi1.const_mul _) ((hi4.const_mul 1024).fun_add
        ((hi3.1.fun_add hi3.2).const_mul _)), integral_add (hi4.const_mul 1024)
          ((hi3.1.fun_add hi3.2).const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul] at h2
      have h3 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
      have h4 : ∫ z, (‖betaSection m g z‖ ^ 2 * ‖x z 0‖ ^ 2 + density m g z * ‖y z 1‖ ^ 2) ≤
          ∫ z, (‖v z‖ ^ 2 + density m g z * ‖u z‖ ^ 2) := by
        refine integral_mono_of_nonneg (.of_forall fun z => ?_) hi1 (.of_forall fun z => ?_)
        · have := hD z
          positivity
        · have h4 := (hψ z).1
          have h5 : ‖betaSection m g z‖ ^ 2 ≤ ψ z ^ 2 * ‖m‖ ^ 2 := by
            rw [(norm_sections_sq m g z).2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖m‖)]
          have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖x z 0‖)
          have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4
            (sq_nonneg ‖y z 1‖)) (hD z)
          dsimp only
          rw [hnv, hnu, norm_mul, norm_mul, norm_neg, norm_conj, norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, hE]
          linarith
      have h5 : 0 ≤ ∫ z, (‖v z‖ ^ 2 + density m g z * ‖u z‖ ^ 2) := integral_nonneg fun z => by
        have := hD z
        positivity
      linarith [mul_le_mul_of_nonneg_left h4 hκ.le, mul_nonneg hκ.le h5]
    · have h2 := norm_add_sq_le (2 * conj (wirtingerBar (fun w => (ψ w : ℂ)) z) *
        (Real.exp (g z) * y z 1)) (-(ψ z * Real.exp (g z)) * ((hessian κ m g x y z).fst 1 +
          I * √(2 * κ) * (profileSection g z * y z 0)))
      rw [← (hs z).1] at h2
      have h3 := hnE z ((hessian κ m g x y z).fst 1 + I * √(2 * κ) * (profileSection g z * y z 0))
      have h4 := norm_add_sq_le ((hessian κ m g x y z).fst 1)
        (I * √(2 * κ) * (profileSection g z * y z 0))
      rw [norm_I_mul_sq hκ.le, norm_mul, mul_pow] at h4
      have h5 : ‖profileSection g z‖ ^ 2 ≤ density m g z := le_add_of_nonneg_right (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖y z 0‖))
        hκ.le
      have h7 : ‖2 * conj (wirtingerBar (fun w => (ψ w : ℂ)) z) * (Real.exp (g z) * y z 1)‖ ^ 2 ≤
          κ / 4 * (density m g z * ‖u z‖ ^ 2) := by
        rw [norm_mul, mul_pow, hnu, norm_mul, norm_conj, ← norm_mul]
        exact hB z _
      have h8 := norm_hessian_sq (κ := κ) (m := m) (g := g) (x := x) (y := y) z
      have h9 : 0 ≤ κ * ‖productVariation m g x y z‖ ^ 2 := by positivity
      dsimp only
      rw [h8]
      linarith [sq_nonneg ‖(hessian κ m g x y z).fst 0‖, sq_nonneg ‖(hessian κ m g x y z).snd 0‖,
        sq_nonneg ‖(hessian κ m g x y z).snd 1‖]
  · have h2 := norm_add_sq_le (2 * wirtingerBar (fun w => (ψ w : ℂ)) z * (-m * conj (x z 0)))
      (-(ψ z * Real.exp (g z)) * (betaSection m g z * conj ((hessian κ m g x y z).snd 0) +
        profileSection g z * (I * √(2 * κ) * conj (productVariation m g x y z))))
    rw [← (hs z).2, norm_mul (2 * _), mul_pow] at h2
    have h3 := hnE z (betaSection m g z * conj ((hessian κ m g x y z).snd 0) +
      profileSection g z * (I * √(2 * κ) * conj (productVariation m g x y z)))
    have h4 := norm_mul_add_mul_sq_le (betaSection m g z) (conj ((hessian κ m g x y z).snd 0))
      (profileSection g z) (I * √(2 * κ) * conj (productVariation m g x y z))
    rw [norm_I_mul_sq hκ.le, norm_conj, norm_conj, add_comm (‖betaSection m g z‖ ^ 2),
      ← density] at h4
    have h5 := hB z (-m * conj (x z 0))
    rw [← hnv] at h5
    linarith

/-- The equation for `y₁`. -/
private theorem integral_norm_del_sq_le :
    ∫ z, ‖del (realConnection g) (fun w => y w 1) z‖ ^ 2 ≤
      16390 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have hi1 := integrable_productVariation h.contDiff hx hy hxc hyc (m := m)
  have hi2 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have hi3 := integrable_second h.contDiff hx hy hxc hyc (m := m)
  have h1 := integral_mono_of_nonneg (μ := volume)
    (f := fun z => ‖del (realConnection g) (fun w => y w 1) z‖ ^ 2)
    (.of_forall fun z => sq_nonneg _) ((hi2.const_mul 2).fun_add
      (((hi1.1.fun_add hi1.2).fun_add hi3).const_mul (8 * κ))) (.of_forall fun z => ?_)
  · rw [integral_add (hi2.const_mul 2) (((hi1.1.fun_add hi1.2).fun_add hi3).const_mul _),
      integral_const_mul, integral_const_mul, integral_add (hi1.1.fun_add hi1.2) hi3] at h1
    have h2 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
    have h3 := integral_second_le hκ hm h hc hl hx hy hxc hyc
    linarith
  · have h1 : del (realConnection g) (fun w => y w 1) z = -((hessian κ m g x y z).fst 1 +
        I * √(2 * κ) * (profileSection g z * y z 0 + -betaSection m g z * conj (x z 0))) := by
      simp [hessian, hessianFirst, adjointLinearised, bracketFirst]
      ring
    have h2 := norm_add_sq_le ((hessian κ m g x y z).fst 1)
      (I * √(2 * κ) * (profileSection g z * y z 0 + -betaSection m g z * conj (x z 0)))
    have h3 := norm_add_sq_le (profileSection g z * y z 0) (-betaSection m g z * conj (x z 0))
    rw [norm_I_mul_sq hκ.le] at h2
    rw [norm_mul, norm_mul (-_), norm_neg, norm_conj, mul_pow, mul_pow] at h3
    have h4 : ‖profileSection g z‖ ^ 2 ≤ density m g z := le_add_of_nonneg_right (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y z 0‖)) _) zero_le_two)) hκ.le
    have h6 : 0 ≤ κ * (‖productVariation m g x y z‖ ^ 2 + density m g z * ‖y z 1‖ ^ 2) := by
      have := density_nonneg m g z
      positivity
    dsimp only
    rw [h1, norm_neg, norm_hessian_sq]
    linarith [sq_nonneg ‖(hessian κ m g x y z).fst 0‖, sq_nonneg ‖(hessian κ m g x y z).snd 0‖,
      sq_nonneg ‖(hessian κ m g x y z).snd 1‖]

/-- The bound of `y₁` with the weight. -/
private theorem integral_growth_mul_apply_one_le :
    ∫ z, growth c m z * ‖y z 1‖ ^ 2 ≤ ((4 + 2 * κ) / (2 * κ) * 16390 +
      (6 + 2 * κ + 8 / κ) * (2048 / κ)) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have hq : ContDiff ℝ ∞ (realConnection g) :=
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp h.contDiff)).2).neg
  have h1 := integral_norm_sq_del hq (contDiff_apply hy 1) (hasCompactSupport_apply hyc 1)
  have h2 := integral_norm_del_sq_le hκ hm h hc hl hx hy hxc hyc
  have h3 := integral_second_le hκ hm h hc hl hx hy hxc hyc
  have hi1 : Integrable fun z => ‖dbar (realConnection g) (fun w => y w 1) z‖ ^ 2 +
      4 * (wirtinger (realConnection g) z).im * ‖y z 1‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (((contDiff_dbar hq
      (contDiff_apply hy 1)).1.continuous.norm.pow 2).add ((continuous_const.mul (continuous_im.comp
        (contDiff_wirtinger hq).1.continuous)).mul ((contDiff_apply hy 1).continuous.norm.pow 2)))
          (.intro (hasCompactSupport_apply hyc 1).isCompact fun z hz => ?_)
    obtain ⟨h4, h5, -⟩ := dbar_of_notMem_tsupport (q := realConnection g) hz
    simp [h4, h5]
  have hi2 := integrable_second h.contDiff hx hy hxc hyc (m := m)
  have h4 := integral_mono_of_nonneg (μ := volume) (f := fun z => growth c m z * ‖y z 1‖ ^ 2)
    (.of_forall fun z => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    ((hi1.const_mul ((4 + 2 * κ) / (2 * κ))).fun_add (hi2.const_mul (6 + 2 * κ + 8 / κ)))
    (.of_forall fun z => ?_)
  · rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      ← h1] at h4
    rw [← le_div_iff₀' hκ] at h3
    refine h4.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
      (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq ?_)
    ring
  · have h5 : 4 * (wirtinger (realConnection g) z).im =
        2 * κ * (c - ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2) := by
      have h6 := curvature_realConnection h.contDiff z
      rw [h.laplacian_eq, Real.exp_neg, ← (norm_sections_sq m g z).1,
        ← (norm_sections_sq m g z).2] at h6
      linarith
    have h6 := (growth_le_add hκ hm h hc (by linarith [sq_nonneg ‖m‖]) z).1
    have h7 : c * (1 + c * ‖z‖ ^ 2)⁻¹ ^ 2 ≤ c := mul_le_of_le_one_right hc.le
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))))
    have h8 := mul_le_mul_of_nonneg_right (h6.trans (add_le_add_left (mul_le_mul_of_nonneg_left h7
      (show 0 ≤ 4 + 2 * κ by positivity)) _)) (sq_nonneg ‖y z 1‖)
    have h9 : (4 + 2 * κ) / (2 * κ) * (‖dbar (realConnection g) (fun w => y w 1) z‖ ^ 2 +
        2 * κ * (c - ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2) * ‖y z 1‖ ^ 2) =
          (4 + 2 * κ) / (2 * κ) * ‖dbar (realConnection g) (fun w => y w 1) z‖ ^ 2 + (4 + 2 * κ) *
            ((c - ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2) * ‖y z 1‖ ^ 2) := by
      field_simp
    have h10 : 0 ≤ (4 + 2 * κ) / (2 * κ) * ‖dbar (realConnection g) (fun w => y w 1) z‖ ^ 2 +
        (6 + 2 * κ + 8 / κ) * (‖betaSection m g z‖ ^ 2 * ‖x z 0‖ ^ 2) +
          (4 + 2 * κ) * (2 * (‖betaSection m g z‖ ^ 2 * ‖y z 1‖ ^ 2)) := by positivity
    dsimp only
    rw [h5, h9]
    rw [density] at h8 ⊢
    linarith

/-- The bound of the derivatives of `y`. -/
private theorem integral_norm_fderiv_le {Γ : ℝ} (hΓ : ∀ z, ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * growth c m z) :
    (∫ z, ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2) + ∫ z, ‖fderiv ℝ (fun w => y w 1) z‖ ^ 2 ≤
      32784 * (∫ z, ‖hessian κ m g x y z‖ ^ 2) + 4 * Γ * ∫ z, growth c m z * ‖y z 1‖ ^ 2 := by
  have hq : ContDiff ℝ ∞ (realConnection g) :=
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp h.contDiff)).2).neg
  have hn {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport fun z => ‖f z‖ ^ 2 :=
    hf.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hi1 := integrable_productVariation h.contDiff hx hy hxc hyc (m := m)
  have hi2 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have hi3 : Integrable fun z => ‖del (realConnection g) (fun w => y w 1) z‖ ^ 2 :=
    ((contDiff_dbar hq (contDiff_apply hy 1)).2.continuous.norm.pow
      2).integrable_of_hasCompactSupport (.intro (hasCompactSupport_apply hyc 1).isCompact
        fun z hz => by simp [dbar_of_notMem_tsupport (q := realConnection g) hz])
  have hi4 : Integrable fun z => growth c m z * ‖y z 1‖ ^ 2 :=
    ((contDiff_growth hc m).continuous.mul ((contDiff_apply hy 1).continuous.norm.pow
      2)).integrable_of_hasCompactSupport (hn (hasCompactSupport_apply hyc 1)).mul_left
  have h1 := (integral_norm_fderiv_sq_le (contDiff_apply hy 0)
    (hasCompactSupport_apply hyc 0)).trans (integral_mono_of_nonneg
      (.of_forall fun z => sq_nonneg _) ((hi2.fun_add (hi1.1.const_mul (2 * κ))).const_mul 2)
        (.of_forall fun z => (norm_wirtingerBar_apply_sq_le (m := m) (g := g) (x := x)
          hκ.le).trans ?_))
  · have h2 := (integral_norm_fderiv_sq_le (contDiff_apply hy 1)
      (hasCompactSupport_apply hyc 1)).trans ((integral_norm_wirtinger_sq (contDiff_apply hy 1)
        (hasCompactSupport_apply hyc 1)).symm.trans_le (integral_mono_of_nonneg
          (.of_forall fun z => sq_nonneg _) ((hi3.fun_add (hi4.const_mul (2 * Γ))).const_mul 2)
            (.of_forall fun z => ?_)))
    · rw [integral_const_mul, integral_add hi2 (hi1.1.const_mul _), integral_const_mul] at h1
      rw [integral_const_mul, integral_add hi3 (hi4.const_mul _), integral_const_mul] at h2
      have h3 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
      have h4 := integral_norm_del_sq_le hκ hm h hc hl hx hy hxc hyc
      have h5 : 0 ≤ κ * ∫ z, density m g z * ‖y z 0‖ ^ 2 := mul_nonneg hκ.le
        (integral_nonneg fun z => mul_nonneg (density_nonneg m g z) (sq_nonneg _))
      rw [integral_add hi1.1 hi1.2] at h3
      linarith
    · have h3 := norm_add_sq_le (del (realConnection g) (fun w => y w 1) z)
        (-(2 * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1))
      have h4 : del (realConnection g) (fun w => y w 1) z +
          -(2 * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1) =
            2 * wirtinger (fun w => y w 1) z := by
        simp only [del, realConnection]
        simp [conj_ofNat]
        linear_combination (-2 * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1) * I_sq
      have h5 := mul_le_mul_of_nonneg_right ((norm_wirtingerBar_sq_le (h.contDiff.differentiable
        (by simp) z)).trans (mul_le_mul_of_nonneg_left (hΓ z) zero_le_two)) (sq_nonneg ‖y z 1‖)
      have h6 : ‖2 * conj (wirtingerBar (fun w => (g w : ℂ)) z)‖ =
          ‖2 * wirtingerBar (fun w => (g w : ℂ)) z‖ := by
        rw [norm_mul, norm_mul, norm_conj]
      rw [h4, norm_neg, norm_mul (2 * _), h6, mul_pow] at h3
      dsimp only
      linarith
  · dsimp only
    rw [norm_hessian_sq]
    linarith [sq_nonneg ‖(hessian κ m g x y z).fst 1‖, sq_nonneg ‖(hessian κ m g x y z).snd 0‖,
      sq_nonneg ‖(hessian κ m g x y z).snd 1‖]

/-- The estimate if `c` is positive and large. -/
private theorem integral_le_of_pos {Γ C : ℝ} (hΓ : ∀ z, ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * growth c m z)
    (hC : ∫ z, growth c m z * ‖y z 0‖ ^ 2 ≤ C * ∫ z, ‖hessian κ m g x y z‖ ^ 2) :
    ∫ z, (‖betaSection m g z‖ ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) + fieldSize c m z * ‖y z‖ ^ 2 +
      ‖fderiv ℝ y z‖ ^ 2) ≤ (4097 / κ + (3 + κ) * C + 32784) * (∫ z, ‖hessian κ m g x y z‖ ^ 2) +
        (3 + κ + 4 * Γ) * ∫ z, growth c m z * ‖y z 1‖ ^ 2 := by
  have hn {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport fun z => ‖f z‖ ^ 2 :=
    hf.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hi1 := integrable_productVariation h.contDiff hx hy hxc hyc (m := m)
  have hi2 := integrable_second h.contDiff hx hy hxc hyc (m := m)
  have hi3 (i : Fin 2) : Integrable fun z => growth c m z * ‖y z i‖ ^ 2 :=
    ((contDiff_growth hc m).continuous.mul ((contDiff_apply hy i).continuous.norm.pow
      2)).integrable_of_hasCompactSupport (hn (hasCompactSupport_apply hyc i)).mul_left
  have hi4 (i : Fin 2) : Integrable fun z => ‖fderiv ℝ (fun w => y w i) z‖ ^ 2 := by
    have h1 : HasCompactSupport fun z => ‖fderiv ℝ (fun w => y w i) z‖ ^ 2 :=
      ((hasCompactSupport_apply hyc i).fderiv (𝕜 := ℝ)).comp_left (g := fun a => ‖a‖ ^ 2) (by simp)
    exact (((contDiff_apply hy i).continuous_fderiv (by simp)).norm.pow
      2).integrable_of_hasCompactSupport h1
  have h1 := integral_mono_of_nonneg (μ := volume) (f := fun z =>
    ‖betaSection m g z‖ ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) + fieldSize c m z * ‖y z‖ ^ 2 +
      ‖fderiv ℝ y z‖ ^ 2) (.of_forall fun z => ?_)
    (((hi2.fun_add (hi1.1.fun_add hi1.2)).const_mul 2).fun_add
      ((((hi3 0).fun_add (hi3 1)).const_mul (3 + κ)).fun_add ((hi4 0).fun_add (hi4 1))))
    (.of_forall fun z => ?_)
  · rw [integral_add ((hi2.fun_add (hi1.1.fun_add hi1.2)).const_mul 2)
      ((((hi3 0).fun_add (hi3 1)).const_mul _).fun_add ((hi4 0).fun_add (hi4 1))),
      integral_add (((hi3 0).fun_add (hi3 1)).const_mul _) ((hi4 0).fun_add (hi4 1)),
      integral_const_mul, integral_const_mul, integral_add hi2 (hi1.1.fun_add hi1.2),
      integral_add (hi3 0) (hi3 1), integral_add (hi4 0) (hi4 1)] at h1
    have h2 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
    have h3 := integral_second_le hκ hm h hc hl hx hy hxc hyc
    have h4 := integral_norm_fderiv_le hκ hm h hc hl hx hy hxc hyc hΓ
    rw [mul_comm 2 κ, mul_assoc, ← le_div_iff₀' hκ] at h2
    rw [← le_div_iff₀' hκ] at h3
    have h5 := mul_le_mul_of_nonneg_left hC (show 0 ≤ 3 + κ by positivity)
    refine h1.trans ?_
    have h6 : (4097 / κ + (3 + κ) * C + 32784) * (∫ z, ‖hessian κ m g x y z‖ ^ 2) =
        2 * (2048 * (∫ z, ‖hessian κ m g x y z‖ ^ 2) / κ) +
          (∫ z, ‖hessian κ m g x y z‖ ^ 2) / κ + (3 + κ) * (C * ∫ z, ‖hessian κ m g x y z‖ ^ 2) +
            32784 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
      ring
    rw [h6]
    linarith
  · have h1 : 0 ≤ fieldSize c m z := by
      unfold fieldSize
      positivity
    rw [Pi.zero_apply]
    positivity
  · have h1 : ‖betaSection m g z‖ ^ 2 * ‖x z 1‖ ^ 2 ≤
        2 * (‖productVariation m g x y z‖ ^ 2 + ‖profileSection g z‖ ^ 2 * ‖y z 1‖ ^ 2) := by
      have h2 := norm_add_sq_le (productVariation m g x y z)
        (-(profileSection g z * conj (y z 1)))
      rwa [← sub_eq_add_neg, productVariation, add_sub_cancel_left, ← productVariation, norm_neg,
        norm_mul, norm_mul, norm_conj, norm_conj, mul_pow, mul_pow] at h2
    have h2 := mul_le_mul_of_nonneg_right (fieldSize_le hκ hc (abs_of_pos hc).le
      (show 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3 by linarith [sq_nonneg ‖m‖]) z) (sq_nonneg ‖y z‖)
    have h3 := norm_fderiv_sq_le_add (hy.differentiable (by simp) z)
    have h4 : 0 ≤ ‖betaSection m g z‖ ^ 2 * ‖x z 0‖ ^ 2 + ‖betaSection m g z‖ ^ 2 * ‖y z 1‖ ^ 2 +
        ‖betaSection m g z‖ ^ 2 * ‖y z 0‖ ^ 2 + 2 * (‖profileSection g z‖ ^ 2 * ‖y z 0‖ ^ 2) := by
      positivity
    dsimp only
    rw [EuclideanSpace.norm_sq_eq (y z), Fin.sum_univ_two] at h2 ⊢
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, density]
    linarith

end Integrals

/-- **The planar estimate**: the parts of `(x, y)` that do not come from the zeros of the
solution are bounded by the linearised equations, with a constant for all solutions. -/
theorem exists_integral_norm_betaSection_le {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g →
      ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
        HasCompactSupport x → HasCompactSupport y →
          ∫ z, (‖betaSection m g z‖ ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) + fieldSize c m z * ‖y z‖ ^ 2 +
            ‖fderiv ℝ y z‖ ^ 2) ≤ C * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sections_sq_le hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_weight_le_of_le hκ (t := 8 / κ) (by
    field_simp
    norm_num)
  set C₃ := (4 + 2 * κ) / (2 * κ) * 16390 + (6 + 2 * κ + 8 / κ) * (2048 / κ)
  set C₄ := (4 + 2 * κ) * ((2 + 8 / κ) / (2 * κ) + 4) + (2 + 8 / κ) / (2 * κ)
  set Γ := κ * (Real.log 400 + 5) ^ 2
  refine ⟨(C₁ + 1) * C₂ + (4097 / κ + (3 + κ) * C₄ + 32784 + (3 + κ + 4 * Γ) * C₃), by positivity,
    fun {c m g} hm h x y hx hy hxc hyc => ?_⟩
  rw [add_mul]
  by_cases h3 : c < 0 ∨ |c| ^ 3 ≤ 8 / κ * ‖m‖ ^ 2
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hn {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x) :
        Integrable (fun z => ‖fderiv ℝ x z‖ ^ 2) ∧
          Integrable fun z => fieldSize c m z * ‖x z‖ ^ 2 := by
      have h4 : HasCompactSupport fun z => ‖fderiv ℝ x z‖ ^ 2 :=
        (hxc.fderiv (𝕜 := ℝ)).comp_left (g := fun a => ‖a‖ ^ 2) (by simp)
      have h5 : HasCompactSupport fun z => ‖x z‖ ^ 2 :=
        hxc.comp_left (g := fun a : EuclideanSpace ℂ (Fin 2) => ‖a‖ ^ 2) (by simp)
      have h6 : Continuous fun z => fieldSize c m z := by
        unfold fieldSize
        fun_prop
      exact ⟨((hx.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport h4,
        (h6.mul (hx.continuous.norm.pow 2)).integrable_of_hasCompactSupport h5.mul_left⟩
    have hi : Integrable fun z => ‖fderiv ℝ x z‖ ^ 2 + ‖fderiv ℝ y z‖ ^ 2 +
        fieldSize c m z * (‖x z‖ ^ 2 + ‖y z‖ ^ 2) := by
      simp only [mul_add]
      exact ((hn hx hxc).1.fun_add (hn hy hyc).1).fun_add ((hn hx hxc).2.fun_add (hn hy hyc).2)
    have h4 (z : ℂ) : 0 ≤ fieldSize c m z := by
      unfold fieldSize
      positivity
    refine (integral_mono_of_nonneg (.of_forall fun z => ?_) (hi.const_mul (C₁ + 1))
      (.of_forall fun z => ?_)).trans ?_
    · have := h4 z
      rw [Pi.zero_apply]
      positivity
    · have h5 := mul_le_mul_of_nonneg_right (h1 hm h z).2.1
        (add_nonneg (sq_nonneg ‖x z‖) (sq_nonneg ‖y z‖))
      have h6 : 0 ≤ C₁ * (‖fderiv ℝ x z‖ ^ 2 + ‖fderiv ℝ y z‖ ^ 2) + ‖fderiv ℝ x z‖ ^ 2 +
          fieldSize c m z * ‖x z‖ ^ 2 := by
        have := h4 z
        positivity
      dsimp only
      linarith
    · rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2 hm h h3 x y hx hy hxc hyc) (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    obtain ⟨h4, h5⟩ := not_or.1 h3
    rw [abs_of_nonneg (not_lt.1 h4), not_le, div_mul_eq_mul_div, div_lt_iff₀' hκ] at h5
    have hc : 0 < c := (Odd.pow_pos_iff (by decide)).1
      (pos_of_mul_pos_right ((by positivity : 0 ≤ 8 * ‖m‖ ^ 2).trans_lt h5) hκ.le)
    have hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3 := by linarith [sq_nonneg ‖m‖]
    refine (integral_le_of_pos hκ hm h hc h5.le hx hy hxc hyc
      (h.norm_fderiv_sq_le_of_pos hκ hm hc hl)
      (integral_growth_mul_norm_sq_le hκ hm h hc hl hx hy hxc hyc)).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_growth_mul_apply_one_le hκ hm h hc
          h5.le hx hy hxc hyc) (by positivity))).trans_eq ?_)
    ring

end SeibergWitten.ZeroLine
