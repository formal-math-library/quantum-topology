/-
Bounds for the linearised equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.EquationDerivatives

/-!
# Weighted bounds for the linearised equations

Let `S (x, y)` be the linearised equations on the plane at a solution along a line of zeros. Both
the quotient `f` of `x₁` by `α` and that of `-ȳ₁` by `β̄` solve `2 ∂̄f = i s x₀` up to terms made of
`S (x, y)` and `y₀`. The integral of the product of `f` with the conjugate of `x₀` and a weight then
bounds `x` and `y₁`. The second quotient is good if `β` is large. The first quotient is good if `c`
is positive and large, and then `x` has to be odd, because `α` has a zero.

## Main results

* `SeibergWitten.ZeroLine.integral_growth_mul_le_of_le`: the bound if `β` is large.
* `SeibergWitten.ZeroLine.exists_integral_growth_mul_le`: the bound if `c` is positive and large.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c l : ℝ} {m z : ℂ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- **The estimate at a point.** -/
private theorem mul_norm_sq_le {s ρ ε : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hε : 0 < ε)
    {a b R x₀ u v y₀ S₀ S₁ D : ℂ} (ha : a ≠ 0) (hR : 2 * ‖R‖ ^ 2 ≤ s * ε * ρ ^ 3)
    (hD : a * D = R * (conj x₀ * u) + ρ * (conj (S₀ - I * s * (conj a * u - b * conj v)) * u +
      conj x₀ * (S₁ + I * s * (a * x₀ + b * conj y₀)))) :
    s / 2 * (ρ * (‖x₀‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2)) ≤ D.im +
      ρ / ‖a‖ ^ 2 * (2 * ε * (ρ * (‖x₀‖ ^ 2 + ‖u‖ ^ 2)) + s * ‖a * conj v + conj b * u‖ ^ 2) +
        (‖S₀‖ ^ 2 + ‖S₁‖ ^ 2 + s ^ 2 * (‖b‖ ^ 2 * ‖y₀‖ ^ 2)) / (2 * ε) := by
  set N : ℝ := ‖x₀‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2 with hN
  set P : ℂ := a * conj v + conj b * u with hP
  have h0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : a * (D - I * s * ρ * N) = R * (conj x₀ * u) +
      ρ * (conj S₀ * u + conj x₀ * (S₁ + I * s * (b * conj y₀))) - I * s * ρ * (v * P) := by
    rw [mul_sub, hD, hN, hP]
    push_cast
    simp only [← mul_conj', map_sub, map_mul, conj_I, conj_ofReal, conj_conj]
    ring
  have h2 : ‖a‖ * ‖D - I * s * ρ * N‖ ≤ ‖R‖ * (‖x₀‖ * ‖u‖) +
      ρ * (‖S₀‖ * ‖u‖ + ‖x₀‖ * (‖S₁‖ + s * (‖b‖ * ‖y₀‖))) + s * ρ * (‖v‖ * ‖P‖) := by
    rw [← norm_mul, h1]
    have hI (t : ℂ) : ‖I * s * t‖ = s * ‖t‖ := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hs.le]
    have hr (t : ℂ) : ‖(ρ : ℂ) * t‖ = ρ * ‖t‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_mul, norm_conj]
    · rw [hr]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hρ.le
      rw [norm_mul, norm_mul, norm_conj, norm_conj]
      gcongr
      refine (norm_add_le _ _).trans_eq ?_
      rw [hI, norm_mul, norm_conj]
    · rw [mul_assoc (I * s : ℂ), hI, hr, norm_mul, mul_assoc]
  have h3 : s * ρ * N ≤ D.im + ‖D - I * s * ρ * N‖ := by
    have h4 := (neg_le_abs _).trans (abs_im_le_norm (D - I * s * ρ * N))
    have h5 : (D - I * s * ρ * N).im = D.im - s * ρ * N := by
      simp
    linarith
  have h4 (p q : ℝ) : p * q ≤ ε * p ^ 2 + q ^ 2 / (4 * ε) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2 * ε * p - q)]
  set h : ℝ := ‖a‖⁻¹ with hh
  have h5 : ‖D - I * s * ρ * N‖ ≤ h * ‖R‖ * ‖x₀‖ * ‖u‖ + h * ρ * ‖u‖ * ‖S₀‖ +
      h * ρ * ‖x₀‖ * ‖S₁‖ + h * ρ * ‖x₀‖ * (s * (‖b‖ * ‖y₀‖)) + s * ρ * (‖v‖ * (h * ‖P‖)) := by
    rw [← le_div_iff₀' h0, div_eq_inv_mul] at h2
    linarith
  have h6 : h * ‖R‖ * ‖x₀‖ * ‖u‖ ≤ s / 8 * ρ * ‖x₀‖ ^ 2 + ε * (h * ρ * ‖u‖) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 8 * (s * ρ) by positivity)
    linarith [sq_nonneg (s * ρ * ‖x₀‖ - 4 * h * ‖R‖ * ‖u‖),
      mul_le_mul_of_nonneg_left hR (sq_nonneg (h * ‖u‖))]
  have h7 : ‖v‖ * (h * ‖P‖) ≤ (‖v‖ ^ 2 + (h * ‖P‖) ^ 2) / 2 := by
    linarith [sq_nonneg (‖v‖ - h * ‖P‖)]
  have h8 := mul_le_mul_of_nonneg_left h7 (mul_pos hs hρ).le
  have h9 := h4 (h * ρ * ‖u‖) ‖S₀‖
  have h10 := h4 (h * ρ * ‖x₀‖) ‖S₁‖
  have h11 := h4 (h * ρ * ‖x₀‖) (s * (‖b‖ * ‖y₀‖))
  have h12 : (‖S₀‖ ^ 2 + ‖S₁‖ ^ 2 + s ^ 2 * (‖b‖ ^ 2 * ‖y₀‖ ^ 2)) / (4 * ε) ≤
      (‖S₀‖ ^ 2 + ‖S₁‖ ^ 2 + s ^ 2 * (‖b‖ ^ 2 * ‖y₀‖ ^ 2)) / (2 * ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [add_div, add_div] at h12
  rw [div_eq_mul_inv ρ, ← inv_pow, ← hh]
  have h13 : (s * (‖b‖ * ‖y₀‖)) ^ 2 / (4 * ε) = s ^ 2 * (‖b‖ ^ 2 * ‖y₀‖ ^ 2) / (4 * ε) := by ring
  have h14 : 0 ≤ s * ρ * (3 * ‖x₀‖ ^ 2 + 4 * ‖u‖ ^ 2) + 4 * (s * ρ * (h * ‖P‖) ^ 2) := by positivity
  rw [hN] at h3 ⊢
  linarith

section Pointwise

variable (hg : DifferentiableAt ℝ g z) (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)

include hg in
/-- The equations for `x₁ exp (-g)` and the conjugate of `y₁ exp g`. -/
private theorem wirtingerBar_exp_mul :
    (DifferentiableAt ℝ x z → 2 * wirtingerBar (fun w => (Real.exp (-g w) : ℂ) * x w 1) z =
      Real.exp (-g z) * ((hessian κ m g x y z).snd 1 + I * √(2 * κ) *
        (profileSection g z * x z 0 + betaSection m g z * conj (y z 0)))) ∧
      (DifferentiableAt ℝ y z → 2 * wirtingerBar (fun w => (Real.exp (g w) : ℂ) * conj (y w 1)) z =
        -(Real.exp (g z) * (conj ((hessian κ m g x y z).fst 1) + I * √(2 * κ) *
          (conj (betaSection m g z) * x z 0 - conj (profileSection g z) * conj (y z 0))))) := by
  obtain ⟨-, h1, -, h2⟩ := wirtinger_eq κ m g x y z
  have h0 : DifferentiableAt ℝ (fun w => (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
  refine ⟨fun hx => ?_, fun hy => ?_⟩
  · have h3 : wirtingerBar (fun w => ((-g w : ℝ) : ℂ)) z =
        -wirtingerBar (fun w => (g w : ℂ)) z := by
      have h4 := (wirtinger_const_mul (-1) h0).2
      simpa using h4
    rw [(wirtinger_exp_mul (g := fun w => -g w) hg.fun_neg (differentiableAt_apply hx 1)).2, h3]
    linear_combination (Real.exp (-g z) : ℂ) * h1
  · have h3 : DifferentiableAt ℝ (fun w => conj (y w 1)) z :=
      conjCLE.differentiableAt.comp z (differentiableAt_apply hy 1)
    have h4 := congrArg conj h2
    simp only [map_sub, map_mul, map_neg, conj_I, conj_ofReal, conj_conj, conj_ofNat] at h4
    rw [(wirtinger_exp_mul hg h3).2, (wirtinger_conj (differentiableAt_apply hy 1)).2]
    linear_combination (Real.exp (g z) : ℂ) * h4

/-- The derivative of a product with a weight. -/
private theorem wirtingerBar_weight_mul {ρ : ℂ → ℝ} {F : ℂ → ℂ} (hρ : DifferentiableAt ℝ ρ z)
    (hx : DifferentiableAt ℝ x z) (hF : DifferentiableAt ℝ F z) :
    2 * wirtingerBar (fun w => (ρ w : ℂ) * (conj (x w 0) * F w)) z =
      2 * wirtingerBar (fun w => (ρ w : ℂ)) z * (conj (x z 0) * F z) +
        ρ z * (conj (2 * wirtinger (fun w => x w 0) z) * F z +
          conj (x z 0) * (2 * wirtingerBar F z)) := by
  have h1 := differentiableAt_apply hx 0
  have h2 : DifferentiableAt ℝ (fun w => conj (x w 0)) z := conjCLE.differentiableAt.comp z h1
  have h3 : DifferentiableAt ℝ (fun w => (ρ w : ℂ)) z := ofRealCLM.differentiableAt.comp z hρ
  rw [(wirtinger_mul h3 (h2.fun_mul hF)).2, (wirtinger_mul h2 hF).2, (wirtinger_conj h1).2, map_mul,
    conj_ofNat]
  ring

end Pointwise

private theorem growth_le_growth_mul {L : ℝ} (hL : 1 ≤ L) (hl : 0 < l) (m z : ℂ) :
    growth l m z ≤ growth (L * l) m z ∧ growth (L * l) m z ≤ L * growth l m z := by
  have h1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h2 := hl.trans_le (le_growth l m z)
  refine ⟨le_of_sq_le_sq ?_ (Real.sqrt_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩
  · rw [growth_sq, growth_sq]
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg l)]
  · rw [mul_pow, growth_sq, growth_sq]
    linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ‖m‖) (sq_nonneg ‖z‖))]

section Integrals

variable (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hl0 : 0 < l)
  (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
  (hxc : HasCompactSupport x) (hyc : HasCompactSupport y)
include hκ hm h hl0 hl hx hy hxc hyc

/-- **The bound if the part `β` of the spinor is large.** -/
theorem integral_growth_mul_le_of_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : ∀ z, δ * growth l m z ≤ ‖betaSection m g z‖ ^ 2) :
    ∫ z, growth l m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) ≤
      64 / (κ * δ ^ 2) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  set s := √(2 * κ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hl' : 0 < 4 / δ * l := by positivity
  set ρ := growth (4 / δ * l) m with hρ
  have hρ0 (z : ℂ) : 0 < ρ z := hl'.trans_le (le_growth _ m z)
  have hρs : ContDiff ℝ ∞ ρ := contDiff_growth hl' m
  have hle (z : ℂ) : growth l m z ≤ ρ z ∧ ρ z ≤ 4 / δ * growth l m z :=
    growth_le_growth_mul (by rw [le_div_iff₀ hδ]; linarith) hl0 m z
  let Φ (w : ℂ) : ℂ := ρ w * (conj (x w 0) * (Real.exp (g w) * conj (y w 1)))
  have hF : ContDiff ℝ ∞ fun w => (Real.exp (g w) : ℂ) * conj (y w 1) :=
    (ofRealCLM.contDiff.comp h.contDiff.exp).mul (conjCLE.contDiff.comp (contDiff_apply hy 1))
  have hx0 : ContDiff ℝ ∞ fun w => conj (x w 0) := conjCLE.contDiff.comp (contDiff_apply hx 0)
  have hΦ : ContDiff ℝ ∞ Φ := (ofRealCLM.contDiff.comp hρs).mul (hx0.mul hF)
  have hΦc : HasCompactSupport Φ :=
    ((hasCompactSupport_apply hxc 0).comp_left (map_zero conj)).mul_right.mul_left
  have key (z : ℂ) : s / 4 * (ρ z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2)) ≤
      (-(conj m)⁻¹ * (2 * wirtingerBar Φ z)).im + 16 / (s * δ ^ 2) *
        (‖hessian κ m g x y z‖ ^ 2 + 2 * κ *
          (‖productVariation m g x y z‖ ^ 2 + density m g z * ‖y z 0‖ ^ 2)) := by
    have hgd := h.contDiff.differentiable (by simp) z
    have hxd := hx.differentiable (by simp) z
    have hyd := hy.differentiable (by simp) z
    have hD := wirtingerBar_weight_mul (hρs.differentiable (by simp) z) hxd
      (hF.differentiable (by simp) z)
    rw [(wirtinger_eq κ m g x y z).1,
      (wirtingerBar_exp_mul (κ := κ) (m := m) (x := x) hgd).2 hyd] at hD
    have hα : betaSection m g z ≠ 0 := mul_ne_zero hm (ofReal_ne_zero.2 (Real.exp_pos _).ne')
    have h1 := mul_norm_sq_le (s := s) (ρ := ρ z) (ε := s * δ ^ 2 / 32)
      (a := conj (betaSection m g z)) (b := -conj (profileSection g z))
      (R := 2 * wirtingerBar (fun w => (ρ w : ℂ)) z) (x₀ := x z 0)
      (u := -conj (y z 1)) (v := conj (x z 1)) (y₀ := y z 0) (S₀ := (hessian κ m g x y z).snd 0)
      (S₁ := conj ((hessian κ m g x y z).fst 1)) (D := -(conj m)⁻¹ * (2 * wirtingerBar Φ z))
      hs0 (hρ0 z) (by positivity) ((map_ne_zero _).2 hα) ?_ ?_
    · rw [norm_neg, norm_neg, norm_conj, norm_conj, norm_conj, norm_conj, norm_conj] at h1
      have hP : conj (betaSection m g z) * conj (conj (x z 1)) +
          conj (-conj (profileSection g z)) * -conj (y z 1) = productVariation m g x y z := by
        rw [productVariation, map_neg, conj_conj, conj_conj]
        ring
      have h2 : ρ z / ‖betaSection m g z‖ ^ 2 ≤ 4 / δ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 := mul_le_mul_of_nonneg_right (hle z).2 (sq_nonneg δ)
        have h4 := hβ z
        have h5 : 4 / δ * growth l m z * δ ^ 2 = 4 * (δ * growth l m z) := by field_simp
        linarith
      rw [hP] at h1
      have h3 : 0 ≤ 2 * (s * δ ^ 2 / 32) * (ρ z * (‖x z 0‖ ^ 2 + ‖y z 1‖ ^ 2)) +
          s * ‖productVariation m g x y z‖ ^ 2 := by
        have := hρ0 z
        positivity
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      have h5 : 4 / δ ^ 2 * (2 * (s * δ ^ 2 / 32) * (ρ z * (‖x z 0‖ ^ 2 + ‖y z 1‖ ^ 2)) +
          s * ‖productVariation m g x y z‖ ^ 2) = s / 4 * (ρ z * (‖x z 0‖ ^ 2 + ‖y z 1‖ ^ 2)) +
            16 / (s * δ ^ 2) * (κ / 2 * ‖productVariation m g x y z‖ ^ 2) := by
        have h6 : κ = s ^ 2 / 2 := by linarith
        rw [h6]
        field_simp
        ring
      have h6 : (‖(hessian κ m g x y z).snd 0‖ ^ 2 + ‖(hessian κ m g x y z).fst 1‖ ^ 2 +
          s ^ 2 * (‖profileSection g z‖ ^ 2 * ‖y z 0‖ ^ 2)) / (2 * (s * δ ^ 2 / 32)) ≤
            16 / (s * δ ^ 2) *
              (‖hessian κ m g x y z‖ ^ 2 + 2 * κ * (density m g z * ‖y z 0‖ ^ 2)) := by
        rw [hs2, show 2 * (s * δ ^ 2 / 32) = s * δ ^ 2 / 16 by ring, div_div_eq_mul_div,
          div_mul_eq_mul_div, mul_comm]
        gcongr
        · rw [norm_hessian_sq]
          linarith [sq_nonneg ‖(hessian κ m g x y z).snd 1‖,
            sq_nonneg ‖(hessian κ m g x y z).fst 0‖]
        · exact le_add_of_nonneg_right (sq_nonneg _)
      have h7 : 0 ≤ 16 / (s * δ ^ 2) * (κ * ‖productVariation m g x y z‖ ^ 2) := by positivity
      have h8 : 0 ≤ s * (ρ z * ‖x z 1‖ ^ 2) :=
        mul_nonneg hs0.le (mul_nonneg (hρ0 z).le (sq_nonneg _))
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      linarith
    · have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_wirtingerBar_growth_le hl' m z) 2
      have h3 := pow_le_pow_left₀ hl'.le (le_growth (4 / δ * l) m z) 3
      have h4 : (4 / δ * l) ^ 3 * δ ^ 3 = 64 * l ^ 3 := by
        field_simp
        norm_num
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hδ 3).le
      have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ1 (show 2 ≤ 3 by norm_num))
        (pow_pos (hρ0 z) 3).le
      rw [h4] at h5
      have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) hκ.le
      have h8 : s * (s * δ ^ 2 / 32) * ρ z ^ 3 = κ * (ρ z ^ 3 * δ ^ 2) / 16 := by
        linear_combination δ ^ 2 * ρ z ^ 3 / 32 * hs2
      rw [h8]
      have h9 : 0 ≤ κ * (ρ z ^ 3 * δ ^ 2) :=
        mul_nonneg hκ.le (mul_nonneg (pow_pos (hρ0 z) 3).le (sq_nonneg δ))
      linarith
    · have he : (Real.exp (-g z) : ℂ) * Real.exp (g z) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
      have hm' : conj m ≠ 0 := (map_ne_zero _).2 hm
      have h2 : conj (betaSection m g z) * (-(conj m)⁻¹ * (2 * wirtingerBar Φ z)) =
          -Real.exp (-g z) * (2 * wirtingerBar Φ z) := by
        rw [betaSection, map_mul, conj_ofReal]
        field_simp
      rw [h2, hD, ← hs]
      simp only [map_neg, map_sub, map_mul, conj_I, conj_ofReal, conj_conj]
      linear_combination -(2 * wirtingerBar (fun w => (ρ w : ℂ)) z * (conj (x z 0) * conj (y z 1)) +
        ρ z * ((conj ((hessian κ m g x y z).snd 0) + I * s * (profileSection g z * conj (x z 1) -
          conj (betaSection m g z) * y z 1)) * conj (y z 1) - conj (x z 0) *
            (conj ((hessian κ m g x y z).fst 1) + I * s * (conj (betaSection m g z) * x z 0 -
              conj (profileSection g z) * conj (y z 0))))) * he
  have hD : Integrable fun z => -(conj m)⁻¹ * (2 * wirtingerBar Φ z) :=
    (((contDiff_wirtinger hΦ).2.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hΦc).2).const_mul 2).const_mul _
  have hDi : Integrable fun z => (-(conj m)⁻¹ * (2 * wirtingerBar Φ z)).im := hD.im
  have hD0 : ∫ z, (-(conj m)⁻¹ * (2 * wirtingerBar Φ z)).im = 0 := by
    refine (integral_im hD).trans ?_
    rw [integral_const_mul, integral_const_mul,
      (integral_wirtinger_eq_zero (hΦ.of_le (by simp)) hΦc).2, mul_zero, mul_zero, map_zero]
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) h.contDiff hx hy hxc hyc
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have h1 := integral_mono ((integrable_mul_norm_sq hρs.continuous hx hy hxc hyc).const_mul (s / 4))
    (hDi.fun_add ((hi3.fun_add ((hi1.fun_add hi2).const_mul (2 * κ))).const_mul
      (16 / (s * δ ^ 2)))) key
  rw [integral_const_mul, integral_add hDi ((hi3.fun_add ((hi1.fun_add hi2).const_mul
    (2 * κ))).const_mul _), hD0, integral_const_mul, integral_add hi3
      ((hi1.fun_add hi2).const_mul _), integral_const_mul] at h1
  have h2 := integral_mono (integrable_mul_norm_sq (contDiff_growth hl0 m).continuous hx hy hxc hyc)
    (integrable_mul_norm_sq hρs.continuous hx hy hxc hyc)
    fun z => mul_le_mul_of_nonneg_right (hle z).1 (by positivity)
  have h3 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
  refine h2.trans ?_
  rw [zero_add, div_mul_eq_mul_div _ (s * δ ^ 2), le_div_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h4 (t : ℝ) : s / 4 * t * (s * δ ^ 2) = t * (κ * δ ^ 2) / 2 := by
    linear_combination t * δ ^ 2 / 4 * hs2
  rw [h4] at h1
  linarith

end Integrals

/-- A lower bound for the part `α` of the spinor. -/
private theorem growth_div_norm_sq_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hc : 0 < c) (hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3) (hz : z ≠ 0) :
    growth c m z / ‖profileSection g z‖ ^ 2 ≤
      (6 + 16 / κ) * (1 + 1 / (growth c m z * ‖z‖ ^ 2)) := by
  have hG := hc.trans_le (le_growth c m z)
  have h1 := h.le_exp hκ hm hc z
  set ρ := growth c m z with hρ
  have h2 : 8 / (κ * c) ≤ 4 * ‖z‖ ^ 2 + 16 / (κ * ρ) := by
    have h3 : 8 * ρ * c ^ 2 ≤ (4 * κ * c * ρ * ‖z‖ ^ 2 + 16 * c) * c ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_right hl (mul_nonneg hG.le (sq_nonneg ‖z‖))
      have h5 := congrArg (ρ * ·) (growth_sq c m z)
      rw [← hρ] at h5
      have h6 : 0 ≤ (ρ - c) ^ 2 * (ρ + 2 * c) + c ^ 2 * ρ := by positivity
      linarith
    have h4 := le_of_mul_le_mul_right h3 (pow_pos hc 2)
    refine le_of_mul_le_mul_right ?_ (show 0 < κ * c * ρ by positivity)
    have h5 : 8 / (κ * c) * (κ * c * ρ) = 8 * ρ := by field_simp
    have h6 : (4 * ‖z‖ ^ 2 + 16 / (κ * ρ)) * (κ * c * ρ) = 4 * κ * c * ρ * ‖z‖ ^ 2 + 16 * c := by
      field_simp
    rwa [h5, h6]
  rw [(norm_sections_sq m g z).1, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  have h3 : 2 * (4 / (κ * c) + ‖z‖ ^ 2) ≤
      (6 + 16 / κ) * (1 + 1 / (ρ * ‖z‖ ^ 2)) * ‖z‖ ^ 2 := by
    have h4 : (6 + 16 / κ) * (1 + 1 / (ρ * ‖z‖ ^ 2)) * ‖z‖ ^ 2 =
        6 * ‖z‖ ^ 2 + 16 / (κ * ρ) + (6 / ρ + 16 / κ * ‖z‖ ^ 2) := by
      field_simp
      ring
    have h5 : 0 ≤ 6 / ρ + 16 / κ * ‖z‖ ^ 2 := by positivity
    have h6 : 2 * (4 / (κ * c)) = 8 / (κ * c) := by ring
    linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_)
  ring

section Odd

variable (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hc : 0 < c)
  (hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
  (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) (hxo : ∀ z, x (-z) = -x z)
  (hye : ∀ z, y (-z) = y z)
include hκ hm h hc hl hx hy hxc hyc hxo hye

/-- The bound of odd `x` and even `y` if `c` is positive, with the derivatives on the right. -/
private theorem integral_growth_mul_le_add {ε : ℝ} (hε : 0 < ε)
    (hmε : 2 * ‖m‖ ^ 2 ≤ √(2 * κ) * ε * c ^ 3) :
    √(2 * κ) / 2 * ∫ z, growth c m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) ≤
      (6 + 16 / κ) * (2 * ε * ((∫ z, growth c m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2)) +
        4 * ((∫ z, ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2) +
          ∫ z, ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2)) +
        √(2 * κ) * ((1 / (2 * κ) + 192) * ∫ z, ‖hessian κ m g x y z‖ ^ 2)) +
      (∫ z, ‖hessian κ m g x y z‖ ^ 2) / ε := by
  set s := √(2 * κ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hρ0 (z : ℂ) : 0 < growth c m z := hc.trans_le (le_growth _ m z)
  have hρs : ContDiff ℝ ∞ (growth c m) := contDiff_growth hc m
  let Φ (w : ℂ) : ℂ := growth c m w * (conj (x w 0) * (Real.exp (-g w) * x w 1))
  have hF : ContDiff ℝ ∞ fun w => (Real.exp (-g w) : ℂ) * x w 1 :=
    (ofRealCLM.contDiff.comp h.contDiff.neg.exp).mul (contDiff_apply hx 1)
  have hx0 : ContDiff ℝ ∞ fun w => conj (x w 0) := conjCLE.contDiff.comp (contDiff_apply hx 0)
  have hΦ : ContDiff ℝ ∞ Φ := (ofRealCLM.contDiff.comp hρs).mul (hx0.mul hF)
  have hΦc : HasCompactSupport Φ :=
    ((hasCompactSupport_apply hxc 0).comp_left (map_zero conj)).mul_right.mul_left
  have key (z : ℂ) (hz : z ≠ 0) : s / 2 * (growth c m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2)) ≤
      (2 * (wirtingerBar Φ z / z)).im + ((6 + 16 / κ) * (2 * ε *
        (growth c m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) +
          (‖x z 0‖ ^ 2 / ‖z‖ ^ 2 + ‖x z 1‖ ^ 2 / ‖z‖ ^ 2)) +
        s * (‖productVariation m g x y z‖ ^ 2 +
          ‖productVariation m g x y z‖ ^ 2 / (growth c m z * ‖z‖ ^ 2))) +
        1 / (2 * ε) * (‖hessian κ m g x y z‖ ^ 2 + 2 * κ * (density m g z * ‖y z 0‖ ^ 2))) := by
    have hgd := h.contDiff.differentiable (by simp) z
    have hxd := hx.differentiable (by simp) z
    have hD := wirtingerBar_weight_mul (hρs.differentiable (by simp) z) hxd
      (hF.differentiable (by simp) z)
    rw [(wirtinger_eq κ m g x y z).1,
      (wirtingerBar_exp_mul (κ := κ) (m := m) (y := y) hgd).1 hxd] at hD
    have hα : profileSection g z ≠ 0 := mul_ne_zero hz (ofReal_ne_zero.2 (Real.exp_pos _).ne')
    have h1 := mul_norm_sq_le (s := s) (ρ := growth c m z) (ε := ε) (a := profileSection g z)
      (b := betaSection m g z) (R := 2 * wirtingerBar (fun w => (growth c m w : ℂ)) z) (x₀ := x z 0)
      (u := x z 1) (v := y z 1) (y₀ := y z 0) (S₀ := (hessian κ m g x y z).snd 0)
      (S₁ := (hessian κ m g x y z).snd 1) (D := 2 * (wirtingerBar Φ z / z))
      hs0 (hρ0 z) hε hα ?_ ?_
    · have hG := hρ0 z
      rw [← productVariation, hs2] at h1
      have h2 := mul_le_mul_of_nonneg_right (growth_div_norm_sq_le hκ hm h hc hl hz)
        (show 0 ≤ 2 * ε * (growth c m z * (‖x z 0‖ ^ 2 + ‖x z 1‖ ^ 2)) +
          s * ‖productVariation m g x y z‖ ^ 2 by positivity)
      have h3 : (6 + 16 / κ) * (1 + 1 / (growth c m z * ‖z‖ ^ 2)) *
          (2 * ε * (growth c m z * (‖x z 0‖ ^ 2 + ‖x z 1‖ ^ 2)) +
            s * ‖productVariation m g x y z‖ ^ 2) = (6 + 16 / κ) * (2 * ε *
          (growth c m z * (‖x z 0‖ ^ 2 + ‖x z 1‖ ^ 2) +
            (‖x z 0‖ ^ 2 / ‖z‖ ^ 2 + ‖x z 1‖ ^ 2 / ‖z‖ ^ 2)) +
          s * (‖productVariation m g x y z‖ ^ 2 +
            ‖productVariation m g x y z‖ ^ 2 / (growth c m z * ‖z‖ ^ 2))) := by
        field_simp
      have h4 : (‖(hessian κ m g x y z).snd 0‖ ^ 2 + ‖(hessian κ m g x y z).snd 1‖ ^ 2 +
          2 * κ * (‖betaSection m g z‖ ^ 2 * ‖y z 0‖ ^ 2)) / (2 * ε) ≤
            1 / (2 * ε) * (‖hessian κ m g x y z‖ ^ 2 + 2 * κ * (density m g z * ‖y z 0‖ ^ 2)) := by
        rw [one_div_mul_eq_div]
        gcongr
        · rw [norm_hessian_sq]
          exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      have h5 : 0 ≤ (6 + 16 / κ) * (2 * ε * (growth c m z * ‖y z 1‖ ^ 2)) := by positivity
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      linarith
    · have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_wirtingerBar_growth_le hc m z) 2
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (le_growth c m z) 3)
        (mul_pos hs0 hε).le
      linarith
    · have he : (Real.exp (-g z) : ℂ) * Real.exp (g z) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
      have h2 : profileSection g z * (2 * (wirtingerBar Φ z / z)) =
          Real.exp (g z) * (2 * wirtingerBar Φ z) := by
        rw [profileSection]
        field_simp
      rw [h2, hD, ← hs]
      simp only [map_sub, map_mul, conj_I, conj_ofReal, conj_conj]
      linear_combination (2 * wirtingerBar (fun w => (growth c m w : ℂ)) z *
        (conj (x z 0) * x z 1) + growth c m z * ((conj ((hessian κ m g x y z).snd 0) + I * s *
          (profileSection g z * conj (x z 1) - conj (betaSection m g z) * y z 1)) * x z 1 +
            conj (x z 0) * ((hessian κ m g x y z).snd 1 + I * s * (profileSection g z * x z 0 +
              betaSection m g z * conj (y z 0))))) * he
  have hD : Integrable fun z => 2 * (wirtingerBar Φ z / z) := by
    have h1 := locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport
      (contDiff_wirtinger hΦ).2.continuous (hasCompactSupport_wirtinger hΦc).2
    exact h1.const_mul 2
  have hDi : Integrable fun z => (2 * (wirtingerBar Φ z / z)).im := hD.im
  have hD0 : ∫ z, (2 * (wirtingerBar Φ z / z)).im = 0 := by
    refine (integral_im hD).trans ?_
    have h1 : Φ 0 = 0 := by
      have h2 : x 0 0 = 0 := self_eq_neg.1 (by
        have h3 := congrArg (fun a : EuclideanSpace ℂ (Fin 2) => a 0) (hxo 0)
        rwa [neg_zero] at h3)
      simp [Φ, h2]
    rw [integral_const_mul, integral_wirtingerBar_div (hΦ.of_le (by simp)) hΦc, h1, mul_zero,
      mul_zero, map_zero]
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) h.contDiff hx hy hxc hyc
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have hi4 := integrable_mul_norm_sq hρs.continuous hx hy hxc hyc
  have hx1 (i : Fin 2) := integral_norm_sq_div_le ((contDiff_apply hx i).of_le (by simp))
    (hasCompactSupport_apply hxc i) fun z => by rw [hxo]; rfl
  have hP := integral_productVariation_div_le hκ hm h hc (abs_of_pos hc).le hl hx hy hxc hyc hxo hye
  have hF1 := (hi4.fun_add ((hx1 0).1.fun_add (hx1 1).1)).const_mul (2 * ε)
  have hF2 := (hi1.fun_add hP.1).const_mul s
  have hF3 := (hi3.fun_add (hi2.const_mul (2 * κ))).const_mul (1 / (2 * ε))
  have h1 := integral_mono_ae (hi4.const_mul (s / 2)) (hDi.fun_add
    (((hF1.fun_add hF2).const_mul (6 + 16 / κ)).fun_add hF3))
    (Filter.mem_of_superset (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))) fun z hz => key z hz)
  rw [integral_const_mul, integral_add hDi (((hF1.fun_add hF2).const_mul _).fun_add hF3), hD0,
    zero_add, integral_add ((hF1.fun_add hF2).const_mul _) hF3, integral_const_mul,
    integral_add hF1 hF2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hi4 ((hx1 0).1.fun_add (hx1 1).1), integral_add (hx1 0).1 (hx1 1).1,
    integral_add hi1 hP.1, integral_add hi3 (hi2.const_mul _), integral_const_mul] at h1
  have h2 := integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le
  rw [integral_add hi1 hi2] at h2
  have h3 : 0 ≤ ∫ z, ‖productVariation m g x y z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h4 : 0 ≤ ∫ z, density m g z * ‖y z 0‖ ^ 2 :=
    integral_nonneg fun z => mul_nonneg (density_nonneg m g z) (sq_nonneg _)
  have h5 : ∫ z, ‖productVariation m g x y z‖ ^ 2 ≤
      1 / (2 * κ) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hκ.le h4]
  have h6 : 1 / (2 * ε) * ((∫ z, ‖hessian κ m g x y z‖ ^ 2) +
      2 * κ * ∫ z, density m g z * ‖y z 0‖ ^ 2) ≤ (∫ z, ‖hessian κ m g x y z‖ ^ 2) / ε := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hε, mul_left_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    linarith [mul_nonneg hκ.le h3]
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_right ?_ _) (by positivity)) (mul_le_mul_of_nonneg_left ?_ hs0.le))
      (by positivity)) h6)
  · linarith [(hx1 0).2, (hx1 1).2]
  · linarith [hP.2]

end Odd

/-- **The bound of odd `x` and even `y`** if `c` is positive and large. -/
theorem exists_integral_growth_mul_le (hκ : 0 < κ) : ∃ C t : ℝ, 0 < C ∧ 2 ≤ κ * t ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → 0 < c → t * ‖m‖ ^ 2 ≤ c ^ 3 →
      ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
        HasCompactSupport x → HasCompactSupport y → (∀ z, x (-z) = -x z) → (∀ z, y (-z) = y z) →
          ∫ z, growth c m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) ≤ C * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  set s := √(2 * κ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set Γ := κ * (Real.log 400 + 5) ^ 2
  set K := 6 + 16 / κ
  set L := 1 + 4 * (72 * κ + 6 * Γ)
  have hK : 0 < K := by positivity
  have hL : 0 < L := by positivity
  set ε := s / (8 * K * L) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨4 / s * (72 * ε * K + K * s * (1 / (2 * κ) + 192) + 1 / ε), 2 / κ + 2 / (s * ε),
    by positivity, ?_, fun {c m g} hm h hc ht x y hx hy hxc hyc hxo hye => ?_⟩
  · have h1 : κ * (2 / κ + 2 / (s * ε)) = 2 + 2 * κ / (s * ε) := by field_simp
    rw [h1]
    exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul] at ht
    have hl : 2 * ‖m‖ ^ 2 ≤ κ * c ^ 3 := by
      have h1 : 0 ≤ 2 / (s * ε) * ‖m‖ ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (show 2 / κ * ‖m‖ ^ 2 ≤ c ^ 3 by linarith) hκ.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at h2
    have hm2 : 2 * ‖m‖ ^ 2 ≤ s * ε * c ^ 3 := by
      have h1 : 0 ≤ 2 / κ * ‖m‖ ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left (show 2 / (s * ε) * ‖m‖ ^ 2 ≤ c ^ 3 by linarith)
        (mul_pos hs0 hε0).le
      rwa [← mul_assoc, mul_div_cancel₀ _ (mul_pos hs0 hε0).ne'] at h2
    have h1 := integral_growth_mul_le_add hκ hm h hc hl hx hy hxc hyc hxo hye hε0 hm2
    have h2 := integral_norm_fderiv_apply_le hκ hm h hc (abs_of_pos hc).le hl hx hy hxc hyc
      (h.norm_fderiv_sq_le_of_pos hκ hm hc hl)
    have h3 : 0 ≤ ∫ z, ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h4 : 0 ≤ ∫ z, ‖fderiv ℝ (fun w => y w 1) z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    rw [← hs] at h1
    set A := ∫ z, ‖hessian κ m g x y z‖ ^ 2
    set B := ∫ z, growth c m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2)
    set D := (∫ z, ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2) + ∫ z, ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2
    have h5 : D ≤ 9 * A + (72 * κ + 6 * Γ) * B := by linarith
    have h6 : K * (2 * ε * (B + 4 * D)) ≤ s / 4 * B + 72 * ε * K * A := by
      have h7 : s / 4 * B = K * (2 * ε * (L * B)) := by
        rw [hε]
        field_simp
        ring
      have h8 : L * B = B + 4 * ((72 * κ + 6 * Γ) * B) := by
        simp only [L]
        ring
      rw [h7, h8]
      have h9 := mul_le_mul_of_nonneg_left h5 (mul_pos hε0 hK).le
      linarith
    have h7 : s / 4 * B ≤ (72 * ε * K + K * s * (1 / (2 * κ) + 192) + 1 / ε) * A := by
      rw [mul_add] at h1
      have h8 : (72 * ε * K + K * s * (1 / (2 * κ) + 192) + 1 / ε) * A = 72 * ε * K * A +
          K * (s * ((1 / (2 * κ) + 192) * A)) + A / ε := by ring
      rw [h8]
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 / s by positivity)
    have h9 : 4 / s * (s / 4 * B) = B := by field_simp
    rwa [h9, ← mul_assoc] at h8

end SeibergWitten.ZeroLine
