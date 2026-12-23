/-
The linear estimate near a line of zeros in dimension four.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseTerms

/-!
# The linear estimate near a line of zeros

Let the constant of the solutions along a line of zeros change slowly along a plane of parameters.
The squares of the linear equations are the squares of the derivatives along this plane, the square
of the linearised equations across it and mixed terms, which are small.

## Main results

* `SeibergWitten.ZeroLine.exists_integral_hessian_le`: the linearised equations across the plane.
* `SeibergWitten.ZeroLine.exists_le_base`: the estimate.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The mixed term of the derivatives in the base has integral zero. -/
theorem integral_inner_I_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {u : ℂ × ℂ → V} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ p, (inner ℂ (fderiv ℝ u p (1, 0)) (I • fderiv ℝ u p (I, 0))).re = 0 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  have hD : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have h1 (v w : ℂ × ℂ) : Integrable (fun p =>
      fderiv ℝ (fun p => inner ℂ (u p) (I • fderiv ℝ u p v)) p w) ∧
        ∫ p, fderiv ℝ (fun p => inner ℂ (u p) (I • fderiv ℝ u p v)) p w = 0 := by
    have h2 : ContDiff ℝ 1 fun p => inner ℂ (u p) (I • fderiv ℝ u p v) :=
      (hu.inner ℂ ((hD.clm_apply contDiff_const).const_smul I)).of_le (by simp)
    have h3 : HasCompactSupport fun p => inner ℂ (u p) (I • fderiv ℝ u p v) :=
      hc.mono fun p hp hp' => hp (by simp [hp'])
    exact ⟨((h2.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (h3.fderiv_apply ℝ w),
        AngularForm.integral_fderiv_apply_eq_zero h2 h3 w⟩
  have h2 (p v w : ℂ × ℂ) : fderiv ℝ (fun p => inner ℂ (u p) (I • fderiv ℝ u p v)) p w =
      inner ℂ (u p) (I • fderiv ℝ (fderiv ℝ u) p w v) +
        inner ℂ (fderiv ℝ u p w) (I • fderiv ℝ u p v) := by
    have h4 : HasFDerivAt (fun q => I • fderiv ℝ u q v) _ p :=
      ((hD.differentiable (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)).const_smul I
    rw [fderiv_inner_apply ℂ (hu.differentiable (by simp) p) h4.differentiableAt, h4.fderiv]
    simp [inner_smul_right]
  have h3 (p : ℂ × ℂ) : fderiv ℝ (fderiv ℝ u) p (1, 0) (I, 0) =
      fderiv ℝ (fderiv ℝ u) p (I, 0) (1, 0) := by
    refine (hu.contDiffAt.isSymmSndFDerivAt ?_) _ _
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have h4 := integral_sub (h1 (I, 0) (1, 0)).1 (h1 (1, 0) (I, 0)).1
  rw [(h1 (I, 0) (1, 0)).2, (h1 (1, 0) (I, 0)).2, sub_zero] at h4
  have h5 (p : ℂ × ℂ) : fderiv ℝ (fun p => inner ℂ (u p) (I • fderiv ℝ u p (I, 0))) p (1, 0) -
      fderiv ℝ (fun p => inner ℂ (u p) (I • fderiv ℝ u p (1, 0))) p (I, 0) =
        ((2 * (inner ℂ (fderiv ℝ u p (1, 0)) (I • fderiv ℝ u p (I, 0))).re : ℝ) : ℂ) := by
    rw [h2, h2, h3, inner_smul_right (fderiv ℝ u p (1, 0)), inner_smul_right (fderiv ℝ u p (I, 0)),
      ← inner_conj_symm (fderiv ℝ u p (I, 0))]
    generalize inner ℂ (fderiv ℝ u p (1, 0)) (fderiv ℝ u p (I, 0)) = a
    apply Complex.ext <;> simp
    ring
  simp only [h5] at h4
  rw [integral_complex_ofReal, ofReal_eq_zero, integral_const_mul] at h4
  simpa using h4

variable {κ : ℝ} {m : ℂ} {g : ℂ → ℝ} {G : ℝ → ℂ → ℝ} {c : ℂ → ℝ}
  {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The squares of the equations. -/
private theorem norm_sq_add_eq (a b d e : EuclideanSpace ℂ (Fin 2))
    (S : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ‖a + I • b + S.fst‖ ^ 2 + ‖d - I • e + S.snd‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2 + ‖S‖ ^ 2 +
        2 * ((inner ℂ a (I • b)).re - (inner ℂ d (I • e)).re) +
        (2 * (inner ℂ (twist 1 a d) S).re + 2 * (inner ℂ (twist I b e) S).re) := by
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ) a, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    WithLp.prod_norm_sq_eq_of_L2, norm_smul, norm_smul, norm_I]
  simp only [twist, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.re_to_complex,
    inner_add_left, inner_sub_left, conj_I, map_one, one_smul, add_re, sub_re, neg_smul,
    inner_neg_left, neg_re]
  ring

theorem opNorm_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℂ →L[ℝ] V) : ‖L‖ ^ 2 ≤ ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_)
    2).trans_eq (Real.sq_sqrt (by positivity))
  have h1 : L v = v.re • L 1 + v.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by simp [re_add_im])
  have h2 : ‖L v‖ ≤ |v.re| * ‖L 1‖ + |v.im| * ‖L I‖ := by
    rw [h1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs])
  refine h2.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← normSq_eq_norm_sq, normSq_apply]
  have h3 := sq_nonneg (|v.re| * ‖L I‖ - |v.im| * ‖L 1‖)
  have h4 := sq_abs v.re
  have h5 := sq_abs v.im
  linear_combination h3 + (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) * (h4 + h5)

private theorem integral_eq_integral {f : ℂ × ℂ → ℝ} (hf : Integrable f) :
    ∫ p, f p = ∫ b, ∫ z, f (b, z) :=
  integral_prod f hf

private theorem integral_six {f₁ f₂ f₃ f₄ f₅ f₆ : ℂ × ℂ → ℝ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (h₅ : Integrable f₅)
    (h₆ : Integrable f₆) :
    (Integrable fun p => f₁ p + f₂ p + 2 * (f₃ p - f₄ p) + (2 * f₅ p + 2 * f₆ p)) ∧
      ∫ p, (f₁ p + f₂ p + 2 * (f₃ p - f₄ p) + (2 * f₅ p + 2 * f₆ p)) =
        (∫ p, f₁ p) + (∫ p, f₂ p) + 2 * ((∫ p, f₃ p) - ∫ p, f₄ p) +
          (2 * (∫ p, f₅ p) + 2 * ∫ p, f₆ p) := by
  have h7 := h₁.fun_add h₂
  have h8 : Integrable fun p => 2 * (f₃ p - f₄ p) := (h₃.sub h₄).const_mul 2
  have h9 := (h₅.const_mul 2).fun_add (h₆.const_mul 2)
  refine ⟨(h7.fun_add h8).fun_add h9, ?_⟩
  rw [integral_add (h7.fun_add h8) h9, integral_add h7 h8, integral_add h₁ h₂, integral_const_mul,
    integral_sub h₃ h₄, integral_add (h₅.const_mul 2) (h₆.const_mul 2), integral_const_mul,
    integral_const_mul]

section Energy

variable (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2) (hc : ContDiff ℝ ∞ c)
  (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
  (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
  (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2)
include hG hc hx hy hxc hyc

private theorem integrable_energy :
    (Integrable fun p : ℂ × ℂ => ‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
      ‖baseDeriv y 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y I p.1 p.2‖ ^ 2) ∧
      Integrable fun p : ℂ × ℂ => ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 := by
  have hd {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
      (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) (σ : ℂ) :
      Integrable fun p : ℂ × ℂ => ‖baseDeriv x σ p.1 p.2‖ ^ 2 :=
    integrable_norm_sq (contDiff_baseDeriv hx σ).continuous (hasCompactSupport_baseDeriv hx hxc σ)
  exact ⟨(((hd hx hxc 1).fun_add (hd hx hxc I)).fun_add (hd hy hyc 1)).fun_add (hd hy hyc I),
    integrable_norm_sq (contDiff_hessian_base hG hc hx hy).continuous
      (hasCompactSupport_hessian_family (fun b => G (c b)) hxc hyc)⟩

private theorem integral_norm_sq_add :
    (Integrable fun p : ℂ × ℂ => ‖baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2 +
        (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2).fst‖ ^ 2 +
      ‖baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2 +
        (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2).snd‖ ^ 2) ∧
      ∫ p : ℂ × ℂ, (‖baseDeriv x 1 p.1 p.2 + I • baseDeriv x I p.1 p.2 +
          (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2).fst‖ ^ 2 +
        ‖baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2 +
          (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2).snd‖ ^ 2) =
        (∫ p : ℂ × ℂ, (‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
          ‖baseDeriv y 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y I p.1 p.2‖ ^ 2)) +
        (∫ p : ℂ × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2) +
        (2 * (∫ p : ℂ × ℂ, (inner ℂ (twist 1 (baseDeriv x 1 p.1 p.2) (baseDeriv y 1 p.1 p.2))
          (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re) +
        2 * ∫ p : ℂ × ℂ, (inner ℂ (twist I (baseDeriv x I p.1 p.2) (baseDeriv y I p.1 p.2))
          (hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2)).re) := by
  simp only [norm_sq_add_eq]
  obtain ⟨h1, h2⟩ := integrable_energy (κ := κ) (m := m) hG hc hx hy hxc hyc
  have hI {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
      (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2) :
      (Integrable fun p : ℂ × ℂ =>
        (inner ℂ (baseDeriv x 1 p.1 p.2) (I • baseDeriv x I p.1 p.2)).re) ∧
        ∫ p : ℂ × ℂ, (inner ℂ (baseDeriv x 1 p.1 p.2) (I • baseDeriv x I p.1 p.2)).re = 0 := by
    refine ⟨(((contDiff_baseDeriv hx 1).continuous.inner (𝕜 := ℂ)
      ((contDiff_baseDeriv hx I).const_smul I).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_baseDeriv hx hxc 1).mono fun p hp hp' => hp
          ((congrArg (inner ℂ · _) hp').trans (inner_zero_left _)))).re, ?_⟩
    simp only [fun (v : ℂ) (p : ℂ × ℂ) => baseDeriv_eq hx v p.1 p.2]
    exact integral_inner_I_smul hx hxc
  have hT (σ : ℂ) := integrable_mixed (κ := κ) (m := m) hG hc hx hy hxc hyc σ σ
  obtain ⟨h3, h4⟩ := integral_six h1 h2 (hI hx hxc).1 (hI hy hyc).1 (hT 1) (hT I)
  refine ⟨h3, h4.trans ?_⟩
  rw [(hI hx hxc).2, (hI hy hyc).2]
  ring

end Energy

/-- The squares of the equations bound the derivatives along the plane of parameters and the
linearised equations across it. -/
private theorem exists_energy_le (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {m : ℂ} {c : ℂ → ℝ}
    {G : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ c, IsPotential κ c m (G c)) → ∀ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        (∫ p : ℂ × ℂ, (‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
          ‖baseDeriv y 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y I p.1 p.2‖ ^ 2)) +
        1 / 2 * ∫ p : ℂ × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 ≤
          ∫ b, ∫ z, (‖baseDeriv x 1 b z + I • baseDeriv x I b z +
              (hessian κ m (G (c b)) (x b) (y b) z).fst‖ ^ 2 +
            ‖baseDeriv y 1 b z - I • baseDeriv y I b z +
              (hessian κ m (G (c b)) (x b) (y b) z).snd‖ ^ 2) := by
  obtain ⟨ε, hε, h2⟩ := exists_abs_integral_mixed_le (B := ℂ) hκ
  refine ⟨ε, hε, fun {m c G} hm hc hcm hG x y hx hy hxc hyc => ?_⟩
  have hGs := contDiff_of_isPotential hκ hm hG
  obtain ⟨hQ, hQe⟩ := integral_norm_sq_add (κ := κ) (m := m) hGs hc hx hy hxc hyc
  have hR (σ : ℂ) (hσ : ‖σ‖ = 1) := h2 (v := σ) hm hG hc
    (fun b => ((fderiv ℝ c b).le_opNorm σ).trans (by rw [hσ, mul_one]; exact hcm b)) x y hx hy hxc
      hyc σ hσ
  have h3 := abs_le.1 (hR 1 norm_one)
  have h4 := abs_le.1 (hR I norm_I)
  have h5 := hQe.ge
  rw [integral_eq_integral hQ] at h5
  exact le_trans (by linarith [h3.1, h4.1]) h5

/-- The linearised equations across the plane of parameters are bounded by all of them. -/
theorem exists_integral_hessian_le (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {m : ℂ} {c : ℂ → ℝ}
    {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ b, IsPotential κ (c b) m (g b)) → ∀ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        ∫ p : ℂ × ℂ, ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2 ≤
          2 * ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
              (hessian κ m (g b) (x b) (y b) z).fst‖ ^ 2 +
            ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
              (hessian κ m (g b) (x b) (y b) z).snd‖ ^ 2) := by
  obtain ⟨ε, hε, h⟩ := exists_energy_le hκ
  refine ⟨ε, hε, fun {m c g} hm hc hcm hg x y hx hy hxc hyc => ?_⟩
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun b => G (c b) := funext fun b => (hG (c b)).eq hκ hm (hg b)
  have h1 := h hm hc hcm hG x y hx hy hxc hyc
  have h2 : 0 ≤ ∫ p : ℂ × ℂ, (‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
      ‖baseDeriv y 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y I p.1 p.2‖ ^ 2) :=
    integral_nonneg fun p => by positivity
  simp only [baseDeriv] at h1 h2
  linarith

/-- **The linear estimate** near a line of zeros, over a plane of parameters. -/
theorem exists_le_base (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ} {c : ℂ → ℝ}
    {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ b, IsPotential κ (c b) m (g b)) → ∀ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
            ‖m‖ ^ 2 / (‖m‖ ^ (4 / 3 : ℝ) + c b ^ 2) * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) ≤
          C * ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
              (hessian κ m (g b) (x b) (y b) z).fst‖ ^ 2 +
            ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
              (hessian κ m (g b) (x b) (y b) z).snd‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_hessian hκ
  obtain ⟨ε, hε, h2⟩ := exists_energy_le hκ
  refine ⟨ε, 1 + 2 * C₁, hε, by positivity, fun {m c g} hm hc hcm hg x y hx hy hxc hyc => ?_⟩
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun b => G (c b) := funext fun b => (hG (c b)).eq hκ hm (hg b)
  have hGs := contDiff_of_isPotential hκ hm hG
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  obtain ⟨hP, hN⟩ := integrable_energy (κ := κ) (m := m) hGs hc hx hy hxc hyc
  have h6 : ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
      ‖m‖ ^ 2 / (‖m‖ ^ (4 / 3 : ℝ) + c b ^ 2) * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) ≤
      (∫ p : ℂ × ℂ, (‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
        ‖baseDeriv y 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y I p.1 p.2‖ ^ 2)) +
        C₁ * ∫ p : ℂ × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 := by
    rw [integral_eq_integral hP, integral_eq_integral hN, ← integral_const_mul, ← integral_add
      hP.integral_prod_left (hN.integral_prod_left.const_mul C₁)]
    refine integral_mono_of_nonneg (.of_forall fun b => integral_nonneg fun z => by positivity)
      (hP.integral_prod_left.add (hN.integral_prod_left.const_mul C₁)) ?_
    filter_upwards [hP.prod_right_ae] with b hb
    have hxs := contDiff_slice hx b
    have hys := contDiff_slice hy b
    have hxcs := hasCompactSupport_slice hxc b
    have hycs := hasCompactSupport_slice hyc b
    have hi {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x) :
        Integrable fun z => ‖x z‖ ^ 2 :=
      (hx.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hxc.mono fun z hz hz' => hz (by simp [hz']))
    have h6 := h1 hm (hG (c b)) (x b) (y b) hxs hys hxcs hycs
    have h7 : ‖m‖ ^ 2 / (‖m‖ ^ (4 / 3 : ℝ) + c b ^ 2) * ∫ z, (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ≤
        C₁ * ∫ z, ‖hessian κ m (G (c b)) (x b) (y b) z‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have h8 := ((hi hxs hxcs).fun_add (hi hys hycs)).const_mul
      (‖m‖ ^ 2 / (‖m‖ ^ (4 / 3 : ℝ) + c b ^ 2))
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity) (hb.fun_add h8)
      (.of_forall fun z => ?_)).trans ((integral_add hb h8).trans_le ?_)
    · have h9 := opNorm_sq_le (fderiv ℝ (fun b => x b z) b)
      have h10 := opNorm_sq_le (fderiv ℝ (fun b => y b z) b)
      simp only [baseDeriv]
      linarith
    · rw [integral_const_mul]
      exact add_le_add_right h7 _
  have h7 : 0 ≤ ∫ p : ℂ × ℂ, (‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv x I p.1 p.2‖ ^ 2 +
      ‖baseDeriv y 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y I p.1 p.2‖ ^ 2) :=
    integral_nonneg fun p => by positivity
  have h8 : 0 ≤ ∫ p : ℂ × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 :=
    integral_nonneg fun p => sq_nonneg _
  refine h6.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h2 hm hc hcm hG x y hx hy hxc hyc)
    (show 0 ≤ 1 + 2 * C₁ by positivity)))
  linarith [mul_nonneg hC₁.le h7]

end SeibergWitten.ZeroLine
