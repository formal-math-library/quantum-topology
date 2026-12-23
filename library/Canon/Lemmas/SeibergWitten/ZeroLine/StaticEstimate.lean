/-
The linear estimate for the static equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseTerms
import Canon.Lemmas.SeibergWitten.ZeroLine.SharpEstimate

/-!
# The linear estimate for the static equations

Let the constant of the solutions along a line of zeros change slowly along the line. For pairs
that do not change under the half turn about the line the linearised static equations are
invertible, with the bound that the size of the perturbation suggests.

## Main result

* `SeibergWitten.ZeroLine.exists_le_static`: the estimate.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ}

theorem continuous_fieldSize : Continuous fun p : ℝ × ℂ => fieldSize p.1 m p.2 := by
  unfold fieldSize
  fun_prop

/-- The square of the linearised static equations. -/
private theorem norm_staticHessian_sq {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2)
    (g : ℝ → ℂ → ℝ) (p : ℝ × ℂ) :
    ‖staticHessian κ m g (fun p => WithLp.toLp 2 (x p.1 p.2, y p.1 p.2)) p‖ ^ 2 =
      ‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y 1 p.1 p.2‖ ^ 2 +
        ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2 +
          2 * (inner ℂ (twist I (baseDeriv x 1 p.1 p.2) (baseDeriv y 1 p.1 p.2))
            (hessian κ m (g p.1) (x p.1) (y p.1) p.2)).re := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => WithLp.toLp 2 (x p.1 p.2, y p.1 p.2)) _ p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))).symm.hasFDerivAt.comp p
        ((hx.differentiable (by simp) p).hasFDerivAt.prodMk
          (hy.differentiable (by simp) p).hasFDerivAt)
  have h2 : staticHessian κ m g (fun p => WithLp.toLp 2 (x p.1 p.2, y p.1 p.2)) p =
      twist I (baseDeriv x 1 p.1 p.2) (baseDeriv y 1 p.1 p.2) +
        hessian κ m (g p.1) (x p.1) (y p.1) p.2 := by
    rw [baseDeriv_eq hx, baseDeriv_eq hy, staticHessian, h1.fderiv, twist, conj_I, neg_smul]
    rfl
  rw [h2, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, WithLp.prod_norm_sq_eq_of_L2 (twist _ _ _)]
  simp [twist, norm_smul]
  ring

/-- The linear estimate for the two parts of a pair. -/
private theorem exists_integral_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ}
    {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, |deriv c t| ≤ ε * ‖m‖) →
    (∀ t, IsPotential κ (c t) m (g t)) → ∀ x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2),
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℝ × ℂ => y p.1 p.2) →
      HasCompactSupport (fun p : ℝ × ℂ => x p.1 p.2) →
      HasCompactSupport (fun p : ℝ × ℂ => y p.1 p.2) →
      (∀ t z, x t (-z) = -x t z) → (∀ t z, y t (-z) = y t z) →
        ∫ p : ℝ × ℂ, fieldSize (c p.1) m p.2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤
          C * ∫ p, ‖staticHessian κ m g (fun p => WithLp.toLp 2 (x p.1 p.2, y p.1 p.2)) p‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_integral_weight_le hκ
  obtain ⟨ε, hε, h2⟩ := exists_abs_integral_mixed_le (B := ℝ) hκ
  refine ⟨ε, 2 * C, hε, by positivity, fun {m c g} hm hc hcm hg x y hx hy hxc hyc hxt hyt => ?_⟩
  choose G hG using fun c => exists_isPotential hκ hm c
  obtain rfl : g = fun t => G (c t) := funext fun t => (hG (c t)).eq hκ hm (hg t)
  have hGs := contDiff_of_isPotential hκ hm hG
  have h3 := h2 (v := 1) hm hG hc (fun t => by rw [fderiv_apply_one_eq_deriv]; exact hcm t)
    x y hx hy hxc hyc I norm_I
  have hN := integrable_norm_sq (μ := volume) (contDiff_hessian_base (κ := κ) (m := m) hGs hc hx
    hy).continuous (hasCompactSupport_hessian_family (fun b => G (c b)) hxc hyc)
  have h5 := (integrable_norm_sq (μ := volume) (contDiff_baseDeriv hx 1).continuous
    (hasCompactSupport_baseDeriv hx hxc 1)).fun_add (integrable_norm_sq
      (contDiff_baseDeriv hy 1).continuous (hasCompactSupport_baseDeriv hy hyc 1))
  have h6 := integrable_mixed (κ := κ) (m := m) hGs hc hx hy hxc hyc 1 I
  have h7 := integral_congr_ae (μ := volume) (.of_forall fun p =>
    norm_staticHessian_sq (κ := κ) (m := m) hx hy (fun t => G (c t)) p)
  rw [integral_add (h5.fun_add hN) (h6.const_mul 2), integral_add h5 hN, integral_const_mul] at h7
  have h8 : ∫ p : ℝ × ℂ, fieldSize (c p.1) m p.2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤
      C * ∫ p : ℝ × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 := by
    have h8 : Continuous fun p : ℝ × ℂ => fieldSize (c p.1) m p.2 :=
      continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
    have hi {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2)
        (hxc : HasCompactSupport fun p : ℝ × ℂ => x p.1 p.2) :
        Integrable fun p : ℝ × ℂ => fieldSize (c p.1) m p.2 * ‖x p.1 p.2‖ ^ 2 :=
      (h8.mul (hx.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hxc.mono fun p hp hp' => hp (by simp [show x p.1 p.2 = 0 from hp']))
    have h9 : Integrable fun p : ℝ × ℂ =>
        fieldSize (c p.1) m p.2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) := by
      simp only [mul_add]
      exact (hi hx hxc).fun_add (hi hy hyc)
    refine (integral_prod _ h9).trans_le (le_trans ?_ (congrArg (C * ·) (integral_prod _ hN)).ge)
    dsimp only
    rw [← integral_const_mul]
    refine integral_mono h9.integral_prod_left (hN.integral_prod_left.const_mul C) fun t => ?_
    have h10 := h1 hm (hG (c t)) (x t) (y t) (contDiff_slice hx t) (contDiff_slice hy t)
      (hasCompactSupport_slice hxc t) (hasCompactSupport_slice hyc t) (hxt t) (hyt t)
    have hd {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x) :
        Integrable (fun z => ‖fderiv ℝ x z‖ ^ 2) ∧
          Integrable fun z => fieldSize (c t) m z * ‖x z‖ ^ 2 :=
      ⟨integrable_norm_sq (hx.continuous_fderiv (by simp)) (hxc.fderiv ℝ),
        ((h8.comp (Continuous.prodMk_right t)).mul
          (hx.continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (hxc.mono fun z hz hz' => hz (by simp [hz']))⟩
    obtain ⟨h11, h12⟩ := hd (contDiff_slice hx t) (hasCompactSupport_slice hxc t)
    obtain ⟨h13, h14⟩ := hd (contDiff_slice hy t) (hasCompactSupport_slice hyc t)
    refine (integral_mono ?_ ?_ fun z => ?_).trans h10
    · simp only [mul_add]
      exact h12.fun_add h14
    · simp only [mul_add]
      exact (h11.fun_add h13).fun_add (h12.fun_add h14)
    · exact le_add_of_nonneg_left (by positivity)
  have h9 : 0 ≤ ∫ p : ℝ × ℂ, (‖baseDeriv x 1 p.1 p.2‖ ^ 2 + ‖baseDeriv y 1 p.1 p.2‖ ^ 2) :=
    integral_nonneg fun p => by positivity
  have h10 := (abs_le.1 h3).1
  have h11 : 0 ≤ ∫ p : ℝ × ℂ, ‖hessian κ m (G (c p.1)) (x p.1) (y p.1) p.2‖ ^ 2 :=
    integral_nonneg fun p => sq_nonneg _
  refine h8.trans ?_
  rw [mul_comm 2 C, mul_assoc, h7]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith

/-- **The linear estimate** for the static equations. -/
theorem exists_le_static (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, |deriv c t| ≤ ε * ‖m‖) →
    (∀ t, IsPotential κ (c t) m (g t)) →
      ∀ V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
        ContDiff ℝ ∞ V → HasCompactSupport V → IsEquivariant V →
          ∫ p, fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2 ≤ C * ∫ p, ‖staticHessian κ m g V p‖ ^ 2 := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_integral_le hκ
  refine ⟨ε, C, hε, hC, fun {m c g} hm hc hcm hg V hV hVc hVt => ?_⟩
  simp only [WithLp.prod_norm_sq_eq_of_L2 (V _)]
  exact h hm hc hcm hg (fun t z => (V (t, z)).fst) (fun t z => (V (t, z)).snd)
    ((WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hV)
    ((WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hV)
    (hVc.comp_left (g := WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))
      (map_zero _))
    (hVc.comp_left (g := WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))
      (map_zero _))
    (fun t z => congrArg (·.fst) (hVt t z)) fun t z => congrArg (·.snd) (hVt t z)

end SeibergWitten.ZeroLine
