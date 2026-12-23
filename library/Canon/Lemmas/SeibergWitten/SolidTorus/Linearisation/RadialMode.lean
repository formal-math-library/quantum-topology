/-
Radial functions along the radius and the linear radial vortex equation.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Radial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The linearised radial vortex equation

## Main results

* `SeibergWitten.SolidTorus.eq_zero_of_radial_linear`: the equation `(σ D')' = c D` with `c ≥ 0`
  has no solution bounded at the core and small arbitrarily far out but zero.
* `SeibergWitten.SolidTorus.frameD_radialPoint`: the derivatives of a radial function on the
  radius.
-/

open scoped ContDiff
open Set Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

/-- If `σ D' = U` and `U' = c D` with `c ≥ 0`, `U` is at most a multiple of `√σ` near zero and
`D` is small arbitrarily far out, then `D` is zero. -/
theorem eq_zero_of_radial_linear {D U c : ℝ → ℝ} {C : ℝ}
    (hD : ∀ σ, 0 < σ → HasDerivAt D (U σ / σ) σ)
    (hU : ∀ σ, 0 < σ → HasDerivAt U (c σ * D σ) σ) (hc : ∀ σ, 0 < σ → 0 ≤ c σ)
    (hC : ∀ σ ∈ Ioc (0 : ℝ) 1, |U σ| ≤ C * Real.sqrt σ)
    (hinf : ∀ ε > 0, ∀ T, ∃ t, T ≤ t ∧ D t ^ 2 ≤ ε) {σ : ℝ} (hσ : 0 < σ) : D σ = 0 := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 1 (right_mem_Ioc.2 one_pos))
    simpa using this
  -- `D` stays bounded at the core
  have hbd : ∀ t ∈ Ioc (0 : ℝ) 1, |D t| ≤ |D 1| + 2 * C := fun t ht => by
    have hd : ∀ (e : ℝ), ∀ x ∈ Icc t 1,
        HasDerivAt (fun x => D x + e * (2 * C * Real.sqrt x)) (U x / x + e * (C / Real.sqrt x)) x :=
        fun e x hx => by
      refine ((hD x (ht.1.trans_le hx.1)).add
        ((((Real.hasDerivAt_sqrt (ht.1.trans_le hx.1).ne').const_mul (2 * C)).const_mul e))
          ).congr_deriv ?_
      ring
    have hb : ∀ x ∈ Ioo t 1, |U x / x| ≤ C / Real.sqrt x := fun x hx => by
      have h0 : 0 < x := ht.1.trans hx.1
      rw [abs_div, abs_of_pos h0]
      refine (div_le_div_of_nonneg_right (hC x ⟨h0, hx.2.le⟩) h0.le).trans_eq ?_
      have := Real.mul_self_sqrt h0.le
      field_simp
      linear_combination C * this
    have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1)
      (fun x hx => (hd 1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd 1 x (interior_subset hx)).hasDerivWithinAt) (fun x hx => by
        rw [interior_Icc] at hx
        linarith [(abs_le.1 (hb x hx)).1]) (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2
    have h2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 1)
      (f := fun x => -(D x + -1 * (2 * C * Real.sqrt x)))
      (fun x hx => (hd (-1) x hx).neg.continuousAt.continuousWithinAt)
      (fun x hx => (hd (-1) x (interior_subset hx)).neg.hasDerivWithinAt) (fun x hx => by
        rw [interior_Icc] at hx
        linarith [(abs_le.1 (hb x hx)).2]) (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2
    simp only [Real.sqrt_one] at h1 h2
    have h3 := mul_nonneg hC0 (Real.sqrt_nonneg t)
    rw [abs_le]
    constructor <;> linarith [le_abs_self (D 1), neg_abs_le (D 1)]
  have hmono : MonotoneOn (fun t => D t * U t) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun t ht => ((hD t ht).mul (hU t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hD t (interior_subset ht)).mul (hU t (interior_subset ht))).hasDerivWithinAt)
      fun t ht => ?_
    have ht : 0 < t := interior_subset (s := Ioi (0 : ℝ)) ht
    refine add_nonneg ?_ ?_
    · rw [div_mul_eq_mul_div]
      exact div_nonneg (mul_self_nonneg _) ht.le
    · nlinarith [mul_nonneg (hc t ht) (mul_self_nonneg (D t))]
  have hnn : ∀ t, 0 < t → 0 ≤ D t * U t := fun t ht => by
    refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ (by
      filter_upwards [Ioo_mem_nhdsGT ht] with x hx using hmono hx.1 ht hx.2.le)
    refine squeeze_zero_norm' (a := fun x => (|D 1| + 2 * C) * (C * Real.sqrt x)) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbd x hx) (hC x hx) (abs_nonneg _) (by positivity)
    · exact ((continuous_const.mul (continuous_const.mul Real.continuous_sqrt)).tendsto'
        (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hsq : MonotoneOn (fun t => D t ^ 2) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * (D t * U t) / t)
      (convex_Ioi 0) (fun t ht => ((hD t ht).fun_pow 2).continuousAt.continuousWithinAt)
      (fun t ht => (((hD t (interior_subset ht)).fun_pow 2).congr_deriv ?_).hasDerivWithinAt)
      fun t ht => ?_
    · simp
      ring
    · rw [interior_Ioi] at ht
      exact div_nonneg (mul_nonneg zero_le_two (hnn t ht)) (le_of_lt ht)
  have h0 : D σ ^ 2 ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨t, ht, htε⟩ := hinf ε hε σ
    rw [zero_add]
    exact (hsq hσ (hσ.trans_le ht) ht).trans htε
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))

variable {q : ℝ → ℝ} {s ℓ : ℝ} {F : (Fin 3 → ℝ) → ℝ}

/-- A function along the radius has half its derivative in the first plane coordinate, divided by
the radius. -/
theorem hasDerivAt_comp_radialPoint (hF : Differentiable ℝ F) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun τ => F (radialPoint τ))
      (fderiv ℝ F (radialPoint σ) (Pi.single 1 1) / (2 * Real.sqrt σ)) σ := by
  refine ((hF _).hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_radialPoint hσ)).congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- On the radius a radial function has no derivative across it. -/
theorem frameD_radialPoint (hs : Irrational (s * ℓ / (2 * Real.pi))) (hF : Differentiable ℝ F)
    (hper : ∀ y, F (y + Pi.single 0 ℓ) = F y) (h0 : ∀ y, frameD q s 0 F y = 0) {σ : ℝ}
    (hσ : 0 < σ) :
    frameD q s 1 F (radialPoint σ) =
        scale q (radialPoint σ) * fderiv ℝ F (radialPoint σ) (Pi.single 1 1) ∧
      frameD q s 2 F (radialPoint σ) = 0 ∧
      fderiv ℝ F (radialPoint σ) (Pi.single 2 1) = 0 := by
  set y := radialPoint σ
  have hx : fderiv ℝ F y (Pi.single 0 1) = 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => y + τ • (Pi.single 0 1 : Fin 3 → ℝ)) (Pi.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 3 → ℝ)).const_add y
    have hline : HasDerivAt (fun τ : ℝ => F (y + τ • Pi.single 0 1))
        (fderiv ℝ F y (Pi.single 0 1)) 0 := by
      have := (hF _).hasFDerivAt.comp_hasDerivAt 0 h1
      simpa [Function.comp_def] using this
    refine hline.unique ((hasDerivAt_const (0 : ℝ) (F y)).congr_of_eventuallyEq
      (.of_forall fun τ => ?_))
    show F (y + τ • Pi.single 0 1) = F y
    rw [eq_radial_of_frameD_zero hs hF hper h0, eq_radial_of_frameD_zero hs hF hper h0 y]
    simp [coreDistSq]
  have he : frameField q s 0 y =
      Pi.single 0 1 - (s * Real.sqrt σ) • (Pi.single 2 1 : Fin 3 → ℝ) := by
    funext i
    fin_cases i <;> simp [frameField, y, radialPoint]
  have h2 : fderiv ℝ F y (Pi.single 2 1) = 0 := by
    have h := h0 y
    rw [frameD, he, map_sub, map_smul, hx, zero_sub, neg_eq_zero, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left
      (mul_ne_zero (fun e => hs.ne_zero (by simp [e])) (Real.sqrt_pos.2 hσ).ne')
  simp [frameD, frameField, h2]

end SeibergWitten.SolidTorus

end
