import Canon.Other.Proofs.Lemmas.Analysis.SlowlyVarying
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Int.Interval

/-!
# Scaled lattice sums

For a smooth compactly supported `Φ` the sum over the lattice of polynomially bounded coefficients
times `Φ (λ / r)` is slowly varying in `r`: the derivatives of `r ↦ Φ (λ / r)` are functions of
`λ / r` of the same kind times powers of `1 / r`.

## Main results

* `Canon.norm_fwdDiff_iter_le`: the differences of a function are bounded by its derivatives.
* `Canon.isSlowlyVarying_scaledSum`
-/

open Filter Asymptotics
open scoped Topology fwdDiff ContDiff

namespace Canon

/-- The `N`th difference at `a` is bounded by the `N`th derivative on `[a, a + N]`. -/
theorem norm_fwdDiff_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ} {a : ℕ} :
    ∀ {N : ℕ} {g : ℕ → ℝ → E},
      (∀ j < N, ∀ x ∈ Set.Icc (a : ℝ) (a + N), HasDerivAt (g j) (g (j + 1) x) x) →
      (∀ x ∈ Set.Icc (a : ℝ) (a + N), ‖g N x‖ ≤ C) →
        ‖Δ_[1]^[N] (fun r : ℕ => g 0 r) a‖ ≤ C := by
  intro N
  induction N with
  | zero => exact fun _ hb => by simpa using hb a (by simp)
  | succ N ih =>
    intro g hd hb
    have hmem : ∀ x ∈ Set.Icc (a : ℝ) (a + N), ∀ y ∈ Set.Icc x (x + 1),
        y ∈ Set.Icc (a : ℝ) (a + (N + 1 : ℕ)) := fun x hx y hy => by
      simp only [Set.mem_Icc, Nat.cast_succ] at *
      exact ⟨by linarith, by linarith⟩
    have e : Δ_[1] (fun r : ℕ => g 0 r) = fun r : ℕ => g 0 ((r : ℝ) + 1) - g 0 r := by
      funext r
      simp [fwdDiff]
    rw [Function.iterate_succ_apply, e]
    refine ih (g := fun j x => g j (x + 1) - g j x) (fun j hj x hx => ?_) fun x hx => ?_
    · exact (HasDerivAt.comp_add_const x 1
        (hd j (by omega) (x + 1) (hmem x hx _ (by simp)))).sub
        (hd j (by omega) x (hmem x hx _ (by simp)))
    · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g N) (f' := g (N + 1))
        (a := x) (b := x + 1) (C := C)
        (fun y hy => (hd N (by omega) y (hmem x hx y hy)).hasDerivWithinAt)
        (fun y hy => hb y (hmem x hx y (Set.Ico_subset_Icc_self hy))) (x + 1) (by simp)
      simpa using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of `x ↦ Φ (x⁻¹ v)` are `x ^ (-j)` times functions of `x⁻¹ v` of the same
kind, uniformly in `v`. -/
theorem exists_scaled_derivatives {Φ : E → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) :
    ∃ ψ : ℕ → E → ℂ, ψ 0 = Φ ∧ (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j)) ∧
      ∀ (v : E) (j : ℕ) (x : ℝ), x ≠ 0 →
        HasDerivAt (fun x : ℝ => ((x⁻¹ ^ j : ℝ) : ℂ) * ψ j (x⁻¹ • v))
          (((x⁻¹ ^ (j + 1) : ℝ) : ℂ) * ψ (j + 1) (x⁻¹ • v)) x := by
  let ψ : ℕ → E → ℂ := fun j =>
    Nat.rec Φ (fun j f y => (-(j : ℂ)) * f y - fderiv ℝ f y y) j
  have hψ : ∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) := by
    intro j
    induction j with
    | zero => exact ⟨hΦ, hs⟩
    | succ j ih =>
      refine ⟨(contDiff_const.mul ih.1).sub
        ((ih.1.fderiv_right (by simp)).clm_apply contDiff_id), ?_⟩
      refine HasCompactSupport.of_support_subset_isCompact
        (ih.2.isCompact.union (ih.2.fderiv (𝕜 := ℝ)).isCompact) fun y hy => ?_
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      refine hy ?_
      show (-(j : ℂ)) * ψ j y - fderiv ℝ (ψ j) y y = 0
      rw [image_eq_zero_of_notMem_tsupport hc.1, image_eq_zero_of_notMem_tsupport hc.2]
      simp
  refine ⟨ψ, rfl, fun j => ⟨(hψ j).1.continuous, (hψ j).2⟩, fun v j x hx => ?_⟩
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹ • v) ((-(x ^ 2)⁻¹) • v) x :=
    (hasDerivAt_inv hx).smul_const v
  have h2 := (((hψ j).1.differentiable (by simp)) (x⁻¹ • v)).hasFDerivAt.comp_hasDerivAt x h1
  have h3 : HasDerivAt (fun x : ℝ => ((x⁻¹ ^ j : ℝ) : ℂ))
      (((j : ℝ) * x⁻¹ ^ (j - 1) * -(x ^ 2)⁻¹ : ℝ) : ℂ) x :=
    (HasDerivAt.fun_pow (hasDerivAt_inv hx) j).ofReal_comp
  refine (h3.mul h2).congr_deriv ?_
  have e : ψ (j + 1) (x⁻¹ • v) =
      (-(j : ℂ)) * ψ j (x⁻¹ • v) - fderiv ℝ (ψ j) (x⁻¹ • v) (x⁻¹ • v) := rfl
  rw [Function.comp_apply, map_smul, e, map_smul, Complex.real_smul, Complex.real_smul]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rcases j with _ | i
  · push_cast
    field_simp
    ring
  · push_cast [Nat.succ_sub_one]
    simp only [inv_pow, pow_succ]
    field_simp
    ring

/-- A lattice sum of polynomially bounded coefficients times `Φ (λ / r)`, `Φ` smooth with compact
support, is slowly varying. -/
theorem isSlowlyVarying_scaledSum {ι : Type*} [Fintype ι] {Φ : (ι → ℝ) → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) {c : (ι → ℤ) → ℂ} {C : ℝ} {m : ℕ}
    (hc : ∀ l : ι → ℤ, ‖c l‖ ≤ C * (1 + ‖fun i => (l i : ℝ)‖) ^ m) :
    IsSlowlyVarying fun r : ℕ => ∑' l : ι → ℤ, c l * Φ ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) := by
  classical
  obtain ⟨ψ, hψ0, hψ, hψd⟩ := exists_scaled_derivatives hΦ hs
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℕ, R ≤ Rn := ⟨_, Nat.le_ceil R⟩
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hc 0)) (by positivity)
  refine ⟨Fintype.card ι + m, fun N => ?_⟩
  obtain ⟨M, hM⟩ := (hψ N).2.exists_bound_of_continuous (hψ N).1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine .of_bound ((4 * Rn + 1 : ℝ) ^ Fintype.card ι * (C * (2 * Rn + 1) ^ m) * M) ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with a ha
  set F : Finset (ι → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(Rn * (a + N) : ℕ) : ℤ) (Rn * (a + N) : ℕ) with hF
  have hFsum : ∀ r : ℕ, 0 < r → r ≤ a + N →
      ∑' l : ι → ℤ, c l * Φ ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) =
        ∑ l ∈ F, c l * Φ ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) := by
    intro r hr hra
    refine tsum_eq_sum fun l hl => ?_
    rw [image_eq_zero_of_notMem_tsupport (f := Φ), mul_zero]
    intro hmem
    refine hl (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_))
    have h1 := (norm_le_pi_norm ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) i).trans
      ((mem_closedBall_zero_iff.1 (hR hmem)).trans hRn)
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Real.norm_natCast, Real.norm_eq_abs,
      inv_mul_le_iff₀ hr', mul_comm (r : ℝ)] at h1
    have h2 : |(l i : ℝ)| ≤ ((Rn * (a + N) : ℕ) : ℝ) := h1.trans (by
      push_cast
      gcongr
      exact_mod_cast hra)
    exact_mod_cast h2
  have hloc : Δ_[1]^[N] (fun r : ℕ => ∑' l : ι → ℤ, c l * Φ ((r : ℝ)⁻¹ • fun i => (l i : ℝ))) a =
      ∑ l ∈ F, c l * Δ_[1]^[N] (fun r : ℕ => Φ ((r : ℝ)⁻¹ • fun i => (l i : ℝ))) a := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hFsum _ (by simp; omega) (by simp at hk ⊢; omega), Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hterm : ∀ l : ι → ℤ,
      ‖Δ_[1]^[N] (fun r : ℕ => Φ ((r : ℝ)⁻¹ • fun i => (l i : ℝ))) a‖ ≤ (a : ℝ)⁻¹ ^ N * M := by
    intro l
    have := norm_fwdDiff_iter_le (a := a) (N := N) (C := (a : ℝ)⁻¹ ^ N * M)
      (g := fun j x => ((x⁻¹ ^ j : ℝ) : ℂ) * ψ j (x⁻¹ • fun i => (l i : ℝ)))
      (fun j _ x hx => hψd _ j x (by linarith [hx.1])) fun x hx => by
        rw [norm_mul, Complex.norm_real, norm_pow, norm_inv, Real.norm_eq_abs,
          abs_of_pos (by linarith [hx.1] : (0 : ℝ) < x)]
        gcongr
        · exact inv_nonneg.2 (by linarith [hx.1])
        · exact hx.1
        · exact hM _
    simpa [hψ0] using this
  have hcl : ∀ l ∈ F, ‖c l‖ ≤ C * ((2 * Rn + 1) ^ m * (a : ℝ) ^ m) := by
    intro l hl
    refine (hc l).trans ?_
    rw [← mul_pow]
    gcongr
    have hn : ‖fun i => (l i : ℝ)‖ ≤ ((Rn * (a + N) : ℕ) : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hl i)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have hN : (N : ℝ) + 1 ≤ a := by exact_mod_cast ha
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) Rn)]
  have hcard : (F.card : ℝ) ≤ ((4 * Rn + 1 : ℝ) * a) ^ Fintype.card ι := by
    rw [hF, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc, Nat.cast_pow]
    gcongr
    have e : (((Rn * (a + N) : ℕ) : ℤ) + 1 - -((Rn * (a + N) : ℕ) : ℤ)).toNat =
        2 * (Rn * (a + N)) + 1 := by omega
    rw [e]
    push_cast
    have hN : (N : ℝ) + 1 ≤ a := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) Rn)]
  rw [hloc, norm_mul, norm_pow, Complex.norm_natCast, norm_pow, Real.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul F _
    (C * ((2 * Rn + 1) ^ m * (a : ℝ) ^ m) * ((a : ℝ)⁻¹ ^ N * M)) fun l hl => ?_))
    (by positivity)).trans ?_
  · rw [norm_mul]
    gcongr
    · exact hcl l hl
    · exact hterm l
  rw [nsmul_eq_mul]
  calc (a : ℝ) ^ N * (F.card * (C * ((2 * Rn + 1) ^ m * (a : ℝ) ^ m) * ((a : ℝ)⁻¹ ^ N * M)))
      ≤ (a : ℝ) ^ N * (((4 * Rn + 1 : ℝ) * a) ^ Fintype.card ι *
        (C * ((2 * Rn + 1) ^ m * (a : ℝ) ^ m) * ((a : ℝ)⁻¹ ^ N * M))) := by gcongr
    _ = _ := by
      rw [inv_pow, mul_pow, pow_add]
      field_simp

end Canon
