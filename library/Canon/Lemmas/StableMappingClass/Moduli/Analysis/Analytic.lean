/-
Complex differentiable maps of several variables are analytic.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Analyticity of holomorphic maps of several variables

By the Cauchy estimate on `k` nested balls the `k`-th derivative of a map bounded by `M` on a
ball of radius `r` has norm at most `(k / r) ^ k M` at the centre, so the Taylor series has
positive radius; on each line through the centre it is the Taylor series of one variable, so it
converges to the map.

## Main results

* `StableMappingClass.Moduli.norm_iteratedFDeriv_le`
* `StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn`
* `StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff ENNReal NNReal Nat

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [FiniteDimensional ℂ E] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {f : E → F} {U : Set E}

/-- **The Cauchy estimate** for all derivatives. -/
theorem norm_iteratedFDeriv_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {x : E} {r M : ℝ}
    (hr : 0 < r) (hxU : closedBall x r ⊆ U) (hM : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ ((k : ℝ) / r) ^ k * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  have hsm := contDiffOn_of_differentiableOn hU hf
  suffices ∀ j ≤ k, ∀ y ∈ closedBall x (r - j * (r / k)),
      ‖iteratedFDeriv ℂ j f y‖ ≤ ((k : ℝ) / r) ^ j * M by
    refine this k le_rfl x (mem_closedBall_self ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hr.le
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk), sub_self]
  intro j hj
  induction j with
  | zero =>
    intro y hy
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact hM y (by simpa using hy)
  | succ j ih =>
    intro y hy
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hstep : 0 < r / k := by positivity
    have hsub : closedBall y (r / k) ⊆ closedBall x (r - j * (r / k)) := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hy
      push_cast at hy
      linarith
    have hU' : ∀ w ∈ closedBall y (r / k), w ∈ U := fun w hw => hxU
      (closedBall_subset_closedBall (sub_le_self _ (by positivity)) (hsub hw))
    rw [← norm_fderiv_iteratedFDeriv, pow_succ]
    refine (norm_fderiv_le_of_norm_le hstep (by positivity) (fun w hw => ?_)
      fun w hw => ih (by omega) w (hsub hw)).trans_eq (by field_simp)
    have hd := (hsm.differentiableOn_iteratedFDerivWithin (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j) hU.uniqueDiffOn).congr
      fun v hv => ((iteratedFDerivWithin_of_isOpen j hU) hv).symm
    exact (hd w (hU' w hw)).differentiableAt (hU.mem_nhds (hU' w hw))

/-- **A complex differentiable map of several variables is analytic.** -/
theorem analyticOnNhd_of_differentiableOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hrU)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  let p : FormalMultilinearSeries ℂ E F := fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f x
  set ρ : ℝ := r / Real.exp 1
  have hρ : 0 < ρ := by positivity
  have hp : ∀ k, ‖p k‖ * ρ ^ k ≤ M := fun k => by
    have hexp := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rw [← Real.exp_one_pow, div_le_iff₀ (by positivity)] at hexp
    have he : (0 : ℝ) < Real.exp 1 ^ k := by positivity
    calc ‖p k‖ * ρ ^ k ≤ ((k ! : ℝ)⁻¹ * (((k : ℝ) / r) ^ k * M)) * ρ ^ k := by
          gcongr
          rw [norm_smul, norm_inv, Complex.norm_natCast]
          gcongr
          exact norm_iteratedFDeriv_le hU hf hr hrU hM k
      _ = (k : ℝ) ^ k / (Real.exp 1 ^ k * k !) * M := by
          simp only [ρ, div_pow]
          field_simp
      _ ≤ 1 * M := by
          gcongr
          rw [div_le_one (by positivity)]
          exact hexp
      _ = M := one_mul M
  set δ : ℝ := min ρ (r / 3)
  have hδ : 0 < δ := lt_min hρ (by linarith)
  refine ⟨p, ENNReal.ofReal δ, ?_, ENNReal.ofReal_pos.2 hδ, fun {y} hy => ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    exact p.le_radius_of_bound M (r := ρ.toNNReal) fun k => by
      rw [Real.coe_toNNReal _ hρ.le]; exact hp k
  rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
  let l : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ y
  have hl : ∀ t ∈ ball (0 : ℂ) 2, x + l t ∈ U := fun t ht => hrU (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    rw [mem_ball_zero_iff] at ht
    simp only [l, ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
    nlinarith [norm_nonneg y, min_le_right ρ (r / 3), norm_nonneg t])
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (x + l t)) (ball 0 2) :=
    hf.comp (by fun_prop) hl
  have h := Complex.hasSum_taylorSeries_on_ball hd (z := 1) (by simp)
  simp only [sub_zero, one_pow, one_smul] at h
  rw [show l 1 = y by simp [l]] at h
  refine h.congr_fun fun k => ?_
  have hV : IsOpen ((fun w : E => x + w) ⁻¹' U) := hU.preimage (by fun_prop)
  have hsm : ContDiffOn ℂ k (fun w => f (x + w)) ((fun w : E => x + w) ⁻¹' U) :=
    ((contDiffOn_of_differentiableOn hU hf).of_le (by exact_mod_cast le_top)).comp
      ((contDiff_const.add contDiff_id).contDiffOn) fun _ hw => hw
  have hlV : IsOpen (l ⁻¹' ((fun w : E => x + w) ⁻¹' U)) := hV.preimage l.continuous
  have h0 : l 0 ∈ (fun w : E => x + w) ⁻¹' U := by simpa using hx
  have hcomp := l.iteratedFDerivWithin_comp_right hsm hV.uniqueDiffOn hlV.uniqueDiffOn h0
    (le_refl (k : WithTop ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen k hlV (show (0 : ℂ) ∈ _ from h0),
    iteratedFDerivWithin_of_isOpen k hV h0, iteratedFDeriv_comp_add_left, map_zero, add_zero]
    at hcomp
  show (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f x (fun _ => y) = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    show (fun t => f (x + l t)) = (fun w => f (x + w)) ∘ l from rfl, hcomp]
  simp [l]

/-- A complex differentiable map is analytic as a map of class `ω`. -/
theorem contDiffOn_omega_of_differentiableOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ω f U :=
  (analyticOnNhd_of_differentiableOn hU hf).analyticOn.contDiffOn hU.uniqueDiffOn

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ω Y]

/-- A complex differentiable map between complex manifolds is analytic. -/
theorem contMDiffOn_omega_of_mdifferentiableOn {g : X → Y} {V : Set X} (hV : IsOpen V)
    (hg : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) g V) : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω g V := by
  refine contMDiffOn_iff.2 ⟨hg.continuousOn, fun x y => ?_⟩
  obtain ⟨-, hd⟩ := mdifferentiableOn_iff.1 hg
  exact contDiffOn_omega_of_differentiableOn
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hg.continuousOn.isOpen_inter_preimage hV (isOpen_extChartAt_source y))) (hd x y)

end StableMappingClass.Moduli
