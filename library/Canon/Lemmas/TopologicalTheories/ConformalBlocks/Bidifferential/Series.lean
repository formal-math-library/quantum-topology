/-
Derivatives and series of holomorphic functions of two variables.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalRecursion.DoubleSeries
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Functions of two variables near the origin

A holomorphic function of two variables is a double series near the origin.  Its derivatives in the
second variable are the series of the columns, its values on the diagonal the series of the sums
along antidiagonals.

## Main results

* `FarTopology.ConformalBlocks.exists_doubleSeries`: the double series and its columns.
* `FarTopology.ConformalBlocks.hasSum_diagonal`: the series on the diagonal.
* `FarTopology.ConformalBlocks.integral_iteratedDeriv_eq_zero`: if the integrals of a family over a
  parameter vanish, then so do those of the derivatives.
-/

open Filter Metric Set MeasureTheory
open scoped Topology Real

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The derivatives in the second variable of a function of two variables are analytic in the
first. -/
theorem analyticAt_iteratedDeriv_snd {f : ℂ × ℂ → ℂ} {a b : ℂ} (hf : AnalyticAt ℂ f (a, b))
    (m : ℕ) : AnalyticAt ℂ (fun z => iteratedDeriv m (fun w => f (z, w)) b) a := by
  induction m generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  | succ m ih =>
    have h1 : AnalyticAt ℂ (fun p => fderiv ℂ f p (0, 1)) (a, b) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp hf.fderiv
    refine (ih h1).congr ?_
    have h2 := hf.eventually_analyticAt
    rw [nhds_prod_eq] at h2
    filter_upwards [h2.curry] with z hz
    rw [iteratedDeriv_succ']
    refine EventuallyEq.iteratedDeriv_eq m ?_
    filter_upwards [hz] with w hw
    exact (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_const w z).prodMk (hasDerivAt_id w))).deriv.symm

/-- The derivatives of `1 / (z - w)²` in `w`. -/
theorem iteratedDeriv_one_div_sub_sq {z : ℂ} (m : ℕ) {w : ℂ} (hw : w ≠ z) :
    iteratedDeriv m (fun w => 1 / (z - w) ^ 2) w = (m + 1).factorial / (z - w) ^ (m + 2) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv m (fun w => 1 / (z - w) ^ 2) =ᶠ[𝓝 w]
        fun w => ((m + 1).factorial : ℂ) / (z - w) ^ (m + 2) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu using ih hu
    have h2 : z - w ≠ 0 := sub_ne_zero.2 hw.symm
    have h3 := ((((hasDerivAt_id w).const_sub z).fun_pow (m + 2)).fun_inv
      (pow_ne_zero _ h2)).const_mul ((m + 1).factorial : ℂ)
    rw [h1.deriv_eq]
    simp only [id, div_eq_mul_inv] at h3 ⊢
    rw [h3.deriv, Nat.factorial_succ (m + 1)]
    push_cast
    field_simp
    ring

/-- **The double series** of a function holomorphic near the origin, and the series of its
derivatives in the second variable. -/
theorem exists_doubleSeries {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (0, 0)) :
    ∃ r > 0, ∃ a : ℕ × ℕ → ℂ,
      (∀ z w, ‖z‖ < r → ‖w‖ < r →
        HasSum (fun e : ℕ × ℕ => a e * (z ^ e.1 * w ^ e.2)) (H (z, w))) ∧
      ∀ m z, ‖z‖ < r → HasSum (fun i => a (i, m) * z ^ i)
        (iteratedDeriv m (fun w => H (z, w)) 0 / m.factorial) := by
  obtain ⟨R, hR, hHR⟩ := Metric.eventually_nhds_iff_ball.1 hH.eventually_analyticAt
  obtain ⟨ρ, hρ, hρR⟩ := exists_between hR
  have hK : ∀ z ∈ closedBall (0 : ℂ) ρ, ∀ w ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ H (z, w) :=
    fun z hz w hw => hHR _ (by
      rw [mem_ball, Prod.dist_eq]
      exact (max_le (mem_closedBall.1 hz) (mem_closedBall.1 hw)).trans_lt hρR)
  have hsnd : ∀ z ∈ closedBall (0 : ℂ) ρ, DifferentiableOn ℂ (fun w => H (z, w)) (closedBall 0 ρ) :=
    fun z hz w hw => ((hK z hz w hw).differentiableAt.comp w
      ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall (0 : ℂ) ρ)
    ).exists_bound_of_continuousOn (f := H) fun p hp =>
      (hK p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ → ℂ, ∀ j s,
      g j s = iteratedDeriv j (fun w => H (s, w)) 0 / j.factorial := ⟨_, fun _ _ => rfl⟩
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  have hgd : ∀ j, DifferentiableOn ℂ (g j) (closedBall 0 ρ) := fun j s hs => by
    rw [funext (hg j)]
    exact ((analyticAt_iteratedDeriv_snd (hK s hs 0 h0) j).differentiableAt.div_const
      _).differentiableWithinAt
  obtain ⟨a, ha⟩ : ∃ a : ℕ × ℕ → ℂ, ∀ i j,
      a (i, j) = TopologicalRecursion.residue (fun s => g j s / s ^ (i + 1)) 0 :=
    ⟨fun e => TopologicalRecursion.residue (fun s => g e.2 s / s ^ (e.1 + 1)) 0, fun _ _ => rfl⟩
  refine ⟨ρ, hρ, a, fun z w hz hw => ?_, fun m z hz => ?_⟩
  · refine (TopologicalRecursion.hasSum_prod_residue_div_pow (f := fun z => H (z, w)) (M := M) hρ
      (fun j => (hgd j).mono sdiff_subset) (fun j s hs => ?_) hz hw (fun s hs => ?_)
      fun s hs => ?_).congr_fun fun e => by rw [← ha]
    · have hs' := sphere_subset_closedBall hs
      have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ
        ((hsnd s hs').diffContOnCl_ball subset_rfl)
        fun u hu => hM (s, u) ⟨hs', sphere_subset_closedBall hu⟩
      rw [le_div_iff₀ (by positivity)] at h
      rw [hg, norm_div, Complex.norm_natCast, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    · exact ((hK s hs w (mem_closedBall_zero_iff.2 hw.le)).differentiableAt.comp s
        (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt
    · have h := Complex.hasSum_taylorSeries_on_ball
        ((hsnd s (sphere_subset_closedBall hs)).mono ball_subset_closedBall)
        (mem_ball_zero_iff.2 hw)
      refine h.congr_fun fun j => ?_
      simp only [hg, sub_zero, smul_eq_mul]
      ring
  · rw [← hg]
    exact (TopologicalRecursion.hasSum_residue_div_pow (hgd m) hz).congr_fun fun i => by rw [← ha]

/-- The series of a function of two variables on the diagonal. -/
theorem hasSum_diagonal {a : ℕ × ℕ → ℂ} {z v : ℂ}
    (h : HasSum (fun e : ℕ × ℕ => a e * (z ^ e.1 * z ^ e.2)) v) :
    HasSum (fun k : ℕ => (∑ m ∈ Finset.range (k + 1), a (k - m, m)) * z ^ k) v := by
  refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma fun k =>
    hasSum_fintype _).congr_fun fun k => ?_
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk fun e => a (e.2, e.1), Finset.sum_mul,
    ← Finset.Nat.sum_antidiagonal_swap, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 e.2
  simp [← pow_add, this]

/-- A convergent power series is the Laurent expansion of its sum. -/
theorem isExpansionAtZero_mk {b : ℕ → ℂ} {F : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasSum (fun n => b n * z ^ n) (F z)) :
    LaurentSeries.IsExpansionAtZero (PowerSeries.mk b : PowerSeries ℂ) F := by
  filter_upwards [h] with z hz
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff fun n hn => ?_).mp
    (hz.congr_fun fun n => ?_)
  · rw [PowerSeries.coeff_coe, if_pos (lt_of_not_ge fun h => hn ⟨n.toNat, Int.toNat_of_nonneg h⟩),
      zero_mul]
  · simp [PowerSeries.coeff_coe]

/-- If the integrals over a parameter vanish, so do those of the derivatives. -/
theorem integral_iteratedDeriv_eq_zero {Φ : ℝ → ℂ → ℂ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hd : ∀ t ∈ uIcc (0 : ℝ) 1, DiffContOnCl ℂ (Φ t) (ball 0 r))
    (hc : ContinuousOn (Function.uncurry Φ) (uIcc 0 1 ×ˢ sphere 0 r))
    (h0 : ∀ w ∈ sphere (0 : ℂ) r, ∫ t in (0 : ℝ)..1, Φ t w = 0) :
    ∫ t in (0 : ℝ)..1, iteratedDeriv m (Φ t) 0 = 0 := by
  have hne : (2 * π * Complex.I / m.factorial : ℂ) ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine (mul_eq_zero.1 ?_).resolve_left hne
  rw [← intervalIntegral.integral_const_mul]
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, (2 * π * Complex.I / m.factorial : ℂ) * iteratedDeriv m (Φ t) 0 =
      ∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 r) θ *
        (1 / (circleMap 0 r θ - 0) ^ (m + 1) * Φ t (circleMap 0 r θ)) := fun t ht =>
    ((hd t ht).circleIntegral_one_div_sub_center_pow_smul hr m).symm
  rw [intervalIntegral.integral_congr h1, intervalIntegral_intervalIntegral_swap]
  · refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
    simp only [intervalIntegral.integral_const_mul, h0 _ (circleMap_mem_sphere 0 hr.le θ), mul_zero]
  · have hcm : Continuous fun p : ℝ × ℝ => circleMap (0 : ℂ) r p.2 :=
      (continuous_circleMap 0 r).comp continuous_snd
    have hcd : Continuous fun p : ℝ × ℝ => deriv (circleMap (0 : ℂ) r) p.2 := by
      simp only [deriv_circleMap]
      exact hcm.mul continuous_const
    refine (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc) ?_).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    refine hcd.continuousOn.mul (ContinuousOn.mul (Continuous.continuousOn ?_) ?_)
    · refine continuous_const.div ((hcm.sub continuous_const).pow _) fun p => pow_ne_zero _ ?_
      rw [sub_zero]
      exact circleMap_ne_center hr.ne'
    · exact hc.comp (continuous_fst.prodMk hcm).continuousOn fun p hp =>
        ⟨hp.1, circleMap_mem_sphere 0 hr.le _⟩

end FarTopology.ConformalBlocks
