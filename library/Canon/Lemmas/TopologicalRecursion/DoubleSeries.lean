/-
Double series from the series in one variable, and the bidifferential in an injective coordinate.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Double series

A function holomorphic in `x` on a disc whose values on the boundary circle are sums of series
`∑ g j x · y^j`, uniformly bounded, is the absolutely convergent double series of the residues
of `g j x / x^(i+1)`.

## Main results

* `TopologicalRecursion.residue_eq_circleIntegral`: a residue by a circle of fixed radius.
* `TopologicalRecursion.hasSum_residue_div_pow`: the series of a function holomorphic on a disc.
* `TopologicalRecursion.hasSum_prod_residue_div_pow`: the double series.
* `TopologicalRecursion.exists_differentiableOn_sub_sq`: the bidifferential in an injective
  coordinate minus its double pole is holomorphic in each variable.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Metric Real
open scoped Topology

variable {f : ℂ → ℂ} {R : ℝ} {x : ℂ}

/-- A residue is given by every circle inside which the pole is the only singularity. -/
theorem residue_eq_circleIntegral (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R \ {0})) :
    residue f 0 = (2 * π * Complex.I)⁻¹ * circleIntegral f 0 R := by
  refine HasCircleResidue.residue_eq ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hs : sphere (0 : ℂ) r ⊆ closedBall 0 R \ {0} := fun z hz =>
    ⟨mem_closedBall.2 (by rw [mem_sphere.1 hz]; exact hr.2.le), ne_of_mem_sphere hz hr.1.ne'⟩
  refine ⟨(hd.continuousOn.mono hs).circleIntegrable hr.1.le, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul,
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr.1 hr.2.le
      Set.countable_empty
      (hd.continuousOn.mono fun z hz => ⟨hz.1, fun e => hz.2 (e ▸ mem_ball_self hr.1)⟩)
      fun z hz => ?_]
  refine hd.differentiableAt (mem_of_superset
    ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz.1) fun w hw =>
      ⟨ball_subset_closedBall hw.1, fun e => hw.2 (e ▸ mem_closedBall_self hr.1.le)⟩)

/-- The residue of `f z / z^(i+1)` is at most the bound of `f` on a circle over the power of the
radius. -/
theorem norm_residue_div_pow_mul_le (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R \ {0})) {M : ℝ}
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (i : ℕ) :
    ‖residue (fun z => f z / z ^ (i + 1)) 0‖ * R ^ i ≤ M := by
  rw [residue_eq_circleIntegral (f := fun z => f z / z ^ (i + 1)) hR
    (hd.div (by fun_prop) fun z hz => pow_ne_zero _ hz.2), ← le_div_iff₀ (pow_pos hR i),
    ← smul_eq_mul]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le
    (C := M / R ^ (i + 1)) fun z hz => ?_).trans_eq ?_
  · rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.1 hz]
    gcongr
    exact hM z hz
  · field_simp
    ring

/-- A function holomorphic on a disc is the sum of its series. -/
theorem hasSum_residue_div_pow (hd : DifferentiableOn ℂ f (closedBall 0 R)) (hx : ‖x‖ < R) :
    HasSum (fun i : ℕ => residue (fun z => f z / z ^ (i + 1)) 0 * x ^ i) (f x) := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have h := hasSum_two_pi_I_cauchyPowerSeries_integral
    ((hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le) hx
  rw [zero_add, hd.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hx), smul_eq_mul] at h
  have h' := h.mul_left (2 * π * Complex.I)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul] at h'
  refine h'.congr_fun fun i => ?_
  rw [residue_eq_circleIntegral (f := fun z => f z / z ^ (i + 1)) hR
    ((hd.mono Set.sdiff_subset).div (by fun_prop) fun z hz => pow_ne_zero _ hz.2), mul_assoc]
  congr 1
  rw [mul_comm, ← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hR.le fun z hz => ?_
  have := ne_of_mem_sphere hz hR.ne'
  simp only [sub_zero, smul_eq_mul, div_pow, pow_succ]
  field_simp

/-- **The double series** of a function holomorphic on a disc whose values on the circle are sums
of bounded series. -/
theorem hasSum_prod_residue_div_pow {g : ℕ → ℂ → ℂ} {r ρ M : ℝ} (hρ : 0 < ρ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (closedBall 0 r \ {0}))
    (hM : ∀ j, ∀ s ∈ sphere (0 : ℂ) r, ‖g j s‖ * ρ ^ j ≤ M) {x y : ℂ} (hx : ‖x‖ < r)
    (hy : ‖y‖ < ρ) (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hs : ∀ s ∈ sphere (0 : ℂ) r, HasSum (fun j => g j s * y ^ j) (f s)) :
    HasSum (fun e : ℕ × ℕ =>
      residue (fun s => g e.2 s / s ^ (e.1 + 1)) 0 * (x ^ e.1 * y ^ e.2)) (f x) := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  set a : ℕ × ℕ → ℂ := fun e => residue (fun s => g e.2 s / s ^ (e.1 + 1)) 0 with ha
  have hd : ∀ i j, DifferentiableOn ℂ (fun s => g j s / s ^ (i + 1)) (closedBall 0 r \ {0}) :=
    fun i j => (hg j).div (by fun_prop) fun s hs => pow_ne_zero _ hs.2
  have hs0 : sphere (0 : ℂ) r ⊆ closedBall 0 r \ {0} := fun z hz =>
    ⟨sphere_subset_closedBall hz, ne_of_mem_sphere hz hr.ne'⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨s, hs⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).2 hr.le
    exact (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le 0)).trans (hM 0 s hs)
  have hbd : ∀ i j, ‖a (i, j)‖ * (r ^ i * ρ ^ j) ≤ M := fun i j => by
    have h := norm_residue_div_pow_mul_le hr (hg j)
      (M := M / ρ ^ j) (fun s hs => (le_div_iff₀ (pow_pos hρ j)).2 (hM j s hs)) i
    rwa [le_div_iff₀ (pow_pos hρ j), mul_assoc] at h
  have hsum : Summable fun e : ℕ × ℕ => a e * (x ^ e.1 * y ^ e.2) := by
    refine Summable.of_norm_bounded
      ((((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).2 hx)).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ).2 hy))
        (fun i => by positivity) fun j => by positivity)).mul_left M) fun e => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow, div_pow]
    calc ‖a e‖ * (‖x‖ ^ e.1 * ‖y‖ ^ e.2)
        = ‖a e‖ * (r ^ e.1 * ρ ^ e.2) * (‖x‖ ^ e.1 / r ^ e.1 * (‖y‖ ^ e.2 / ρ ^ e.2)) := by
          field_simp
      _ ≤ M * (‖x‖ ^ e.1 / r ^ e.1 * (‖y‖ ^ e.2 / ρ ^ e.2)) := by
          gcongr
          exact hbd e.1 e.2
  have hfib : ∀ i, HasSum (fun j => a (i, j) * (x ^ i * y ^ j))
      (residue (fun s => f s / s ^ (i + 1)) 0 * x ^ i) := by
    intro i
    have hint : ∀ j, CircleIntegrable (fun s => g j s / s ^ (i + 1) * y ^ j) 0 r := fun j =>
      ((((hd i j).mul_const (y ^ j)).continuousOn.mono hs0)).circleIntegrable hr.le
    have h : HasSum (fun j => ∮ s in C(0, r), g j s / s ^ (i + 1) * y ^ j)
        (∮ s in C(0, r), f s / s ^ (i + 1)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun j _ => r * (M / r ^ (i + 1) * (‖y‖ / ρ) ^ j))
        (fun j => (hint j).out.def'.1) (fun j => Eventually.of_forall fun θ _ => ?_)
        (Eventually.of_forall fun θ _ => (((summable_geometric_of_lt_one (by positivity)
          ((div_lt_one hρ).2 hy)).mul_left _).mul_left _))
        intervalIntegrable_const (Eventually.of_forall fun θ _ => ?_)
      · have hmem := circleMap_mem_sphere (0 : ℂ) hr.le θ
        rw [norm_smul, norm_mul, norm_div, norm_pow, norm_pow, mem_sphere_zero_iff_norm.1 hmem]
        simp only [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
          abs_of_pos hr]
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        calc ‖g j (circleMap 0 r θ)‖ / r ^ (i + 1) * ‖y‖ ^ j
            = ‖g j (circleMap 0 r θ)‖ * ρ ^ j / r ^ (i + 1) * (‖y‖ / ρ) ^ j := by
              rw [div_pow]
              field_simp
          _ ≤ M / r ^ (i + 1) * (‖y‖ / ρ) ^ j := by
              gcongr
              exact hM j _ hmem
      · refine HasSum.const_smul _ ?_
        have h := (hs _ (circleMap_mem_sphere (0 : ℂ) hr.le θ)).div_const
          (circleMap 0 r θ ^ (i + 1))
        refine h.congr_fun fun j => ?_
        ring
    have h' := (h.mul_left (2 * π * Complex.I)⁻¹).mul_right (x ^ i)
    rw [← residue_eq_circleIntegral (f := fun s => f s / s ^ (i + 1)) hr
      ((hf.mono Set.sdiff_subset).div (by fun_prop) fun s hs => pow_ne_zero _ hs.2)] at h'
    refine h'.congr_fun fun j => ?_
    simp only [ha]
    rw [residue_eq_circleIntegral (f := fun s => g j s / s ^ (i + 1)) hr (hd i j)]
    simp only [mul_comm _ (y ^ j), circleIntegral.integral_const_mul]
    ring
  obtain ⟨v, hv⟩ := hsum
  rwa [(hv.prod_fiberwise hfib).unique (hasSum_residue_div_pow hf hx)] at hv

/-- **The bidifferential in an injective coordinate** minus its double pole is holomorphic in
each variable. -/
theorem exists_differentiableOn_sub_sq {S : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hS : DifferentiableOn ℂ S U) (hinj : Set.InjOn S U) {y : ℂ} (hy : y ∈ U)
    (hy1 : deriv S y ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ x ∈ U, x ≠ y →
      G x = deriv S x * deriv S y / (S x - S y) ^ 2 - 1 / (x - y) ^ 2 := by
  have hn : U ∈ 𝓝 y := hU.mem_nhds hy
  set q := dslope S y with hq
  have hqd : DifferentiableOn ℂ q U := (Complex.differentiableOn_dslope hn).2 hS
  have hmul : ∀ x, S x - S y = (x - y) * q x := fun x => (sub_smul_dslope S y x).symm
  have hq0 : ∀ x ∈ U, q x ≠ 0 := fun x hx => by
    rcases eq_or_ne x y with rfl | hne
    · rwa [hq, dslope_same]
    · refine fun e => hne (hinj hx hy ?_)
      rw [← sub_eq_zero, hmul, e, mul_zero]
  have hS' : DifferentiableOn ℂ (deriv S) U := (hS.analyticOnNhd hU).deriv.differentiableOn
  set N : ℂ → ℂ := fun x => deriv S x * deriv S y - q x ^ 2 with hN
  have hNd : DifferentiableOn ℂ N U := (hS'.mul_const _).sub (hqd.pow 2)
  have hqy : q y = deriv S y := by rw [hq, dslope_same]
  have hN0 : N y = 0 := by simp [hN, hqy, sq]
  have hN1 : deriv N y = 0 := by
    have he : deriv S =ᶠ[𝓝 y] fun x => q x + (x - y) * deriv q x := by
      filter_upwards [hn] with x hx
      have h := (((hasDerivAt_id' x).sub_const y).fun_mul
        (hqd.differentiableAt (hU.mem_nhds hx)).hasDerivAt).const_add (S y)
      rw [one_mul] at h
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).deriv
      linear_combination hmul z
    have hq' : DifferentiableAt ℂ q y := hqd.differentiableAt hn
    have hq'' : DifferentiableAt ℂ (deriv q) y :=
      ((hqd.analyticOnNhd hU).deriv y hy).differentiableAt
    have h2 : deriv (deriv S) y = deriv q y + deriv q y := by
      rw [he.deriv_eq, (hq'.hasDerivAt.fun_add
        (((hasDerivAt_id' y).sub_const y).fun_mul hq''.hasDerivAt)).deriv]
      ring
    rw [hN, ((((hS'.differentiableAt hn).hasDerivAt).mul_const _).fun_sub
      (hq'.hasDerivAt.fun_pow 2)).deriv, h2, hqy]
    push_cast
    ring
  refine ⟨fun x => dslope (dslope N y) y x / q x ^ 2,
    ((Complex.differentiableOn_dslope hn).2 ((Complex.differentiableOn_dslope hn).2 hNd)).div
      (hqd.pow 2) fun x hx => pow_ne_zero 2 (hq0 x hx), fun x hx hne => ?_⟩
  have e1 := sub_smul_dslope N y x
  have e2 := sub_smul_dslope (dslope N y) y x
  rw [dslope_same, hN1, sub_zero] at e2
  rw [hN0, sub_zero, ← e2, smul_eq_mul, smul_eq_mul] at e1
  have := sub_ne_zero.2 hne
  have := hq0 x hx
  simp only [hN] at e1
  rw [hmul]
  field_simp
  linear_combination e1

end TopologicalRecursion
