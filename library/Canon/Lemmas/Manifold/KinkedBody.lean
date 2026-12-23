/-
A convex body whose boundary surface is only once differentiable.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Canon.Lemmas.Knot.Stereographic

/-!
# A body with a kink in the curvature of its boundary

Glue the half of the unit ball with `x₀ ≤ 0` to the half with `0 ≤ x₀` of the spheroid
`4 x₀² + x₁² + x₂² ≤ 1`.  The boundary of the body is a `C¹` surface and not a `C²` one, so the
body is no sublevel set of a smooth function without critical points on the boundary.

## Main statements

* `Manifold3.exists_fderiv_eq_zero_of_kinkedBody`: a smooth function one of whose sublevel sets is
  the body has a critical point at `(0, 1, 0)`.
* `Manifold3.exists_contDiff_one_kinkedBody`: a `C¹` function has the body as a sublevel set and
  vanishes only at the origin, where alone it is critical.
-/

open scoped ContDiff
open Set Filter Topology

namespace Manifold3

noncomputable section

/-- The body: half of the unit ball and half of a spheroid. -/
def kinkedBody : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + 3 * max (x 0) 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1}

/-- A function equal to a constant on an interval has derivative zero there, its ends included. -/
theorem deriv_eq_zero_of_eqOn_const {f : ℝ → ℝ} {f' a b c x : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (h : ∀ y ∈ Icc a b, f y = c) (hf : HasDerivAt f f' x) : f' = 0 :=
  (uniqueDiffOn_Icc hab x hx).eq_deriv _ hf.hasDerivWithinAt
    ((hasDerivWithinAt_const x (Icc a b) c).congr h (h x hx))

/-- A continuous function with the body as a sublevel set takes that level on the surface. -/
theorem eq_of_kinkedBody {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ} (hρ : Continuous ρ)
    (hN : kinkedBody = {x | ρ x ≤ ε}) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + 3 * max (x 0) 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : ρ x = ε := by
  refine le_antisymm (show x ∈ {x | ρ x ≤ ε} from hN ▸ hx.le) (not_lt.1 fun hlt => ?_)
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), ρ (t • x) < ε :=
    (show Continuous fun t : ℝ => ρ (t • x) by fun_prop).continuousAt.eventually_lt_const
      (by simpa using hlt)
  obtain ⟨t, ht, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have hm : t • x ∈ kinkedBody := hN ▸ show ρ (t • x) ≤ ε from ht.le
  have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one (le_of_lt ht1)
  have e : max (t * x 0) 0 = t * max (x 0) 0 := by rw [mul_max_of_nonneg _ _ ht0, mul_zero]
  simp only [kinkedBody, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, e] at hm
  have h1 : (1 : ℝ) < t := ht1
  nlinarith [mul_lt_mul'' h1 h1 zero_le_one zero_le_one]

/-- A curve of the surface of the body given by its coordinates. -/
theorem hasDerivAt_curve (a : ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (a * Real.sin s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.cos s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      ((a * Real.cos s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-Real.sin s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) s :=
  (((Real.hasDerivAt_sin s).const_mul a).smul_const _).add
    ((Real.hasDerivAt_cos s).smul_const _)

/-- The first and second order conditions at `(0, 1, 0)` along an elliptic arc on which the
function is constant. -/
theorem arc_conditions {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ε a l r : ℝ}
    (hlr : l < r) (h0 : (0 : ℝ) ∈ Icc l r)
    (h : ∀ s ∈ Icc l r, ρ ((a * Real.sin s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.cos s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = ε) :
    a * fderiv ℝ ρ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) = 0 ∧
      a * (a * fderiv ℝ (fun x => fderiv ℝ ρ x (EuclideanSpace.single 0 1))
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) -
          fderiv ℝ ρ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = 0 := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i (1 : ℝ)
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => (a * Real.sin s) • e 0 + Real.cos s • e 1
  set A : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i x => fderiv ℝ ρ x (e i)
  have hA : ∀ i, Differentiable ℝ (A i) := fun i =>
    ((hρ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).differentiable (by simp)
  have hγ : ∀ s, HasDerivAt γ ((a * Real.cos s) • e 0 + (-Real.sin s) • e 1) s :=
    hasDerivAt_curve a
  have h1 : ∀ s, HasDerivAt (fun s => ρ (γ s))
      (a * Real.cos s * A 0 (γ s) - Real.sin s * A 1 (γ s)) s := fun s => by
    refine ((hρ.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).congr_deriv ?_
    simp [map_add, map_smul, A, sub_eq_add_neg]
  have hg : ∀ s ∈ Icc l r, a * Real.cos s * A 0 (γ s) - Real.sin s * A 1 (γ s) = 0 :=
    fun s hs => deriv_eq_zero_of_eqOn_const hlr hs h (h1 s)
  have hγ0 : γ 0 = e 1 := by simp [γ]
  have h2 : HasDerivAt (fun s => a * Real.cos s * A 0 (γ s) - Real.sin s * A 1 (γ s))
      (a * (a * fderiv ℝ (A 0) (e 1) (e 0)) - A 1 (e 1)) 0 := by
    have hd : ∀ i, HasDerivAt (fun s => A i (γ s)) (fderiv ℝ (A i) (γ 0) (a • e 0)) 0 := fun i => by
      refine ((hA i (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ 0)).congr_deriv ?_
      simp
    refine ((((Real.hasDerivAt_cos 0).const_mul a).mul (hd 0)).sub
      ((Real.hasDerivAt_sin 0).mul (hd 1))).congr_deriv ?_
    simp [hγ0]
  refine ⟨?_, deriv_eq_zero_of_eqOn_const hlr h0 hg h2⟩
  have := hg 0 h0
  simpa [hγ0] using this

/-- A smooth function with the body as a sublevel set has a critical point on the surface, at
`(0, 1, 0)`. -/
theorem exists_fderiv_eq_zero_of_kinkedBody {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hN : kinkedBody = {x | ρ x ≤ ε}) :
    EuclideanSpace.single 1 1 ∈ kinkedBody ∧
      fderiv ℝ ρ (EuclideanSpace.single 1 1) = 0 := by
  refine ⟨by simp [kinkedBody], ?_⟩
  have hl := arc_conditions hρ (ε := ε) (a := 1) (l := -1) (r := 0) (by norm_num) (by norm_num)
    fun s hs => eq_of_kinkedBody hρ.continuous hN (by
      have hsin : Real.sin s ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hs.2
        (by linarith [hs.1, Real.two_le_pi])
      simp [max_eq_right hsin, Real.sin_sq_add_cos_sq])
  have hr := arc_conditions hρ (ε := ε) (a := 1 / 2) (l := 0) (r := 1) (by norm_num) (by norm_num)
    fun s hs => eq_of_kinkedBody hρ.continuous hN (by
      have hsin : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.two_le_pi])
      simp [max_eq_left (show (0 : ℝ) ≤ 2⁻¹ * Real.sin s by positivity)]
      linear_combination Real.sin_sq_add_cos_sq s)
  have hz : fderiv ℝ ρ (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 0 := by
    let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
      Real.sin s • EuclideanSpace.single 2 1 + Real.cos s • EuclideanSpace.single 1 1
    have hδ : HasDerivAt δ (EuclideanSpace.single 2 1) 0 := by
      refine (((Real.hasDerivAt_sin 0).smul_const _).add
        ((Real.hasDerivAt_cos 0).smul_const _)).congr_deriv ?_
      simp
    have h0 : δ 0 = EuclideanSpace.single 1 1 := by simp [δ]
    refine deriv_eq_zero_of_eqOn_const (f := fun s => ρ (δ s)) (a := -1) (b := 1) (c := ε)
      (x := 0) (by norm_num) (by norm_num) (fun s _ => eq_of_kinkedBody hρ.continuous hN ?_) ?_
    · simp [δ]
    · exact h0 ▸ (hρ.differentiable (by simp) (δ 0)).hasFDerivAt.comp_hasDerivAt 0 hδ
  obtain ⟨a0, a1⟩ := hl
  obtain ⟨-, b1⟩ := hr
  rw [one_mul] at a0
  have hB : fderiv ℝ ρ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = 0 := by linarith
  have hL : ((fderiv ℝ ρ (EuclideanSpace.single 1 1)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) = 0 := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_
    fin_cases i <;> simp [a0, hB, hz]
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v

/-- The square of the positive part is differentiable, with derivative twice the positive part. -/
theorem hasDerivAt_max_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [max_eq_right hy.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO
      (show (fun y : ℝ => y ^ 2) =o[𝓝 0] fun y : ℝ => y from
        Asymptotics.isLittleO_pow_id one_lt_two)
    simp only [zero_add, max_self, smul_zero, sub_zero, zero_pow two_ne_zero, Real.norm_eq_abs,
      abs_pow, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rcases le_total y 0 with h | h <;> simp [h]) 2
  · rw [max_eq_left h.le]
    refine (((hasDerivAt_id t).pow 2).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [eventually_gt_nhds h] with y hy
    simp [max_eq_left hy.le]

/-- A once differentiable function has the body as its sublevel set at `1`, vanishes only at the
origin and has no other critical point. -/
theorem exists_contDiff_one_kinkedBody : ∃ ρ : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContDiff ℝ 1 ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x = 0) ∧ kinkedBody = {x | ρ x ≤ 1} ∧
      IsCompact kinkedBody ∧ ∀ x, x ≠ 0 → fderiv ℝ ρ x ≠ 0 := by
  set ρ := fun x : EuclideanSpace ℝ (Fin 3) =>
    x 0 ^ 2 + 3 * max (x 0) 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  have hC : ContDiff ℝ 1 ρ := by
    have h1 : ContDiff ℝ 1 fun t : ℝ => max t 0 ^ 2 := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hasDerivAt_max_sq t).differentiableAt, ?_⟩
      rw [funext fun t => (hasDerivAt_max_sq t).deriv]
      fun_prop
    have hc : ∀ i : Fin 3, ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact ((((hc 0).pow 2).add (contDiff_const.mul (h1.comp (hc 0)))).add ((hc 1).pow 2)).add
      ((hc 2).pow 2)
  refine ⟨ρ, hC, fun x => by positivity, fun x => ⟨fun h => ?_, fun h => by simp [h, ρ]⟩, rfl, ?_,
    fun x hx h => ?_⟩
  · simp only [ρ] at h
    have h' := sq_nonneg (max (x 0) 0)
    have h0 : x 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]) (sq_nonneg _)
    have h1 : x 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]) (sq_nonneg _)
    have h2 : x 2 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]) (sq_nonneg _)
    ext i
    fin_cases i <;> simp_all
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
      Knot.norm_sq_eq_sum_three]
    simp only [kinkedBody, mem_ofPred_eq] at hx
    nlinarith [sq_nonneg (max (x 0) 0)]
  · have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hd : DifferentiableAt ℝ ρ x := hC.differentiable (by simp) x
    have hscale : ∀ t : ℝ, 0 ≤ t → ρ (t • x) = t ^ 2 * ρ x := fun t ht => by
      have e : max (t * x 0) 0 = t * max (x 0) 0 := by rw [mul_max_of_nonneg _ _ ht, mul_zero]
      simp [ρ, e]
      ring
    have h2 : HasDerivAt (fun t : ℝ => ρ (t • x)) (2 * ρ x) 1 := by
      refine ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (ρ x)).congr_of_eventuallyEq ?_
        ).congr_deriv (by simp)
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      simp [hscale t ht.le]
    have h3 : HasDerivAt (fun t : ℝ => ρ (t • x)) (fderiv ℝ ρ x x) 1 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (one_smul ℝ x).symm
    have h4 := h2.unique h3
    rw [h] at h4
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [← Knot.norm_sq_eq_sum_three]
      exact pow_pos (norm_pos_iff.2 hx) 2
    simp [ρ] at h4
    nlinarith [sq_nonneg (max (x 0) 0)]

end

end Manifold3
