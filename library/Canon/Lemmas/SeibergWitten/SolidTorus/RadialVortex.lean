/-
The radial vortex equation on a plane with a rotationally symmetric metric.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Radial vortices

With `σ = |z|²` and the metric `q σ |dz|²` a radial vortex of degree `k` has squared norm
`σ ^ k * exp (v σ)`, normalised to one at infinity, and `σ v' = w`, `w' = q (σ ^ k exp v - 1)`.
If `q` is bounded and has infinite integral there is exactly one for every `k`.

The existence is a shooting argument in `c = v 0`: for the nonlinearity cut off at one the
solutions exist for all `c`, the squared norm exceeds one for large `c`, `k + w` becomes negative
for very negative `c`, both are open conditions and exclude each other.

## Main definitions

* `SeibergWitten.SolidTorus.IsRadialVortex q k v w`: a radial vortex.

## Main results

* `SeibergWitten.SolidTorus.IsRadialVortex.eq`: uniqueness.
* `SeibergWitten.SolidTorus.exists_isRadialVortex`: existence.
-/

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {k : ℕ}

/-- A radial vortex of degree `k`: `σ v' = w` and `w' = q (σ ^ k exp v - 1)` for `σ > 0`, with
`w → 0` at zero and `σ ^ k exp v → 1` at infinity. -/
structure IsRadialVortex (q : ℝ → ℝ) (k : ℕ) (v w : ℝ → ℝ) : Prop where
  continuousWithinAt : ContinuousWithinAt v (Ici 0) 0
  hasDerivAt : ∀ σ, 0 < σ → HasDerivAt v (w σ / σ) σ
  hasDerivAt_flux : ∀ σ, 0 < σ → HasDerivAt w (q σ * (σ ^ k * Real.exp (v σ) - 1)) σ
  tendsto_zero : Tendsto w (𝓝[>] 0) (𝓝 0)
  tendsto_one : Tendsto (fun σ => σ ^ k * Real.exp (v σ)) atTop (𝓝 1)

/-- **Uniqueness of radial vortices.** -/
theorem IsRadialVortex.eq (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) {v w v' w' : ℝ → ℝ}
    (h : IsRadialVortex q k v w) (h' : IsRadialVortex q k v' w') {σ : ℝ} (hσ : 0 ≤ σ) :
    v σ = v' σ := by
  set D := fun σ => v σ - v' σ with hD
  set W := fun σ => w σ - w' σ with hW
  have hDc : ContinuousWithinAt D (Ici 0) 0 := h.continuousWithinAt.sub h'.continuousWithinAt
  have hDd : ∀ t, 0 < t → HasDerivAt D (W t / t) t := fun t ht =>
    ((h.hasDerivAt t ht).sub (h'.hasDerivAt t ht)).congr_deriv (sub_div _ _ _).symm
  have hWd : ∀ t, 0 < t →
      HasDerivAt W (q t * t ^ k * (Real.exp (v t) - Real.exp (v' t))) t := fun t ht =>
    ((h.hasDerivAt_flux t ht).sub (h'.hasDerivAt_flux t ht)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun t => D t * W t) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun t ht => ((hDd t ht).mul (hWd t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hDd t (interior_subset ht)).mul (hWd t (interior_subset ht))).hasDerivWithinAt)
      fun t ht => ?_
    have ht : 0 < t := interior_subset (s := Ioi (0 : ℝ)) ht
    refine add_nonneg ?_ ?_
    · rw [div_mul_eq_mul_div]
      exact div_nonneg (mul_self_nonneg _) ht.le
    · have hmul : 0 ≤ D t * (Real.exp (v t) - Real.exp (v' t)) := by
        rcases le_total (v t) (v' t) with hle | hle
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
            (sub_nonpos.2 (Real.exp_le_exp.2 hle))
        · exact mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (Real.exp_le_exp.2 hle))
      have := mul_nonneg (mul_nonneg (hq t ht.le) (pow_nonneg ht.le k)) hmul
      linarith
  have hlim : Tendsto (fun t => D t * W t) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hDc.mono Ioi_subset_Ici_self).tendsto.mul (h.tendsto_zero.sub h'.tendsto_zero)
    simpa using h1
  have hnn : ∀ t, 0 < t → 0 ≤ D t * W t := fun t ht =>
    le_of_tendsto hlim <| by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs using hmono hs.1 ht hs.2.le
  have hsq : MonotoneOn (fun t => D t * D t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * (D t * W t) / t)
      (convex_Ici 0) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht
      · exact hDc.mul hDc
      · exact ((hDd t ht).mul (hDd t ht)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      exact (((hDd t ht).mul (hDd t ht)).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact div_nonneg (mul_nonneg zero_le_two (hnn t ht)) (le_of_lt ht)
  have hinf : Tendsto (fun t => D t * D t) atTop (𝓝 0) := by
    have h1 : Tendsto D atTop (𝓝 0) := by
      have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h.tendsto_one).sub
        ((Real.continuousAt_log one_ne_zero).tendsto.comp h'.tendsto_one)
      rw [sub_self] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have hp : t ^ k ≠ 0 := (pow_pos ht k).ne'
      simp [Real.log_mul hp (Real.exp_pos _).ne', hD]
    simpa using h1.mul h1
  have h0 : D σ * D σ ≤ 0 :=
    ge_of_tendsto hinf <| by
      filter_upwards [eventually_ge_atTop σ] with t ht using hsq hσ (hσ.trans ht) ht
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h0 (mul_self_nonneg _)))

/-- The cut-off nonlinearity. -/
def cutSource (q : ℝ → ℝ) (k : ℕ) (τ v : ℝ) : ℝ :=
  q (max τ 0) * (min (max τ 0 ^ k * Real.exp v) 1 - 1)

theorem continuous_cutSource (hqc : ContinuousOn q (Ici 0)) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun τ => cutSource q k τ (f τ) :=
  (hqc.comp_continuous (continuous_id.max continuous_const)
    fun x => mem_Ici.2 (le_max_right x 0)).mul
    (((((continuous_id.max continuous_const).pow k).mul (Real.continuous_exp.comp hf)).min
      continuous_const).sub continuous_const)

theorem cutSource_mem (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L) (τ v : ℝ) :
    -L ≤ cutSource q k τ v ∧ cutSource q k τ v ≤ 0 := by
  unfold cutSource
  set A := min (max τ 0 ^ k * Real.exp v) 1
  have h0 : 0 ≤ A := le_min (by positivity) zero_le_one
  have h1 : A ≤ 1 := min_le_right _ _
  have h2 := hq _ (le_max_right τ 0)
  have h3 := hL _ (le_max_right τ 0)
  constructor <;> nlinarith

/-- The cut-off exponential is one-Lipschitz. -/
theorem abs_min_mul_exp_sub_le {A : ℝ} (hA : 0 ≤ A) (x y : ℝ) :
    |min (A * Real.exp x) 1 - min (A * Real.exp y) 1| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  have hle : A * Real.exp x ≤ A * Real.exp y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxy) hA
  rw [abs_of_nonpos (sub_nonpos.2 (min_le_min hle le_rfl)), abs_of_nonpos (sub_nonpos.2 hxy)]
  rcases le_total 1 (A * Real.exp x) with h | h
  · rw [min_eq_right h, min_eq_right (h.trans hle)]
    linarith
  rw [min_eq_left h, neg_sub, neg_sub]
  have h2 : 1 + (x - y) ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
  have h3 : A * Real.exp x = A * Real.exp y * Real.exp (x - y) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rcases le_total 1 (A * Real.exp y) with h' | h'
  · rw [min_eq_right h']
    nlinarith [Real.exp_pos (x - y)]
  · rw [min_eq_left h']
    nlinarith [mul_nonneg hA (Real.exp_pos y).le]

theorem abs_cutSource_sub_le (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ) {L : ℝ} (hL : ∀ σ, 0 ≤ σ → q σ ≤ L)
    (τ x y : ℝ) : |cutSource q k τ x - cutSource q k τ y| ≤ L * |x - y| := by
  rw [cutSource, cutSource, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg (hq _ (le_max_right τ 0))]
  exact mul_le_mul (hL _ (le_max_right τ 0))
    (abs_min_mul_exp_sub_le (pow_nonneg (le_max_right _ _) k) x y) (abs_nonneg _)
    ((hq _ le_rfl).trans (hL _ le_rfl))

/-- The mean of a function over the segment from zero. -/
def segmentMean (f : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, f (s * τ)

theorem continuous_segmentMean {f : ℝ → ℝ} (hf : Continuous f) : Continuous (segmentMean f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun τ s => f (s * τ)) (by fun_prop) 0 1

theorem segmentMean_eq {f : ℝ → ℝ} {τ : ℝ} (hτ : τ ≠ 0) :
    segmentMean f τ = (∫ x in (0 : ℝ)..τ, f x) / τ := by
  rw [segmentMean, intervalIntegral.integral_comp_mul_right _ hτ, zero_mul, one_mul, smul_eq_mul,
    inv_mul_eq_div]

variable {L : ℝ}

/-- **The initial value problem** for the cut-off equation, with its dependence on the initial
value. -/
theorem exists_cutSolution (hqc : ContinuousOn q (Ici 0)) (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ)
    (hL : ∀ σ, 0 ≤ σ → q σ ≤ L) (k : ℕ) :
    ∃ V : ℝ → ℝ → ℝ, (∀ c, Continuous (V c)) ∧ (∀ c, V c 0 = c) ∧
      (∀ c σ, 0 ≤ σ → V c σ = c + ∫ τ in (0 : ℝ)..σ,
        segmentMean (fun x => cutSource q k x (V c x)) τ) ∧
      ∀ c c' σ, 0 ≤ σ → |V c σ - V c' σ| ≤ 2 * |c - c'| * Real.exp ((2 * L + 1) * σ) := by
  have hL0 : 0 ≤ L := (hq 0 le_rfl).trans (hL 0 le_rfl)
  set K := 2 * L + 1 with hK
  have hK0 : 0 < K := by linarith
  set pos : ℝ → ℝ := fun σ => max σ 0 with hpos
  have hp0 : ∀ σ, 0 ≤ pos σ := fun σ => le_max_right _ _
  have hpc : Continuous pos := continuous_id.max continuous_const
  -- the values of a weighted function, and its integral
  set val : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun z τ => Real.exp (K * pos τ) * z τ with hval
  have hvc : ∀ z, Continuous (val z) := fun z =>
    (Real.continuous_exp.comp (continuous_const.mul hpc)).mul z.continuous
  set g : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun z => segmentMean fun x => cutSource q k x (val z x) with hg
  have hgc : ∀ z, Continuous (g z) := fun z =>
    continuous_segmentMean (continuous_cutSource hqc (hvc z))
  set J : (ℝ →ᵇ ℝ) → ℝ → ℝ := fun z σ => ∫ τ in (0 : ℝ)..pos σ, g z τ with hJ
  have hJc : ∀ z, Continuous (J z) := fun z =>
    (intervalIntegral.continuous_primitive (fun a b => (hgc z).intervalIntegrable a b) 0).comp hpc
  have hgb : ∀ z τ, |g z τ| ≤ L := fun z τ => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s => cutSource q k (s * τ) (val z (s * τ))) (C := L) fun s _ => by
        have := cutSource_mem (k := k) hq hL (s * τ) (val z (s * τ))
        exact abs_le.2 ⟨this.1, by linarith⟩
    simpa [g, segmentMean] using h
  have hweight : ∀ σ, 0 ≤ σ → σ ≤ Real.exp (K * σ) / K := fun σ hσ => by
    rw [le_div_iff₀ hK0]
    linarith [Real.add_one_le_exp (K * σ)]
  have hbound : ∀ c z σ, |Real.exp (-(K * pos σ)) * (c + J z σ)| ≤ |c| + L / K := fun c z σ => by
    have h1 : |J z σ| ≤ L * pos σ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := pos σ)
        (f := g z) (C := L) fun τ _ => hgb z τ
      simpa [J, abs_of_nonneg (hp0 σ)] using h
    have h2 : Real.exp (-(K * pos σ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hp0 σ])
    have h3 : Real.exp (-(K * pos σ)) * pos σ ≤ 1 / K := by
      have := mul_le_mul_of_nonneg_left (hweight _ (hp0 σ)) (Real.exp_pos (-(K * pos σ))).le
      rwa [← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(K * pos σ)) * |c + J z σ| ≤ Real.exp (-(K * pos σ)) * (|c| + L * pos σ) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (Real.exp_pos _).le
      _ ≤ |c| + L * (1 / K) := by
          nlinarith [abs_nonneg c, mul_le_mul_of_nonneg_left h3 hL0]
      _ = |c| + L / K := by ring
  let N : ℝ → (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun c z => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun σ => Real.exp (-(K * pos σ)) * (c + J z σ))
    ((Real.continuous_exp.comp (continuous_const.mul hpc).neg).mul
      (continuous_const.add (hJc z))) _ (hbound c z)
  have hN : ∀ c z σ, N c z σ = Real.exp (-(K * pos σ)) * (c + J z σ) := fun _ _ _ => rfl
  have hdiff : ∀ c c' z z', dist (N c z) (N c' z') ≤ |c - c'| + 1 / 2 * dist z z' :=
      fun c c' z z' => by
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro σ
    have hstep : ∀ τ ∈ Icc 0 (pos σ),
        ‖g z τ - g z' τ‖ ≤ L * dist z z' * Real.exp (K * τ) := fun τ hτ => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s => cutSource q k (s * τ) (val z (s * τ)) -
          cutSource q k (s * τ) (val z' (s * τ)))
        (C := L * dist z z' * Real.exp (K * τ)) fun s hs => by
          rw [uIoc_of_le zero_le_one] at hs
          refine (abs_cutSource_sub_le hq hL _ _ _).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hL0
          simp only [val]
          rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le dist_nonneg
          · rw [← Real.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist _
          · refine mul_le_mul_of_nonneg_left (max_le ?_ hτ.1) hK0.le
            nlinarith [hs.1, hs.2, hτ.1]
      simp only [sub_zero, abs_one, mul_one] at h
      have hi : ∀ y : ℝ →ᵇ ℝ, IntervalIntegrable
          (fun s => cutSource q k (s * τ) (val y (s * τ))) volume 0 1 := fun y =>
        ((continuous_cutSource hqc (hvc y)).comp (by fun_prop)).intervalIntegrable _ _
      rwa [intervalIntegral.integral_sub (hi z) (hi z')] at h
    have h1 : |J z σ - J z' σ| ≤ L * dist z z' * (Real.exp (K * pos σ) / K) := by
      rw [← Real.norm_eq_abs]
      simp only [J]
      rw [← intervalIntegral.integral_sub ((hgc z).intervalIntegrable _ _)
        ((hgc z').intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le (hp0 σ)
        (ae_of_all _ fun τ hτ => hstep τ ⟨hτ.1.le, hτ.2⟩)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hK0.ne', integral_exp,
        mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL0 dist_nonneg)
      exact (div_le_div_iff_of_pos_right hK0).2 (by linarith)
    rw [Real.dist_eq, hN, hN, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(K * pos σ)) * |c + J z σ - (c' + J z' σ)|
        ≤ Real.exp (-(K * pos σ)) *
          (|c - c'| + L * dist z z' * (Real.exp (K * pos σ) / K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [add_sub_add_comm]
          exact (abs_add_le _ _).trans (add_le_add le_rfl h1)
      _ = Real.exp (-(K * pos σ)) * |c - c'| + L / K * dist z z' := by
          rw [Real.exp_neg]
          field_simp
      _ ≤ |c - c'| + 1 / 2 * dist z z' := by
          refine add_le_add (mul_le_of_le_one_left (abs_nonneg _)
            (Real.exp_le_one_iff.2 (by nlinarith [hp0 σ])))
            (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
          rw [div_le_iff₀ hK0]
          linarith
  have hcontr : ∀ c, ContractingWith (1 / 2) (N c) := fun c =>
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => by simpa using hdiff c c z z'⟩
  let Z : ℝ → ℝ →ᵇ ℝ := fun c => ContractingWith.fixedPoint (N c) (hcontr c)
  have hZ : ∀ c, N c (Z c) = Z c := fun c => (hcontr c).fixedPoint_isFixedPt
  have hV : ∀ c σ, val (Z c) σ = c + J (Z c) σ := fun c σ => by
    show Real.exp (K * pos σ) * Z c σ = _
    conv_lhs => rw [← hZ c]
    rw [hN, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨fun c => val (Z c), fun c => hvc _, fun c => ?_, fun c σ hσ => ?_, fun c c' σ hσ => ?_⟩
  · simp [hV, J, pos]
  · show val (Z c) σ = _
    rw [hV]
    simp [J, pos, g, max_eq_left hσ]
  · have h1 : dist (Z c) (Z c') ≤ 2 * |c - c'| := by
      have h := hdiff c c' (Z c) (Z c')
      rw [hZ, hZ] at h
      linarith
    simp only [val, pos, max_eq_left hσ]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_right
      ((BoundedContinuousFunction.dist_coe_le_dist σ).trans h1) (Real.exp_pos _).le

/-- **Existence of radial vortices**: for a bounded metric factor with infinite integral there is
one of every degree, with squared norm at most one, `v` continuous and `v' = ∫ q (σ ^ k exp v - 1)`
averaged over the segment from zero. -/
theorem exists_isRadialVortex (hqc : ContinuousOn q (Ici 0)) (hq : ∀ σ, 0 ≤ σ → 0 ≤ q σ)
    (hL : ∀ σ, 0 ≤ σ → q σ ≤ L) (hdiv : Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop)
    (k : ℕ) :
    ∃ v w, IsRadialVortex q k v w ∧ ContinuousOn v (Ici 0) ∧
      (∀ σ, 0 ≤ σ → σ ^ k * Real.exp (v σ) ≤ 1) ∧
      ∀ σ, 0 ≤ σ → v σ = v 0 + ∫ τ in (0 : ℝ)..σ,
        segmentMean (fun x => q (max x 0) * (max x 0 ^ k * Real.exp (v x) - 1)) τ := by
  obtain ⟨V, hVc, hV0, hVeq, hVlip⟩ := exists_cutSolution hqc hq hL k
  set P : ℝ → ℝ → ℝ := fun c x => cutSource q k x (V c x) with hP
  have hPc : ∀ c, Continuous (P c) := fun c => continuous_cutSource hqc (hVc c)
  have hgc : ∀ c, Continuous (segmentMean (P c)) := fun c => continuous_segmentMean (hPc c)
  set W : ℝ → ℝ → ℝ := fun c σ => ∫ x in (0 : ℝ)..σ, P c x with hW
  have hWd : ∀ c σ, HasDerivAt (W c) (P c σ) σ := fun c σ =>
    (hPc c).integral_hasStrictDerivAt 0 σ |>.hasDerivAt
  have hWc : ∀ c, Continuous (W c) := fun c =>
    continuous_iff_continuousAt.2 fun σ => (hWd c σ).continuousAt
  have hVd : ∀ c σ, 0 < σ → HasDerivAt (V c) (W c σ / σ) σ := fun c σ hσ => by
    refine ((((hgc c).integral_hasStrictDerivAt 0 σ).hasDerivAt.const_add c).congr_of_eventuallyEq
      ?_).congr_deriv (segmentMean_eq hσ.ne')
    filter_upwards [Ioi_mem_nhds hσ] with t ht using hVeq c t (le_of_lt ht)
  have hPmem : ∀ c x, -L ≤ P c x ∧ P c x ≤ 0 := fun c x => cutSource_mem hq hL x _
  have hWanti : ∀ c, Antitone (W c) := fun c =>
    antitone_of_hasDerivAt_nonpos (hWd c) fun σ => (hPmem c σ).2
  have hW0 : ∀ c, W c 0 = 0 := fun c => by simp [W]
  -- the dependence on the initial value
  have hcont : ∀ σ, 0 ≤ σ → Continuous fun c => V c σ := fun σ hσ => by
    refine (LipschitzWith.of_dist_le' (K := 2 * Real.exp ((2 * L + 1) * σ))
      fun c c' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    linarith [hVlip c c' σ hσ]
  have hWcont : ∀ σ, 0 ≤ σ → Continuous fun c => W c σ := fun σ hσ => by
    refine (LipschitzWith.of_dist_le' (K := σ * (|L| * (2 * Real.exp (|2 * L + 1| * σ))))
      fun c c' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    simp only [W]
    rw [← intervalIntegral.integral_sub ((hPc c).intervalIntegrable 0 σ)
      ((hPc c').intervalIntegrable 0 σ), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := |L| * (2 * Real.exp (|2 * L + 1| * σ)) * |c - c'|) fun x hx => ?_).trans ?_
    · rw [uIoc_of_le hσ] at hx
      refine (abs_cutSource_sub_le hq hL x _ _).trans ?_
      calc L * |V c x - V c' x| ≤ |L| * (2 * |c - c'| * Real.exp (|2 * L + 1| * σ)) := by
            refine mul_le_mul (le_abs_self L) ((hVlip c c' x hx.1.le).trans ?_) (abs_nonneg _)
              (abs_nonneg _)
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            exact mul_le_mul (le_abs_self _) hx.2 hx.1.le (abs_nonneg _)
        _ = _ := by ring
    · rw [sub_zero, abs_of_nonneg hσ]
      linarith
  -- the two open conditions
  set A : Set ℝ := {c | ∃ σ, 0 ≤ σ ∧ 1 < σ ^ k * Real.exp (V c σ)} with hA
  set B : Set ℝ := {c | ∃ σ, 0 ≤ σ ∧ (k : ℝ) + W c σ < 0} with hB
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun c ⟨σ, hσ, h⟩ => by
    filter_upwards [(continuous_const.mul (Real.continuous_exp.comp (hcont σ hσ))).continuousAt
      |>.eventually (Ioi_mem_nhds h)] with c' hc' using ⟨σ, hσ, hc'⟩
  have hBo : IsOpen B := isOpen_iff_mem_nhds.2 fun c ⟨σ, hσ, h⟩ => by
    filter_upwards [(continuous_const.add (hWcont σ hσ)).continuousAt.eventually
      (Iio_mem_nhds h)] with c' hc' using ⟨σ, hσ, hc'⟩
  -- `σ ↦ σ ^ k exp v` increases while `k + W ≥ 0`, decreases afterwards
  have hhd : ∀ c σ, 0 < σ → HasDerivAt (fun t => t ^ k * Real.exp (V c t))
      (σ ^ k * Real.exp (V c σ) * (((k : ℝ) + W c σ) / σ)) σ := fun c σ hσ => by
    refine ((hasDerivAt_pow k σ).mul (hVd c σ hσ).exp).congr_deriv ?_
    rcases k with _ | n
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  have hsrc : ∀ c x, 0 ≤ x →
      P c x = q x * (min (x ^ k * Real.exp (V c x)) 1 - 1) := fun c x hx => by
    simp only [P, cutSource, max_eq_left hx]
  have hHc : ∀ c, Continuous fun t => t ^ k * Real.exp (V c t) := fun c =>
    (continuous_id.pow k).mul (Real.continuous_exp.comp (hVc c))
  have hflat : ∀ c a b, 0 ≤ a → a ≤ b →
      (∀ x ∈ Ioo a b, 1 ≤ x ^ k * Real.exp (V c x)) → W c a = W c b := fun c a b ha hab h => by
    refine le_antisymm ?_ (hWanti c hab)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hWc c).continuousOn
      (fun x _ => (hWd c x).hasDerivWithinAt) (fun x hx => ?_) (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab) hab
    rw [interior_Icc] at hx
    rw [hsrc c x (ha.trans hx.1.le), min_eq_right (h x hx), sub_self, mul_zero]
  have hdisj : Disjoint A B := by
    refine disjoint_left.2 fun c ⟨σ, hσ, h⟩ ⟨τ, hτ, h'⟩ => ?_
    set H := fun t => t ^ k * Real.exp (V c t) with hH
    -- the flux term at `σ` is non-negative
    have hu : 0 ≤ (k : ℝ) + W c σ := by
      set S := Icc 0 σ ∩ H ⁻¹' Iic 1
      rcases S.eq_empty_or_nonempty with hS | hS
      · have := hflat c 0 σ le_rfl hσ fun x hx => le_of_lt <| not_le.1 fun hle =>
          Set.eq_empty_iff_forall_notMem.1 hS x ⟨Ioo_subset_Icc_self hx, hle⟩
        rw [hW0] at this
        rw [← this, add_zero]
        positivity
      have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage (hHc c))
      obtain ⟨a, ⟨⟨ha0, haσ⟩, ha1⟩, hamax⟩ := hSc.exists_isGreatest hS
      have haσ' : a < σ := lt_of_le_of_ne haσ fun e => by
        rw [e] at ha1
        exact h.not_ge ha1
      have hout : ∀ x ∈ Ioo a σ, 1 ≤ H x := fun x hx => le_of_lt <| not_le.1 fun hle =>
        hx.1.not_ge (hamax ⟨⟨ha0.trans hx.1.le, hx.2.le⟩, hle⟩)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H _ haσ' (hHc c).continuousOn
        fun x hx => hhd c x (ha0.trans_lt hx.1)
      have hξ0 : 0 < ξ := ha0.trans_lt hξ.1
      have hpos : 0 < ξ ^ k * Real.exp (V c ξ) * (((k : ℝ) + W c ξ) / ξ) := by
        rw [hslope]
        exact div_pos (sub_pos.2 (ha1.trans_lt h)) (sub_pos.2 haσ')
      have hHξ : 0 < ξ ^ k * Real.exp (V c ξ) := by positivity
      rw [← hflat c ξ σ hξ0.le hξ.2.le fun x hx => hout x ⟨hξ.1.trans hx.1, hx.2⟩]
      exact (div_pos_iff_of_pos_right hξ0).1 (pos_of_mul_pos_right hpos hHξ.le) |>.le
    rcases le_total τ σ with hle | hle
    · linarith [hWanti c hle]
    set S := Icc σ τ ∩ H ⁻¹' Iic 1
    rcases S.eq_empty_or_nonempty with hS | hS
    · have := hflat c σ τ hσ hle fun x hx => le_of_lt <| not_le.1 fun hle =>
        Set.eq_empty_iff_forall_notMem.1 hS x ⟨Ioo_subset_Icc_self hx, hle⟩
      rw [← this] at h'
      linarith
    have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage (hHc c))
    obtain ⟨b, ⟨⟨hσb, hbτ⟩, hb1⟩, hbmin⟩ := hSc.exists_isLeast hS
    have hout : ∀ x ∈ Ioo σ b, 1 ≤ H x := fun x hx => le_of_lt <| not_le.1 fun hle =>
      hx.2.not_ge (hbmin ⟨⟨hx.1.le, hx.2.le.trans hbτ⟩, hle⟩)
    have hmono : MonotoneOn H (Icc σ b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc σ b) (hHc c).continuousOn
        (fun x hx => (hhd c x ?_).hasDerivWithinAt) fun x hx => ?_
      all_goals rw [interior_Icc] at hx
      · exact hσ.trans_lt hx.1
      · have hx0 : 0 < x := hσ.trans_lt hx.1
        refine mul_nonneg (by positivity) (div_nonneg ?_ hx0.le)
        rw [← hflat c σ x hσ hx.1.le fun y hy => hout y ⟨hy.1, hy.2.trans hx.2⟩]
        exact hu
    linarith [hmono (left_mem_Icc.2 hσb) (right_mem_Icc.2 hσb) hσb, show H b ≤ 1 from hb1,
      show 1 < H σ from h]
  have hmean : ∀ c τ, segmentMean (P c) τ ≤ 0 ∧ -L ≤ segmentMean (P c) τ := fun c τ => by
    have hcs : Continuous fun s => P c (s * τ) := (hPc c).comp (by fun_prop)
    have h1 := intervalIntegral.integral_mono_on (g := fun _ => (0 : ℝ)) zero_le_one
      (hcs.intervalIntegrable (μ := volume) 0 1)
      (continuous_const.intervalIntegrable 0 1) fun s _ => (hPmem c (s * τ)).2
    have h2 := intervalIntegral.integral_mono_on (f := fun _ => -L) zero_le_one
      (continuous_const.intervalIntegrable 0 1)
      (hcs.intervalIntegrable (μ := volume) 0 1) fun s _ => (hPmem c (s * τ)).1
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have hAne : A.Nonempty := by
    refine ⟨L + 1, 1, zero_le_one, ?_⟩
    rw [one_pow, one_mul, Real.one_lt_exp_iff, hVeq _ _ zero_le_one]
    have := intervalIntegral.integral_mono_on (f := fun _ => -L) zero_le_one
      (continuous_const.intervalIntegrable (μ := volume) 0 1)
      ((hgc (L + 1)).intervalIntegrable 0 1) fun τ _ => (hmean (L + 1) τ).2
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at this
    linarith
  have hqi : ∀ T, 0 ≤ T → IntervalIntegrable q volume 0 T := fun T hT =>
    (hqc.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  -- below a bound less than one the flux decreases at least like the integral of `q`
  have hdecr : ∀ c T l, 0 ≤ T → (∀ x ∈ Icc 0 T, x ^ k * Real.exp (V c x) ≤ l) →
      W c T ≤ (l - 1) * ∫ τ in (0 : ℝ)..T, q τ := fun c T l hT h => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT ((hPc c).intervalIntegrable _ _)
      ((hqi T hT).const_mul _) fun x hx => ?_
    rw [hsrc c x hx.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ((min_le_left _ _).trans (h x hx)) 1)
      (hq x hx.1)
  have hBne : B.Nonempty := by
    obtain ⟨T, hT, hT0⟩ := ((hdiv.eventually_gt_atTop (2 * ((k : ℝ) + 1))).and
      (eventually_ge_atTop 0)).exists
    have hTk : (0 : ℝ) ≤ T ^ k := pow_nonneg hT0 k
    set c := -Real.log (2 * (T ^ k + 1))
    refine ⟨c, T, hT0, ?_⟩
    have := hdecr c T (1 / 2) hT0 fun x hx => by
      have h1 : V c x ≤ c := by
        rw [hVeq c x hx.1]
        have := intervalIntegral.integral_mono_on (g := fun _ => (0 : ℝ)) hx.1
          ((hgc c).intervalIntegrable (μ := volume) 0 x)
          (continuous_const.intervalIntegrable 0 x) fun τ _ => (hmean c τ).1
        simp only [intervalIntegral.integral_const, smul_zero] at this
        linarith
      calc x ^ k * Real.exp (V c x) ≤ T ^ k * Real.exp c :=
            mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 k) (Real.exp_le_exp.2 h1) (Real.exp_pos _).le hTk
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) two_pos]
          linarith
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c ∉ A ∪ B := by
    by_contra! hcov
    obtain ⟨x, -, hx⟩ := isPreconnected_univ A B hAo hBo (fun x _ => hcov x)
      (by simpa using hAne) (by simpa using hBne)
    exact disjoint_left.1 hdisj hx.1 hx.2
  have hle : ∀ σ, 0 ≤ σ → σ ^ k * Real.exp (V c σ) ≤ 1 := fun σ hσ =>
    not_lt.1 fun h => hc (.inl ⟨σ, hσ, h⟩)
  have hu : ∀ σ, 0 ≤ σ → 0 ≤ (k : ℝ) + W c σ := fun σ hσ =>
    not_lt.1 fun h => hc (.inr ⟨σ, hσ, h⟩)
  have hun : ∀ σ, 0 ≤ σ → P c σ = q σ * (σ ^ k * Real.exp (V c σ) - 1) := fun σ hσ => by
    rw [hsrc c σ hσ, min_eq_left (hle σ hσ)]
  have hmono : MonotoneOn (fun t => t ^ k * Real.exp (V c t)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (hHc c).continuousOn
      (fun x hx => (hhd c x ?_).hasDerivWithinAt) fun x hx => ?_
    all_goals rw [interior_Ici] at hx
    · exact hx
    · exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx) k) (Real.exp_pos _).le)
        (div_nonneg (hu x (le_of_lt hx)) (le_of_lt hx))
  have hone : Tendsto (fun t => t ^ k * Real.exp (V c t)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · by_contra h
      have hbd : ∀ σ, 0 ≤ σ → σ ^ k * Real.exp (V c σ) ≤ l := fun σ hσ =>
        not_lt.1 fun hlt => h <| by
        filter_upwards [eventually_ge_atTop σ] with t ht
        exact hlt.trans_le (hmono hσ (hσ.trans ht) ht)
      obtain ⟨T, hT, hT0⟩ := ((hdiv.eventually_gt_atTop (((k : ℝ) + 1) / (1 - l))).and
        (eventually_ge_atTop 0)).exists
      rw [div_lt_iff₀ (sub_pos.2 hl)] at hT
      linarith [hdecr c T l hT0 fun x hx => hbd x hx.1, hu T hT0]
    · filter_upwards [eventually_ge_atTop 0] with t ht using (hle t ht).trans_lt hl
  refine ⟨V c, W c, ⟨(hVc c).continuousWithinAt, hVd c, fun σ hσ => ?_, ?_, hone⟩,
    (hVc c).continuousOn, hle, fun σ hσ => ?_⟩
  · exact (hWd c σ).congr_deriv (hun σ hσ.le)
  · exact ((hW0 c ▸ (hWc c).tendsto 0)).mono_left nhdsWithin_le_nhds
  · rw [hVeq c σ hσ, hV0]
    refine congrArg (c + ·) (intervalIntegral.integral_congr fun τ hτ => ?_)
    rw [uIcc_of_le hσ] at hτ
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hsτ := mul_nonneg hs.1 hτ.1
    simp only [max_eq_left hsτ]
    exact hun _ hsτ

end SeibergWitten.SolidTorus

end
