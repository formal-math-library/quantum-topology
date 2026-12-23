/-
Boundedness of the pure derivatives of a function that is smooth along smooth curves.
-/
import Canon.Lemmas.LowDimensionalTopology.Boman.SpecialCurve
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Pure derivatives along a line

For a function that is smooth along every smooth curve the derivatives of every order along the
lines of a fixed direction exist.  By the special curve lemma the function is continuous and
these derivatives are bounded on compact sets.

## Main results

* `LowDimensionalTopology.Boman.continuous_of_curves`
* `LowDimensionalTopology.Boman.exists_bound_pureDeriv`
* `LowDimensionalTopology.Boman.measurable_pureDeriv`
-/

noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace LowDimensionalTopology.Boman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- The derivative of order `j` at `y` of `f` along the line in the direction `v`. -/
def pureDeriv (f : E → ℝ) (v : E) (j : ℕ) (y : E) : ℝ :=
  iteratedDeriv j (fun s : ℝ => f (y + s • v)) 0

/-- The pure derivative of order zero is the function. -/
@[simp] theorem pureDeriv_zero (f : E → ℝ) (v y : E) : pureDeriv f v 0 y = f y := by
  simp [pureDeriv]

/-- The pure derivative at a point of the line. -/
theorem pureDeriv_add_smul (f : E → ℝ) (v : E) (j : ℕ) (y : E) (s : ℝ) :
    pureDeriv f v j (y + s • v) = iteratedDeriv j (fun u : ℝ => f (y + u • v)) s := by
  have h := congrFun
    (iteratedDeriv_comp_const_add (f := fun u : ℝ => f (y + u • v)) (n := j) (s := s)) 0
  rw [add_zero] at h
  rw [← h, pureDeriv]
  refine congrArg (fun F => iteratedDeriv j F 0) (funext fun u => ?_)
  rw [add_smul, add_assoc]

/-- Outside the topological support the pure derivatives vanish. -/
theorem pureDeriv_eq_zero_of_notMem_tsupport (v : E) (j : ℕ) {y : E} (hy : y ∉ tsupport f) :
    pureDeriv f v j y = 0 := by
  have hev : (fun s : ℝ => f (y + s • v)) =ᶠ[𝓝 0] fun _ => 0 := by
    refine ((isClosed_tsupport f).isOpen_compl.preimage (f := fun s : ℝ => y + s • v)
      (by fun_prop)).eventually_mem (x := (0 : ℝ)) (by simpa using hy) |>.mono fun s hs => ?_
    exact image_eq_zero_of_notMem_tsupport hs
  rw [pureDeriv, hev.iteratedDeriv_eq]
  simp

variable (hf : ∀ c : ℝ → E, ContDiff ℝ ∞ c → ContDiff ℝ ∞ (f ∘ c))

include hf in
/-- The function is smooth along lines. -/
theorem contDiff_line (y v : E) : ContDiff ℝ ∞ fun s : ℝ => f (y + s • v) :=
  hf _ (contDiff_const.add (contDiff_id.smul contDiff_const))

include hf in
/-- The pure derivative of the next order is the derivative along the line. -/
theorem hasLineDerivAt_pureDeriv (v : E) (j : ℕ) (y : E) :
    HasLineDerivAt ℝ (pureDeriv f v j) (pureDeriv f v (j + 1) y) y v := by
  have hd : Differentiable ℝ (iteratedDeriv j fun s : ℝ => f (y + s • v)) :=
    (contDiff_line hf y v).differentiable_iteratedDeriv j
      (by exact_mod_cast ENat.natCast_lt_top j)
  show HasDerivAt (fun t : ℝ => pureDeriv f v j (y + t • v)) _ 0
  simp only [pureDeriv_add_smul]
  rw [pureDeriv, iteratedDeriv_succ]
  exact (hd 0).hasDerivAt

variable [CompleteSpace E]

include hf in
/-- A function that is smooth along smooth curves is continuous. -/
theorem continuous_of_curves : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_contra hx
  rw [Metric.continuousAt_iff] at hx
  push Not at hx
  obtain ⟨ε, hε, hbad⟩ := hx
  choose y hy hfy using fun n : ℕ =>
    hbad ((2 : ℝ) ^ (n * n))⁻¹ (by positivity)
  obtain ⟨c, hc, hc0, hcn⟩ := exists_smooth_curve_through x (d := fun n => y n - x) (a := 0)
    fun k => summable_two_pow_mul_inv k (C := 1) (fun n => by positivity) fun n => by
      simpa [← dist_eq_norm] using (hy n).le
  have hval : ∀ n, c ((2 : ℝ) ^ n)⁻¹ = y n := fun n => by
    simpa using (hcn n).self_of_nhds
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 zero_le_two) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlim := ((hf c hc).continuous.tendsto 0).comp ht
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
  simp only [comp_apply, hval, hc0] at hn
  exact (hn.trans_le (hfy n)).false

include hf in
/-- The pure derivatives are bounded on compact sets. -/
theorem exists_bound_pureDeriv (v : E) (j : ℕ) {K : Set E} (hK : IsCompact K) :
    ∃ C, ∀ y ∈ K, |pureDeriv f v j y| ≤ C := by
  by_contra hb
  push Not at hb
  choose y hyK hy using fun n : ℕ => hb ((n : ℝ) * (2 : ℝ) ^ (n * n * j))
  obtain ⟨x, -, θ, hθ, hlim⟩ := hK.tendsto_subseq hyK
  obtain ⟨ψ, hψ, hfast⟩ := extraction_forall_of_eventually
    (P := fun n k => dist (y (θ k)) x ≤ ((2 : ℝ) ^ (n * n))⁻¹) fun n =>
    (Metric.tendsto_nhds.1 hlim _ (by positivity)).mono fun k hk => hk.le
  set a : ℕ → ℝ := fun n => ((2 : ℝ) ^ (n * n))⁻¹ with ha
  obtain ⟨c, hc, hc0, hcn⟩ := exists_smooth_curve_through x (d := fun n => y (θ (ψ n)) - x)
    (a := fun n => a n • v) fun k =>
      summable_two_pow_mul_inv k (C := 1 + ‖v‖) (fun n => by positivity) fun n => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a n), ← dist_eq_norm,
          add_mul, one_mul, mul_comm (a n)]
        exact add_le_add (hfast n) le_rfl
  have hj : ∀ n, iteratedDeriv j (f ∘ c) ((2 : ℝ) ^ n)⁻¹ =
      a n ^ j * pureDeriv f v j (y (θ (ψ n))) := fun n => by
    have h := congrFun
      (iteratedDeriv_comp_const_add (f := f ∘ c) (n := j) (s := ((2 : ℝ) ^ n)⁻¹)) 0
    rw [add_zero] at h
    rw [← h]
    have hev : (fun s => (f ∘ c) (((2 : ℝ) ^ n)⁻¹ + s)) =ᶠ[𝓝 0]
        fun s => (fun u : ℝ => f (y (θ (ψ n)) + u • v)) (a n * s) := by
      filter_upwards [hcn n] with s hs
      simp [hs, smul_smul, mul_comm]
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_comp_const_mul ((contDiff_line hf _ v).of_le (by exact_mod_cast le_top)),
      pureDeriv]
    simp only [mul_zero]
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 zero_le_two) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have habs : Tendsto (fun n => |iteratedDeriv j (f ∘ c) ((2 : ℝ) ^ n)⁻¹|) atTop
      (𝓝 |iteratedDeriv j (f ∘ c) 0|) :=
    ((((hf c hc).continuous_iteratedDeriv j (by exact_mod_cast le_top)).tendsto 0).comp ht).abs
  have hbig : ∀ n : ℕ, (n : ℝ) ≤ |iteratedDeriv j (f ∘ c) ((2 : ℝ) ^ n)⁻¹| := fun n => by
    set m := θ (ψ n) with hm
    have hnm : n ≤ m := (hθ.comp hψ).id_le n
    rw [hj, abs_mul, abs_of_pos (by positivity : 0 < a n ^ j)]
    calc (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      _ ≤ a n ^ j * ((m : ℝ) * (2 : ℝ) ^ (m * m * j)) := by
        rw [ha, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two
          (Nat.mul_le_mul_right j (Nat.mul_le_mul hnm hnm))) (Nat.cast_nonneg m)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hy m).le (by positivity)
  exact not_tendsto_atTop_of_tendsto_nhds habs
    (tendsto_atTop_mono hbig tendsto_natCast_atTop_atTop)

variable [MeasurableSpace E] [BorelSpace E]

include hf in
/-- The pure derivatives are measurable. -/
theorem measurable_pureDeriv (v : E) (j : ℕ) : Measurable (pureDeriv f v j) := by
  induction j with
  | zero =>
    have h : pureDeriv f v 0 = f := funext (pureDeriv_zero f v)
    rw [h]
    exact (continuous_of_curves hf).measurable
  | succ j ih =>
    refine measurable_of_tendsto_metrizable
      (f := fun n y => ((n : ℝ) + 1) *
        (pureDeriv f v j (y + ((n : ℝ) + 1)⁻¹ • v) - pureDeriv f v j y))
      (fun n => (((ih.comp (measurable_id.add_const _)).sub ih).const_mul _))
      (tendsto_pi_nhds.2 fun y => ?_)
    have h := (hasLineDerivAt_pureDeriv hf v j y)
    rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope] at h
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        .of_forall fun n => inv_ne_zero (Nat.cast_add_one_ne_zero n)⟩
    refine (h.comp ht).congr fun n => ?_
    simp [slope_def_field, div_eq_inv_mul]

end LowDimensionalTopology.Boman

end
