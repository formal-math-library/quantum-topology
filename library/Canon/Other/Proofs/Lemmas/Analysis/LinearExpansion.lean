import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear differential equations expanded in their parameter

On a finite-dimensional complex space, operators `F m` with `F 0 = 1` and `(F (m + 1))' = ω * F m`
on the unit interval have values of size `Kᵐ / m!`. Their sums `∑ zᵐ F m` exist for every complex
`z`, are entire in `z`, and solve `G' = z ω G`; solutions are determined by either end value.

Derivatives are taken after composing with vectors and functionals, so the statements need no
choice of a norm on the space.
-/

noncomputable section

open Set Filter Topology Finset
open scoped Matrix.Norms.Operator

namespace Canon.LinearExpansion

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A series of functions on the unit interval with summably bounded derivatives, summable at
every point, is differentiated term by term, if the differentiated series is continuous. -/
theorem hasDerivWithinAt_tsum [CompleteSpace E] {f f' : ℕ → ℝ → E} {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ m, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f m) (f' m x) (Icc 0 1) x)
    (hb : ∀ m, ∀ x ∈ Icc (0 : ℝ) 1, ‖f' m x‖ ≤ u m) (hc : ∀ m, ContinuousOn (f' m) (Icc 0 1))
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, Summable fun m => f m x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y => ∑' m, f m y) (∑' m, f' m x) (Icc 0 1) x := by
  have hD : ContinuousOn (fun y => ∑' m, f' m y) (Icc (0 : ℝ) 1) :=
    continuousOn_tsum hc hu hb
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hD x hx) ε hε
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hδ)] with y hy
  have lim := ((hs y hy.1).hasSum.tendsto_sum_nat.sub (hs x hx).hasSum.tendsto_sum_nat).sub
    (tendsto_const_nhds (x := (y - x) • ∑' m, f' m x))
  refine le_of_forall_pos_le_add fun η hη => le_of_tendsto lim.norm ?_
  obtain ⟨N₀, hN₀⟩ := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_tsum_nat hu hb)
    (η / (|y - x| + 1)) (by positivity) |>.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hseg : uIcc x y ⊆ Icc (0 : ℝ) 1 ∩ Metric.ball x δ := fun w hw => by
    refine ⟨uIcc_subset_Icc hx hy.1 hw, ?_⟩
    have h1 : |w - x| ≤ |y - x| := abs_sub_left_of_mem_uIcc hw
    rw [Metric.mem_ball, Real.dist_eq]
    exact h1.trans_lt hy.2
  have key := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => (∑ m ∈ range N, f m w) - w • ∑' m, f' m x)
    (f' := fun w => (∑ m ∈ range N, f' m w) - ∑' m, f' m x)
    (C := ε + η / (|y - x| + 1)) (fun w hw => ?_) (fun w hw => ?_) left_mem_uIcc right_mem_uIcc
  · calc ‖(∑ i ∈ range N, f i y) - (∑ i ∈ range N, f i x) - (y - x) • ∑' m, f' m x‖
        ≤ (ε + η / (|y - x| + 1)) * ‖y - x‖ := by
          refine le_of_eq_of_le ?_ key
          congr 1
          rw [sub_smul]
          abel
      _ ≤ ε * ‖y - x‖ + η := by
          rw [add_mul, Real.norm_eq_abs, div_mul_eq_mul_div]
          gcongr
          rw [div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (y - x)]
  · refine ((HasDerivWithinAt.fun_sum fun m _ => hf m w (hseg hw).1).mono
      (hseg.trans inter_subset_left)).sub ?_
    simpa using (hasDerivWithinAt_id w (uIcc x y)).smul_const (∑' m, f' m x)
  · have h1 := hclose (hseg hw).1 (hseg hw).2
    have h2 := hN₀ N hN w (hseg hw).1
    rw [dist_eq_norm] at h1
    rw [dist_comm, dist_eq_norm] at h2
    calc ‖(∑ m ∈ range N, f' m w) - ∑' m, f' m x‖
        ≤ ‖(∑ m ∈ range N, f' m w) - ∑' m, f' m w‖ + ‖(∑' m, f' m w) - ∑' m, f' m x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η / (|y - x| + 1) + ε := add_le_add h2.le h1.le
      _ = ε + η / (|y - x| + 1) := add_comm _ _

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {ω : ℝ → 𝔸} {K : ℝ}

/-- The terms of the expansion are bounded by `Kᵐ sᵐ / m!`. -/
theorem norm_term_le {F : ℕ → ℝ → 𝔸} (h0 : ∀ s, F 0 s = 1) (hz : ∀ m, F (m + 1) 0 = 0)
    (hd : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (F (m + 1)) (ω s * F m s) (Icc 0 1) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖ω s‖ ≤ K) :
    ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, ‖F m s‖ ≤ ‖(1 : 𝔸)‖ * (K * s) ^ m / m.factorial := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  intro m
  induction m with
  | zero => intro s _; simp [h0]
  | succ m ih =>
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s hs => (hd m s hs).continuousWithinAt)
      (fun s hs => (hd m s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) (by simp [hz])
      (B' := fun s => K * (‖(1 : 𝔸)‖ * (K * s) ^ m / m.factorial)) (fun s => ?_) fun s hs => ?_
    · have := ((((hasDerivAt_id s).const_mul K).pow (m + 1)).const_mul ‖(1 : 𝔸)‖).div_const
        ((m + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      simp
    · refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul (hK s (Ico_subset_Icc_self hs)) (ih s (Ico_subset_Icc_self hs))
        (norm_nonneg _) hK0

/-- A solution that vanishes at one end vanishes at both. -/
theorem eq_zero_of_solution (c : ℂ) (hK : ∀ s ∈ Icc (0 : ℝ) 1, ‖ω s‖ ≤ K) {D : ℝ → 𝔸}
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (c • (ω s * D s)) (Icc 0 1) s)
    (h : D 0 = 0 ∨ D 1 = 0) : D 0 = 0 ∧ D 1 = 0 := by
  have bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖c • (ω s * D s)‖ ≤ ‖c‖ * K * ‖D s‖ := fun s hs => by
    rw [norm_smul, mul_assoc]
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr; exact hK s hs)
  have cont : ContinuousOn D (Icc 0 1) := fun s hs => (hD s hs).continuousWithinAt
  rcases h with h | h
  · exact ⟨h, eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right cont
      (fun s hs => (hD s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      h (fun s hs => bound s (Ico_subset_Icc_self hs)) 1 (right_mem_Icc.2 zero_le_one)⟩
  · have flip : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => D (1 - s))
      (cont.comp (by fun_prop) flip)
      (fun s hs => (((hD _ (flip s (Ico_subset_Icc_self hs))).scomp s
        ((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1) fun u hu =>
          flip u hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (by simpa using h) (K := ‖c‖ * K) (fun s hs => by
        rw [neg_one_smul, norm_neg]
        exact bound _ (flip s (Ico_subset_Icc_self hs)))
      1 (right_mem_Icc.2 zero_le_one)
    exact ⟨by simpa using this, h⟩

end Normed

section Space

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Operators as matrices in a fixed basis. -/
def mat : Module.End ℂ W ≃ₐ[ℂ] Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
  LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ W)

variable {W}

/-- The derivative of a family of operators at a point of the unit interval, tested on vectors
and functionals. -/
def HasWeakDeriv (F : ℝ → Module.End ℂ W) (D : Module.End ℂ W) (s : ℝ) : Prop :=
  ∀ (v : W) (φ : Module.Dual ℂ W), HasDerivWithinAt (fun u => φ (F u v)) (φ (D v)) (Icc 0 1) s

/-- A family of operators is continuous on the unit interval, tested on vectors and functionals. -/
def IsWeakContinuous (ω : ℝ → Module.End ℂ W) : Prop :=
  ∀ (v : W) (φ : Module.Dual ℂ W), ContinuousOn (fun u => φ (ω u v)) (Icc 0 1)

/-- The entry functional of matrices pulled back from a vector and a functional. -/
def testMap (v : W) (φ : Module.Dual ℂ W) :
    Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((φ ∘ₗ LinearMap.applyₗ v) ∘ₗ (mat W).symm.toLinearMap)

/-- The test of a matrix is the functional of the image of the vector. -/
theorem testMap_mat (v : W) (φ : Module.Dual ℂ W) (A : Module.End ℂ W) :
    testMap v φ (mat W A) = φ (A v) := by
  simp [testMap]

/-- The weak derivative is the derivative of the matrix. -/
theorem hasWeakDeriv_iff {F : ℝ → Module.End ℂ W} {D : Module.End ℂ W} {s : ℝ} :
    HasWeakDeriv F D s ↔ HasDerivWithinAt (fun u => mat W (F u)) (mat W D) (Icc 0 1) s := by
  refine ⟨fun h => ?_, fun h v φ => ?_⟩
  · have e : ∀ A : Module.End ℂ W, mat W A = ∑ i, ∑ j,
        ((Module.finBasis ℂ W).coord i (A (Module.finBasis ℂ W j))) •
          Matrix.single i j (1 : ℂ) := fun A => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (mat W A)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [mat, Matrix.smul_single, LinearMap.toMatrixAlgEquiv_apply]
    simp only [e]
    exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (h _ _).smul_const _
  · simp only [← testMap_mat v φ]
    exact ((testMap v φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s h

/-- A weakly continuous family has a continuous matrix, hence a bound. -/
theorem IsWeakContinuous.continuousOn_mat {ω : ℝ → Module.End ℂ W} (hω : IsWeakContinuous ω) :
    ContinuousOn (fun s => mat W (ω s)) (Icc 0 1) :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    simpa [mat, LinearMap.toMatrixAlgEquiv_apply] using
      hω (Module.finBasis ℂ W j) ((Module.finBasis ℂ W).coord i)

/-- A weakly continuous family is bounded. -/
theorem IsWeakContinuous.exists_bound {ω : ℝ → Module.End ℂ W} (hω : IsWeakContinuous ω) :
    ∃ K, ∀ s ∈ Icc (0 : ℝ) 1, ‖mat W (ω s)‖ ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn hω.continuousOn_mat

/-- Two solutions of `G' = z ω G` with equal initial values have equal end values. -/
theorem solution_unique {ω G G' : ℝ → Module.End ℂ W} (hω : IsWeakContinuous ω) (z : ℂ)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv G (z • (ω s * G s)) s)
    (hG' : ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv G' (z • (ω s * G' s)) s) (h : G 0 = G' 0) :
    G 1 = G' 1 := by
  obtain ⟨K, hK⟩ := hω.exists_bound
  have := eq_zero_of_solution z hK (D := fun s => mat W (G s) - mat W (G' s)) (fun s hs => by
      refine ((hasWeakDeriv_iff.1 (hG s hs)).fun_sub
        (hasWeakDeriv_iff.1 (hG' s hs))).congr_deriv ?_
      simp only [map_smul, map_mul, mul_sub, smul_sub])
    (Or.inl (sub_eq_zero.2 (congrArg (mat W) h)))
  exact (mat W).injective (sub_eq_zero.1 this.2)

/-- The end value of a solution starting at `1` is invertible. -/
theorem isUnit_of_solution {ω G : ℝ → Module.End ℂ W} (hω : IsWeakContinuous ω) (z : ℂ)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv G (z • (ω s * G s)) s) (h0 : G 0 = 1) :
    IsUnit (G 1) := by
  obtain ⟨K, hK⟩ := hω.exists_bound
  have hinj : Function.Injective (G 1) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ W, φ v ≠ 0 := by
      by_contra! hall
      exact hne ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 hall)
    set c : Module.End ℂ W := LinearMap.smulRight φ v
    have h1 : G 1 * c = 0 := LinearMap.ext fun w => by simp [c, hv]
    have := eq_zero_of_solution z hK (D := fun s => mat W (G s) * mat W c) (fun s hs => by
        refine ((hasWeakDeriv_iff.1 (hG s hs)).mul_const (mat W c)).congr_deriv ?_
        simp only [map_smul, map_mul, mul_assoc, smul_mul_assoc])
      (Or.inr (show mat W (G 1) * mat W c = 0 by rw [← map_mul, h1, map_zero]))
    have hc : c = 0 := (mat W).injective (by
      rw [map_zero]
      simpa [h0] using this.1)
    exact smul_ne_zero hφ hne (by simpa [c] using LinearMap.congr_fun hc v)
  exact (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- A sequence of operators that is the coefficient sequence of an entire function. -/
def IsEntire (c : ℕ → Module.End ℂ W) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Summable fun m => r ^ m * ‖mat W (c m)‖

/-- The value at `z` of the entire function with the given coefficients. -/
def value (c : ℕ → Module.End ℂ W) (z : ℂ) : Module.End ℂ W :=
  (mat W).symm (∑' m, z ^ m • mat W (c m))

/-- An entire series is absolutely summable at every point. -/
theorem IsEntire.summable_norm {c : ℕ → Module.End ℂ W} (hc : IsEntire c) (z : ℂ) :
    Summable fun m => ‖z ^ m • mat W (c m)‖ := by
  simpa [norm_smul] using hc ‖z‖ (norm_nonneg z)

/-- The value is computed after applying to a vector and a functional. -/
theorem IsEntire.hasSum_apply {c : ℕ → Module.End ℂ W} (hc : IsEntire c) (z : ℂ) (v : W)
    (φ : Module.Dual ℂ W) : HasSum (fun m => z ^ m * φ (c m v)) (φ (value c z v)) := by
  have := (hc.summable_norm z).of_norm.hasSum.mapL (testMap v φ)
  simp only [map_smul, testMap_mat, smul_eq_mul] at this
  exact this

/-- The value of an entire series is entire in the parameter. -/
theorem IsEntire.differentiable_apply {c : ℕ → Module.End ℂ W} (hc : IsEntire c) (v : W)
    (φ : Module.Dual ℂ W) : Differentiable ℂ fun z => φ (value c z v) := by
  intro z
  have h : DifferentiableOn ℂ (fun w => ∑' m, w ^ m * φ (c m v))
      (Metric.ball (0 : ℂ) (‖z‖ + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m => ‖((‖z‖ + 1 : ℝ) : ℂ) ^ m * φ (c m v)‖)
      (summable_norm_iff.2 (hc.hasSum_apply _ v φ).summable) (fun m => by fun_prop)
      Metric.isOpen_ball fun m w hw => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg (by positivity)]
    gcongr
    exact (mem_ball_zero_iff.1 hw).le
  refine (h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun w => (hc.hasSum_apply w v φ).tsum_eq.symm

/-- The Cauchy product of two coefficient sequences. -/
def conv (c d : ℕ → Module.End ℂ W) (m : ℕ) : Module.End ℂ W :=
  ∑ p ∈ antidiagonal m, c p.1 * d p.2

/-- The Cauchy product of entire series is entire. -/
theorem IsEntire.conv {c d : ℕ → Module.End ℂ W} (hc : IsEntire c) (hd : IsEntire d) :
    IsEntire (conv c d) := by
  intro r hr
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (hc.summable_norm r) (hd.summable_norm r)
  refine this.congr fun m => ?_
  rw [LinearExpansion.conv, map_sum, ← abs_of_nonneg (pow_nonneg hr m), ← Real.norm_eq_abs,
    ← Complex.norm_real, ← norm_smul, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  rw [map_mul, smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp, Complex.ofReal_pow]

/-- Values multiply by the Cauchy product. -/
theorem value_conv {c d : ℕ → Module.End ℂ W} (hc : IsEntire c) (hd : IsEntire d) (z : ℂ) :
    value (LinearExpansion.conv c d) z = value c z * value d z := by
  rw [value, value, value, ← map_mul]
  refine congrArg (mat W).symm (Eq.trans (tsum_congr fun m => ?_)
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hc.summable_norm z) (hd.summable_norm z)).symm)
  rw [LinearExpansion.conv, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_mul, smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp]

/-- A constant series. -/
theorem isEntire_single {c : ℕ → Module.End ℂ W} (hc : ∀ m, c (m + 1) = 0) :
    IsEntire c ∧ ∀ z, value c z = c 0 := by
  refine ⟨fun r _ => summable_of_ne_finset_zero (s := {0}) fun m hm => ?_, fun z => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hm)
    simp [hc]
  · rw [value, tsum_eq_single 0 fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      simp [hc]]
    simp

/-- The terms of an expansion are determined by the equations. -/
theorem term_unique {ω : ℝ → Module.End ℂ W} {F F' : ℕ → ℝ → Module.End ℂ W}
    (h0 : ∀ s, F 0 s = 1) (hz : ∀ m, F (m + 1) 0 = 0)
    (hd : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv (F (m + 1)) (ω s * F m s) s)
    (h0' : ∀ s, F' 0 s = 1) (hz' : ∀ m, F' (m + 1) 0 = 0)
    (hd' : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv (F' (m + 1)) (ω s * F' m s) s) :
    ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, F m s = F' m s := by
  intro m
  induction m with
  | zero => intro s _; rw [h0, h0']
  | succ m ih =>
    have hD : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun u => mat W (F (m + 1) u) - mat W (F' (m + 1) u)) 0 (Icc 0 1) u := fun u hu => by
      refine ((hasWeakDeriv_iff.1 (hd m u hu)).fun_sub
        (hasWeakDeriv_iff.1 (hd' m u hu))).congr_deriv ?_
      rw [ih u hu, sub_self]
    intro s hs
    have := constant_of_has_deriv_right_zero (fun u hu => (hD u hu).continuousWithinAt)
      (fun u hu => (hD u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)) s hs
    rw [hz, hz', sub_self, sub_eq_zero] at this
    exact (mat W).injective this

/-- The sum of the expansion: entire end coefficients, and for every parameter a solution that
starts at `1` and ends at their value. -/
theorem exists_solution {ω : ℝ → Module.End ℂ W} (hω : IsWeakContinuous ω)
    {F : ℕ → ℝ → Module.End ℂ W} (h0 : ∀ s, F 0 s = 1) (hz : ∀ m, F (m + 1) 0 = 0)
    (hd : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv (F (m + 1)) (ω s * F m s) s) :
    IsEntire (fun m => F m 1) ∧ ∀ z : ℂ, ∃ G : ℝ → Module.End ℂ W,
      G 0 = 1 ∧ G 1 = value (fun m => F m 1) z ∧
        ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv G (z • (ω s * G s)) s := by
  obtain ⟨K, hK⟩ := hω.exists_bound
  set a := fun (m : ℕ) (s : ℝ) => mat W (F m s)
  have a0 : ∀ s, a 0 s = 1 := fun s => by simp [a, h0]
  have az : ∀ m, a (m + 1) 0 = 0 := fun m => by simp [a, hz]
  have ad : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (a (m + 1)) (mat W (ω s) * a m s) (Icc 0 1) s := fun m s hs => by
    simpa [a] using hasWeakDeriv_iff.1 (hd m s hs)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  have bound : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖a m s‖ ≤ ‖(1 : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)‖ *
        K ^ m / m.factorial := fun m s hs => (norm_term_le a0 az ad hK m s hs).trans (by
    gcongr
    · exact mul_nonneg hK0 hs.1
    · exact mul_le_of_le_one_right hK0 hs.2)
  set e := ‖(1 : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)‖
  have maj : ∀ r : ℝ, 0 ≤ r → Summable fun m : ℕ => r ^ m * (e * K ^ m / m.factorial) := fun r hr =>
    ((Real.summable_pow_div_factorial (r * K)).mul_left e).congr fun m => by ring
  have hsum : ∀ (z : ℂ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → Summable fun m => z ^ m • a m s :=
    fun z s hs => Summable.of_norm_bounded (maj ‖z‖ (norm_nonneg z)) fun m => by
      rw [norm_smul, norm_pow]
      gcongr
      exact bound m s hs
  refine ⟨fun r hr => Summable.of_nonneg_of_le (fun m => by positivity) (fun m => by
    gcongr
    exact bound m 1 (right_mem_Icc.2 zero_le_one)) (maj r hr), fun z => ?_⟩
  refine ⟨fun s => (mat W).symm (∑' m, z ^ m • a m s), ?_, rfl, fun s hs => ?_⟩
  · beta_reduce
    rw [tsum_eq_single 0 fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      simp [az]]
    simp [a0]
  · rw [hasWeakDeriv_iff]
    simp only [AlgEquiv.apply_symm_apply, map_smul, map_mul]
    set b := fun (m : ℕ) (u : ℝ) => z ^ (m + 1) • (mat W (ω u) * a m u)
    have hb : ∀ m, ∀ u ∈ Icc (0 : ℝ) 1,
        ‖b m u‖ ≤ (‖z‖ * K) * (‖z‖ ^ m * (e * K ^ m / m.factorial)) := fun m u hu => by
      rw [norm_smul, norm_pow, pow_succ,
        show (‖z‖ * K) * (‖z‖ ^ m * (e * K ^ m / m.factorial)) =
          ‖z‖ ^ m * ‖z‖ * (K * (e * K ^ m / m.factorial)) by ring]
      gcongr
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hK u hu) (bound m u hu) (norm_nonneg _) hK0)
    have hcont : ∀ m, ContinuousOn (a m) (Icc (0 : ℝ) 1) := fun m => by
      cases m with
      | zero => simpa [funext a0] using continuousOn_const
      | succ m => exact fun u hu => (ad m u hu).continuousWithinAt
    have hder := hasDerivWithinAt_tsum ((maj ‖z‖ (norm_nonneg z)).mul_left (‖z‖ * K))
      (f := fun m u => z ^ (m + 1) • a (m + 1) u) (f' := b)
      (fun m u hu => (ad m u hu).const_smul (z ^ (m + 1))) hb
      (fun m => ((hω.continuousOn_mat.mul (hcont m)).const_smul (z ^ (m + 1))))
      (fun u hu => (summable_nat_add_iff 1).2 (hsum z u hu)) hs
    have hval : ∑' m, b m s = z • (mat W (ω s) * ∑' m, z ^ m • a m s) := by
      refine Eq.trans ?_ (congrArg (z • ·) ((hsum z s hs).tsum_mul_left (mat W (ω s))))
      refine Eq.trans ?_ (((hsum z s hs).mul_left (mat W (ω s))).tsum_const_smul z)
      exact tsum_congr fun m => by simp only [b, mul_smul_comm, smul_smul, pow_succ']
    refine ((hder.const_add 1).congr_deriv hval).congr_of_mem (fun u hu => ?_) hs
    rw [(hsum z u hu).tsum_eq_zero_add, pow_zero, one_smul, a0]
    rfl

end Space

end Canon.LinearExpansion
