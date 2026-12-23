/-
Solutions of a first order difference equation as infinite products, and their regularised
products along the integers.
-/
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# Step solutions

Let `B` take values in a commutative Banach algebra and be `exp (-a / z ^ 2 + O(z⁻³))` at infinity.
For a step `ω` that is not a non-positive real the product of the `B (s + n ω)`, `n ≥ 0`, is a
meromorphic solution `Φ` of `Φ s = B s * Φ (s + ω)`.  As `Φ (s + m) = exp (κ / m + O(m⁻²))` with
`κ = -a / ω`, the product of the `Φ (s + m)`, `m ≥ 1`, regularised by `exp (-κ / m)`, is a
meromorphic solution `Ψ` of `Ψ s = Φ (s + 1) * Ψ (s + 1)`.

## Main definitions

* `QuantumGroup.GTL.IsStep B L a F`
* `QuantumGroup.GTL.stepSolution`, `QuantumGroup.GTL.regStepSolution`

## Main results

* `QuantumGroup.GTL.IsStep.meromorphicAt_stepSolution`
* `QuantumGroup.GTL.IsStep.stepSolution_eq`
* `QuantumGroup.GTL.IsStep.meromorphicAt_regStepSolution`
* `QuantumGroup.GTL.IsStep.regStepSolution_eq`
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]

/-- The function `B` is meromorphic, an analytic unit off `F`, and `exp (-L)` at infinity with
`L z = a / z ^ 2 + O(z⁻³)` analytic. -/
structure IsStep (B L : ℂ → R) (a : R) (F : Finset ℂ) : Prop where
  /-- It is meromorphic. -/
  meromorphic : ∀ z, MeromorphicAt B z
  /-- It is analytic off `F`. -/
  analytic : ∀ z ∉ F, AnalyticAt ℂ B z
  /-- Its values off `F` are units. -/
  isUnit : ∀ z ∉ F, IsUnit (B z)
  /-- Its logarithm at infinity. -/
  atInfty : ∃ r C : ℝ, ∀ z : ℂ, r < ‖z‖ → z ∉ F ∧ AnalyticAt ℂ L z ∧
    B z = NormedSpace.exp (-(L z)) ∧ ‖L z - (z ^ 2)⁻¹ • a‖ ≤ C * (‖z‖ ^ 3)⁻¹

/-- The product of the `B (s + n ω)`, `n ≥ 0`. -/
def stepSolution (B : ℂ → R) (ω : ℂ) (s : ℂ) : R :=
  limUnder atTop fun N => ∏ n ∈ range N, B (s + n * ω)

/-- The product of the step solutions at `s + m`, `m ≥ 1`, regularised by `exp (-κ / m)`. -/
def regStepSolution (B : ℂ → R) (ω : ℂ) (κ : R) (s : ℂ) : R :=
  limUnder atTop fun N : ℕ => NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • κ) *
    ∏ m ∈ range N, (stepSolution B ω (s + ((m : ℂ) + 1)) *
      NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ)))

/-- The points at which all factors of the step solution are regular. -/
def stepSet (F : Finset ℂ) (ω : ℂ) : Set ℂ := {s | ∀ n : ℕ, s + n * ω ∉ F}

/-- The points at which all factors of the regularised product are regular. -/
def regStepSet (F : Finset ℂ) (ω : ℂ) : Set ℂ :=
  {s | ∀ n m : ℕ, s + ((m : ℂ) + 1) + n * ω ∉ F}

variable {F : Finset ℂ} {ω : ℂ}

/-- A step that is not a non-positive real makes an angle with the negative half line. -/
theorem exists_mul_le_norm_add_mul (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) :
    ∃ c > 0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → c * (x + y) ≤ ‖(x : ℂ) + y * ω‖ := by
  obtain ⟨t₀, ⟨ht0, ht1⟩, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (zero_le_one' ℝ))
    (show ContinuousOn (fun t : ℝ => ‖(t : ℂ) + ((1 - t : ℝ) : ℂ) * ω‖) (Set.Icc 0 1) by fun_prop)
  refine ⟨‖(t₀ : ℂ) + ((1 - t₀ : ℝ) : ℂ) * ω‖, norm_pos_iff.2 fun h => ?_,
    fun x y hx hy => ?_⟩
  · rcases ht1.eq_or_lt with rfl | h1
    · simp at h
    · refine hω (-t₀ / (1 - t₀)) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) ?_
      have hne : ((1 - t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 h1).ne'
      push_cast at hne h ⊢
      rw [eq_div_iff hne]
      linear_combination h
  · rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg _
    · have hm := hmin (show x / (x + y) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨div_nonneg hx h.le, div_le_one_of_le₀ (le_add_of_nonneg_right hy) h.le⟩)
      rw [Set.mem_ofPred_eq] at hm
      refine (mul_le_mul_of_nonneg_right hm h.le).trans_eq ?_
      have hne : (x : ℂ) + y ≠ 0 := by exact_mod_cast h.ne'
      rw [mul_comm]
      conv_lhs => arg 1; rw [← Real.norm_of_nonneg h.le, ← Complex.norm_real]
      rw [← norm_mul]
      congr 1
      push_cast
      field_simp
      ring

/-- A set whose complement meets every ball in a finite set holds near every point, off it. -/
theorem eventually_imp_mem_of_finite {E : Set ℂ} (h : ∀ ρ : ℝ, (Eᶜ ∩ Metric.ball 0 ρ).Finite)
    (x : ℂ) : ∀ᶠ y in 𝓝 x, y ≠ x → y ∈ E := by
  have h1 : Metric.ball (0 : ℂ) (‖x‖ + 1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simp)
  have h2 := ((h (‖x‖ + 1)).subset (Set.sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
    (show x ∈ ((Eᶜ ∩ Metric.ball 0 (‖x‖ + 1)) \ {x})ᶜ by simp)
  filter_upwards [h1, h2] with y hy1 hy2 hne
  by_contra hy
  exact hy2 ⟨⟨hy, hy1⟩, by simpa using hne⟩

/-- Off the step set, boundedly many translates occur on a bounded set. -/
theorem finite_compl_stepSet (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) (ρ : ℝ) :
    ((stepSet F ω)ᶜ ∩ Metric.ball 0 ρ).Finite := by
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  refine (F.finite_toSet.biUnion fun p _ =>
    (range (⌈(‖p‖ + ρ) / c⌉₊ + 1)).finite_toSet.image fun n : ℕ => p - n * ω).subset ?_
  rintro s ⟨hs, hsρ⟩
  simp only [stepSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hs
  obtain ⟨n, hn⟩ := hs
  refine Set.mem_biUnion hn ⟨n, ?_, by ring⟩
  have h1 : c * n ≤ ‖(n : ℂ) * ω‖ := by simpa using hcone 0 n le_rfl n.cast_nonneg
  have h2 := norm_sub_le (s + n * ω) s
  rw [add_sub_cancel_left] at h2
  rw [Metric.mem_ball, dist_zero_right] at hsρ
  simp only [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  exact_mod_cast ((le_div_iff₀' hc).2 (by linarith) : (n : ℝ) ≤ _).trans (Nat.le_ceil _)

/-- Off the regular set, boundedly many translates occur on a bounded set. -/
theorem finite_compl_regStepSet (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) (ρ : ℝ) :
    ((regStepSet F ω)ᶜ ∩ Metric.ball 0 ρ).Finite := by
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  refine (F.finite_toSet.biUnion fun p _ => ((range (⌈(‖p‖ + ρ) / c⌉₊ + 1)) ×ˢ
    (range (⌈(‖p‖ + ρ) / c⌉₊ + 1))).finite_toSet.image
      fun q : ℕ × ℕ => p - ((q.2 : ℂ) + 1) - q.1 * ω).subset ?_
  rintro s ⟨hs, hsρ⟩
  simp only [regStepSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hs
  obtain ⟨n, m, hn⟩ := hs
  refine Set.mem_biUnion hn ⟨(n, m), ?_, by ring⟩
  have h1 : c * ((m + 1 : ℝ) + n) ≤ ‖((m : ℂ) + 1) + n * ω‖ := by
    simpa using hcone (m + 1) n (by positivity) n.cast_nonneg
  have h2 := norm_sub_le (s + ((m : ℂ) + 1) + n * ω) s
  rw [add_assoc, add_sub_cancel_left, ← add_assoc] at h2
  rw [Metric.mem_ball, dist_zero_right] at hsρ
  have hb : (m + 1 : ℝ) + n ≤ ⌈(‖s + ((m : ℂ) + 1) + n * ω‖ + ρ) / c⌉₊ :=
    ((le_div_iff₀' hc).2 (by linarith)).trans (Nat.le_ceil _)
  simp only [Finset.mem_coe, mem_product, mem_range, Nat.lt_succ_iff]
  constructor <;> rify <;> linarith [n.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]

/-- The step set is open. -/
theorem isOpen_stepSet (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) : IsOpen (stepSet F ω) :=
  isOpen_iff_eventually.2 fun x hx =>
    (eventually_imp_mem_of_finite (finite_compl_stepSet hω F) x).mono fun y hy => by
      by_cases h : y = x
      exacts [h ▸ hx, hy h]

/-- The regular set is open. -/
theorem isOpen_regStepSet (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) :
    IsOpen (regStepSet F ω) :=
  isOpen_iff_eventually.2 fun x hx =>
    (eventually_imp_mem_of_finite (finite_compl_regStepSet hω F) x).mono fun y hy => by
      by_cases h : y = x
      exacts [h ▸ hx, hy h]

/-- Near every point, other points lie in the step set. -/
theorem eventually_mem_stepSet (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) (x : ℂ) :
    ∀ᶠ s in 𝓝[≠] x, s ∈ stepSet F ω :=
  eventually_nhdsWithin_iff.2 (eventually_imp_mem_of_finite (finite_compl_stepSet hω F) x)

/-- Near every point, other points lie in the regular set. -/
theorem eventually_mem_regStepSet (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) (x : ℂ) :
    ∀ᶠ s in 𝓝[≠] x, s ∈ regStepSet F ω :=
  eventually_nhdsWithin_iff.2 (eventually_imp_mem_of_finite (finite_compl_regStepSet hω F) x)

/-- The step set holds outside a discrete set. -/
theorem stepSet_mem_codiscrete (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) :
    stepSet F ω ∈ codiscrete ℂ :=
  mem_codiscrete.2 fun x => disjoint_principal_right.2 <| by
    simpa [compl_compl] using eventually_mem_stepSet hω F x

/-- The regular set holds outside a discrete set. -/
theorem regStepSet_mem_codiscrete (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (F : Finset ℂ) :
    regStepSet F ω ∈ codiscrete ℂ :=
  mem_codiscrete.2 fun x => disjoint_principal_right.2 <| by
    simpa [compl_compl] using eventually_mem_regStepSet hω F x

/-- The step set is invariant under the step. -/
theorem add_mem_stepSet {s : ℂ} (hs : s ∈ stepSet F ω) : s + ω ∈ stepSet F ω := fun n => by
  simpa [add_assoc, add_mul, add_comm ω] using hs (n + 1)

/-- The integer translates of a regular point lie in the step set. -/
theorem add_natCast_mem_stepSet {s : ℂ} (hs : s ∈ regStepSet F ω) (m : ℕ) :
    s + ((m : ℂ) + 1) ∈ stepSet F ω := fun n => hs n m

/-- The regular set is invariant under translation by one. -/
theorem add_one_mem_regStepSet {s : ℂ} (hs : s ∈ regStepSet F ω) : s + 1 ∈ regStepSet F ω :=
  fun n m => by
    have := hs n (m + 1)
    push_cast at this
    convert this using 2
    ring

/-- A product of meromorphic functions with values in a Banach algebra is meromorphic. -/
theorem meromorphicAt_prod_range {f : ℕ → ℂ → R} {x : ℂ} (N : ℕ)
    (h : ∀ n < N, MeromorphicAt (f n) x) :
    MeromorphicAt (fun z => ∏ n ∈ range N, f n z) x := by
  induction N with
  | zero => simpa using MeromorphicAt.const (1 : R) x
  | succ N ih =>
    simp only [prod_range_succ, ← smul_eq_mul]
    exact (ih fun n hn => h n (hn.trans N.lt_succ_self)).fun_smul (h N N.lt_succ_self)

variable [CompleteSpace R]

/-- Products of analytic units whose deviations from one are summable, locally uniformly, converge
to analytic units. -/
theorem tendsto_analyticAt_isUnit_prod {U : Set ℂ} (hU : IsOpen U) {b : ℕ → ℂ → R}
    (ha : ∀ n, ∀ u ∈ U, AnalyticAt ℂ (b n) u) (hu : ∀ n, ∀ u ∈ U, IsUnit (b n u))
    (hb : ∀ r : ℝ, ∃ (M : ℕ) (K : ℝ), ∀ n, M ≤ n → ∀ u : ℂ, ‖u‖ ≤ r → u ∈ U →
      ‖b n u - 1‖ ≤ K * (((n : ℝ) + 1) ^ 2)⁻¹) :
    ∀ u ∈ U, Tendsto (fun N => ∏ n ∈ range N, b n u) atTop
        (𝓝 (limUnder atTop fun N => ∏ n ∈ range N, b n u)) ∧
      AnalyticAt ℂ (fun v => limUnder atTop fun N => ∏ n ∈ range N, b n v) u ∧
      IsUnit (limUnder atTop fun N => ∏ n ∈ range N, b n u) := by
  intro u₀ hu₀
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU u₀ hu₀
  obtain ⟨M, K, hK⟩ := hb (‖u₀‖ + r)
  have hcpt : ∀ n, ∃ B, ∀ u ∈ Metric.closedBall u₀ (r / 2), ‖b n u - 1‖ ≤ B := fun n =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun u hu' =>
      ((ha n u (hsub (Metric.closedBall_subset_ball (half_lt_self hr) hu'))).continuousAt.sub
        continuousAt_const).continuousWithinAt
  choose B hB using hcpt
  set ε : ℕ → ℝ := fun n => if M ≤ n then |K| * (((n : ℝ) + 1) ^ 2)⁻¹ else B n
  have hε : Summable ε := by
    have h0 : Summable fun n : ℕ => |K| * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      refine Summable.mul_left |K| ?_
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine h0.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    simp only [ε, if_pos hn, norm_mul, norm_abs_eq_norm, Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (((n : ℝ) + 1) ^ 2)⁻¹ by positivity)]
  have hbε : ∀ n, ∀ u ∈ Metric.ball u₀ (r / 2), ‖b n u - 1‖ ≤ ε n := fun n u hu' => by
    simp only [ε]
    split_ifs with hn
    · have h := norm_le_norm_add_norm_sub' u u₀
      rw [Metric.mem_ball, dist_eq_norm] at hu'
      refine (hK n hn u (by linarith) (hsub (Metric.mem_ball.2 ?_))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      rw [dist_eq_norm]
      linarith
    · exact hB n u (Metric.ball_subset_closedBall hu')
  obtain ⟨G, hG⟩ := exists_tendstoUniformlyOn_prod hε hbε
  have heq : ∀ u ∈ Metric.ball u₀ (r / 2), (limUnder atTop fun N => ∏ n ∈ range N, b n u) = G u :=
    fun u hu' => (hG.tendsto_at hu').limUnder_eq
  have hmem := Metric.mem_ball_self (x := u₀) (half_pos hr)
  have hsub' := (Metric.ball_subset_ball (half_le_self hr.le)).trans hsub
  refine ⟨(heq u₀ hmem).symm ▸ hG.tendsto_at hmem, ?_, ?_⟩
  · refine DifferentiableOn.analyticAt ?_ (Metric.ball_mem_nhds u₀ (half_pos hr))
    exact (hG.congr_right fun u hu' => (heq u hu').symm).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N v hv => (Finset.analyticAt_fun_prod _ fun n _ =>
        ha n v (hsub' hv)).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
  · rw [heq u₀ hmem]
    exact isUnit_of_tendsto_prod (fun n => hu n u₀ hu₀) (Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => hbε n u₀ hmem) hε) (hG.tendsto_at hmem)

variable {B L : ℂ → R} {a : R}

/-- The factors of the step solution are near one, uniformly on bounded sets. -/
theorem IsStep.exists_factor_bound (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) (r : ℝ) :
    ∃ (M : ℕ) (K : ℝ), ∀ n, M ≤ n → ∀ u : ℂ, ‖u‖ ≤ r →
      ‖B (u + n * ω) - 1‖ ≤ K * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  obtain ⟨r₀, C, hr₀⟩ := h.atInfty
  obtain ⟨C', δ, hδ, hC', he⟩ := exists_norm_exp_sub_one_le (R := R)
  set A : ℝ := ‖a‖ + |C|
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max (4 * |r| / c) (4 * max r₀ 1 / c))
    (max (4 * A / c / δ) 1))
  refine ⟨M, C' * (A * (16 / c ^ 2)), fun n hn u hu => ?_⟩
  have hn' : max (max (4 * |r| / c) (4 * max r₀ 1 / c)) (max (4 * A / c / δ) 1) ≤ n :=
    hM.trans (Nat.cast_le.2 hn)
  simp only [max_le_iff] at hn'
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn'
  rw [div_le_iff₀ hc] at hn1 hn2
  rw [div_le_iff₀ hδ, div_le_iff₀ hc] at hn3
  have hz : c * ((n : ℝ) + 1) / 4 ≤ ‖u + n * ω‖ ∧ r₀ < ‖u + n * ω‖ ∧ 1 ≤ ‖u + n * ω‖ := by
    have h1 : c * n ≤ ‖(n : ℂ) * ω‖ := by simpa using hcone 0 n le_rfl n.cast_nonneg
    have h2 := norm_sub_le (u + n * ω) u
    rw [add_sub_cancel_left] at h2
    have := hu.trans (le_abs_self r)
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [le_max_left r₀ 1, le_max_right r₀ 1, mul_le_mul_of_nonneg_left hn4 hc.le]
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨-, -, hB, hL⟩ := hr₀ _ hz2
  have hLn : ‖L (u + n * ω)‖ ≤ A * (‖u + n * ω‖ ^ 2)⁻¹ := by
    refine (norm_le_norm_sub_add _ (((u + n * ω) ^ 2)⁻¹ • a)).trans ?_
    rw [norm_smul, norm_inv, norm_pow, add_mul, add_comm, mul_comm (‖u + n * ω‖ ^ 2)⁻¹ ‖a‖]
    refine add_le_add_right (hL.trans (mul_le_mul (le_abs_self C) ?_ (by positivity)
      (abs_nonneg C))) _
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hz3 (by norm_num))
  have hA : 0 ≤ A := by positivity
  have hsmall : ‖-L (u + n * ω)‖ ≤ δ := by
    rw [norm_neg]
    refine hLn.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hz1.trans (le_self_pow₀ hz3 two_ne_zero)) hδ.le]
  rw [hB]
  refine (he _ hsmall).trans ?_
  rw [norm_neg, mul_assoc C', mul_assoc A]
  refine mul_le_mul_of_nonneg_left (hLn.trans (mul_le_mul_of_nonneg_left ?_ hA)) hC'
  rw [show 16 / c ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ = ((c * ((n : ℝ) + 1) / 4) ^ 2)⁻¹ by
    field_simp; ring]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz1 2)

/-- The products of the `B (s + n ω)` converge on the step set to analytic units. -/
theorem IsStep.stepSolution_spec (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ stepSet F ω) :
    Tendsto (fun N => ∏ n ∈ range N, B (s + n * ω)) atTop (𝓝 (stepSolution B ω s)) ∧
      AnalyticAt ℂ (stepSolution B ω) s ∧ IsUnit (stepSolution B ω s) :=
  tendsto_analyticAt_isUnit_prod (b := fun (n : ℕ) v => B (v + n * ω)) (isOpen_stepSet hω F)
    (fun n u hu => (h.analytic _ (hu n)).comp_of_eq (f := fun v : ℂ => v + n * ω) (by fun_prop) rfl)
    (fun n u hu => h.isUnit _ (hu n))
    (fun r => (h.exists_factor_bound hω r).imp fun _ hM => hM.imp fun _ hK n hn u hu _ =>
      hK n hn u hu) s hs

/-- The products of the `B (s + n ω)` converge on the step set. -/
theorem IsStep.tendsto_stepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ stepSet F ω) :
    Tendsto (fun N => ∏ n ∈ range N, B (s + n * ω)) atTop (𝓝 (stepSolution B ω s)) :=
  (h.stepSolution_spec hω hs).1

/-- The step solution is analytic on the step set. -/
theorem IsStep.analyticAt_stepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ stepSet F ω) : AnalyticAt ℂ (stepSolution B ω) s :=
  (h.stepSolution_spec hω hs).2.1

/-- The step solution has unit values on the step set. -/
theorem IsStep.isUnit_stepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ stepSet F ω) : IsUnit (stepSolution B ω s) :=
  (h.stepSolution_spec hω hs).2.2

/-- **The difference equation** of the step solution. -/
theorem IsStep.stepSolution_eq (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ stepSet F ω) : stepSolution B ω s = B s * stepSolution B ω (s + ω) := by
  refine tendsto_nhds_unique ((h.tendsto_stepSolution hω hs).comp (tendsto_add_atTop_nat 1))
    (((h.tendsto_stepSolution hω (add_mem_stepSet hs)).const_mul (B s)).congr fun N => ?_)
  simp only [Function.comp_apply, prod_range_succ', Nat.cast_zero, zero_mul, add_zero]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun n _ => ?_
  push_cast
  ring_nf

/-- Several steps of the difference equation. -/
theorem IsStep.stepSolution_eq_prod_mul (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    {s : ℂ} (hs : s ∈ stepSet F ω) (N : ℕ) :
    s + N * ω ∈ stepSet F ω ∧
      stepSolution B ω s = (∏ n ∈ range N, B (s + n * ω)) * stepSolution B ω (s + N * ω) := by
  induction N with
  | zero => simp [hs]
  | succ N ih =>
    have e : s + ((N + 1 : ℕ) : ℂ) * ω = s + N * ω + ω := by push_cast; ring
    rw [e, prod_range_succ, mul_assoc, ← h.stepSolution_eq hω ih.1]
    exact ⟨add_mem_stepSet ih.1, ih.2⟩

/-- **The step solution is meromorphic.** -/
theorem IsStep.meromorphicAt_stepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    (x : ℂ) : MeromorphicAt (stepSolution B ω) x := by
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ∀ p ∈ F, ‖p‖ ≤ ρ :=
    ⟨∑ p ∈ F, ‖p‖, fun p hp => single_le_sum (f := fun p => ‖p‖) (fun _ _ => norm_nonneg _) hp⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖x‖ + ρ) / c)
  have hmem : x + N * ω ∈ stepSet F ω := fun n hn => by
    rw [div_lt_iff₀ hc] at hN
    have h1 : c * (N + n : ℝ) ≤ ‖((N + n : ℕ) : ℂ) * ω‖ := by
      simpa using hcone 0 (N + n : ℕ) le_rfl (Nat.cast_nonneg _)
    have h2 := norm_sub_le (x + N * ω + n * ω) x
    rw [show x + N * ω + n * ω - x = ((N + n : ℕ) : ℂ) * ω by push_cast; ring] at h2
    nlinarith [hρ _ hn, n.cast_nonneg (α := ℝ), mul_nonneg hc.le (n.cast_nonneg (α := ℝ))]
  have hm : MeromorphicAt (fun s => (∏ n ∈ range N, B (s + n * ω)) •
      stepSolution B ω (s + N * ω)) x :=
    (meromorphicAt_prod_range N fun n _ => (h.meromorphic _).comp_analyticAt
      (g := fun s : ℂ => s + n * ω) (by fun_prop)).fun_smul
      ((h.analyticAt_stepSolution hω hmem).comp_of_eq (f := fun s : ℂ => s + N * ω)
        (by fun_prop) rfl).meromorphicAt
  exact hm.congr ((eventually_mem_stepSet hω F x).mono fun s hs =>
    ((h.stepSolution_eq_prod_mul hω hs N).2.trans (smul_eq_mul _ _).symm).symm)

/-- A bound for sums of inverse cubes. -/
theorem sum_range_inv_cube_le {y : ℝ} (hy : 2 ≤ y) (N : ℕ) :
    ∑ n ∈ range N, ((y + n) ^ 3)⁻¹ ≤ 4 * (y ^ 2)⁻¹ := by
  refine (sum_le_sum fun n _ => ?_).trans ((le_of_eq (mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left (sum_range_inv_sq_le (c := y - 1) (x := fun n => (y + n) ^ 2)
      (by linarith) N fun n _ => ?_) (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ y))).trans ?_))
  · rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [pow_succ' (y + n) 2]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n.cast_nonneg) (by positivity)
  · nlinarith [sq_nonneg (y + n)]
  · rw [← div_eq_inv_mul, div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith

/-- **The logarithm of the step solution.**  Where `‖w + n ω‖ ≥ c (y + n)`, the sums of
`L (w + n ω)` are `a / ω` times `1 / w - 1 / (w + N ω)` up to `O(y⁻²)`. -/
theorem IsStep.exists_log_bound (h : IsStep B L a F) (hω0 : ω ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ Y K : ℝ, 2 ≤ Y ∧ ∀ (w : ℂ) (y : ℝ), Y ≤ y →
      (∀ n : ℕ, c * (y + n) ≤ ‖w + n * ω‖) → ∀ N : ℕ,
        (∏ n ∈ range N, B (w + n * ω) = NormedSpace.exp (-∑ n ∈ range N, L (w + n * ω))) ∧
          ‖∑ n ∈ range N, L (w + n * ω) - (ω⁻¹ * (w⁻¹ - (w + N * ω)⁻¹)) • a‖ ≤
            K * (y ^ 2)⁻¹ := by
  obtain ⟨r₀, C, hr₀⟩ := h.atInfty
  refine ⟨max 2 ((r₀ + 1) / c), (|C| + ‖ω‖ * ‖a‖) / c ^ 3 * 4, le_max_left _ _,
    fun w y hy hw N => ?_⟩
  simp only [max_le_iff, div_le_iff₀ hc] at hy
  have hz : ∀ n : ℕ, r₀ < ‖w + n * ω‖ := fun n => by
    have := hw n
    nlinarith [n.cast_nonneg (α := ℝ)]
  refine ⟨?_, ?_⟩
  · rw [← sum_neg_distrib, cexp_sum]
    exact prod_congr rfl fun n _ => (hr₀ _ (hz n)).2.2.1
  set z : ℕ → ℂ := fun n => w + n * ω
  have hpos : ∀ n : ℕ, 0 < c * (y + n) := fun n => mul_pos hc (by linarith [n.cast_nonneg (α := ℝ)])
  have hne : ∀ n, z n ≠ 0 := fun n => norm_pos_iff.1 ((hpos n).trans_le (hw n))
  have hterm : ∀ n, ‖L (z n) - (ω⁻¹ * ((z n)⁻¹ - (z (n + 1))⁻¹)) • a‖ ≤
      (|C| + ‖ω‖ * ‖a‖) / c ^ 3 * ((y + n) ^ 3)⁻¹ := by
    intro n
    have hsucc : z (n + 1) = z n + ω := by simp only [z]; push_cast; ring
    have e : ω⁻¹ * ((z n)⁻¹ - (z (n + 1))⁻¹) = ((z n) ^ 2)⁻¹ - ω / ((z n) ^ 2 * z (n + 1)) := by
      have h1 := hne (n + 1)
      rw [hsucc] at h1 ⊢
      field_simp [hne n]
      ring
    rw [e, sub_smul, ← sub_add]
    refine (norm_add_le _ _).trans ?_
    rw [add_div, add_mul]
    have hcy : (c ^ 3)⁻¹ * ((y + n) ^ 3)⁻¹ = ((c * (y + n)) ^ 3)⁻¹ := by rw [mul_pow, mul_inv]
    refine add_le_add ?_ ?_
    · refine (hr₀ _ (hz n)).2.2.2.trans ?_
      rw [div_eq_mul_inv, mul_assoc, hcy]
      exact mul_le_mul (le_abs_self C) (inv_anti₀ (by have := hpos n; positivity)
        (pow_le_pow_left₀ (hpos n).le (hw n) 3)) (by positivity) (abs_nonneg C)
    · rw [norm_smul, norm_div, norm_mul, norm_pow, div_eq_mul_inv (‖ω‖ * ‖a‖), mul_assoc, hcy,
        div_eq_mul_inv, mul_right_comm]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by have := hpos n; positivity) ?_)
        (by positivity)
      rw [pow_succ]
      refine mul_le_mul (pow_le_pow_left₀ (hpos n).le (hw n) 2) ?_ (hpos n).le (by positivity)
      exact (mul_le_mul_of_nonneg_left (by push_cast; linarith) hc.le).trans (hw (n + 1))
  have htel : (ω⁻¹ * (w⁻¹ - (w + N * ω)⁻¹)) • a =
      ∑ n ∈ range N, (ω⁻¹ * ((z n)⁻¹ - (z (n + 1))⁻¹)) • a := by
    rw [← sum_smul, ← mul_sum, sum_range_sub']
    simp [z]
  rw [htel, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hterm n).trans ?_)
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_range_inv_cube_le hy.1 N) (by positivity)

/-- The factors of the regularised product are near one, uniformly on bounded sets. -/
theorem IsStep.exists_regFactor_bound (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    (r : ℝ) :
    ∃ (M : ℕ) (K : ℝ), ∀ m, M ≤ m → ∀ u : ℂ, ‖u‖ ≤ r → u ∈ regStepSet F ω →
      ‖stepSolution B ω (u + ((m : ℂ) + 1)) *
        NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a))) - 1‖ ≤ K * (((m : ℝ) + 1) ^ 2)⁻¹ := by
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  have hω0 : ω ≠ 0 := fun h0 => hω 0 le_rfl (by simp [h0])
  obtain ⟨Y, K, hY, hlog⟩ := h.exists_log_bound hω0 (half_pos hc)
  obtain ⟨C', δ, hδ, hC', he⟩ := exists_norm_exp_sub_one_le (R := R)
  set K' := |K| + ‖ω‖⁻¹ * ‖a‖ * (2 * |r| / c) with hK'
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max (2 * |r| / c) Y) (2 * K' / δ))
  refine ⟨M, C' * K', fun m hm u hu hur => ?_⟩
  set y : ℝ := (m : ℝ) + 1 with hy
  have hm' := hM.trans (Nat.cast_le.2 hm)
  simp only [max_le_iff] at hm'
  obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hm'
  rw [div_le_iff₀ hc] at hm1
  rw [div_le_iff₀ hδ] at hm3
  have hy1 : 1 ≤ y := le_add_of_nonneg_left m.cast_nonneg
  set w : ℂ := u + ((m : ℂ) + 1)
  have hw : ∀ n : ℕ, c / 2 * (y + n) ≤ ‖w + n * ω‖ := fun n => by
    have h1 : c * (y + n) ≤ ‖((m : ℂ) + 1) + n * ω‖ := by
      simpa [hy] using hcone y n (by positivity) n.cast_nonneg
    have h2 := norm_sub_le (w + n * ω) u
    rw [show w + n * ω - u = ((m : ℂ) + 1) + n * ω by simp only [w]; ring] at h2
    nlinarith [hu.trans (le_abs_self r), n.cast_nonneg (α := ℝ)]
  -- the exponents of the partial products, corrected by the regularising term
  set e : ℕ → R := fun N => -(∑ n ∈ range N, L (w + n * ω)) + -(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a))
  set β : ℕ → ℝ := fun N => K' * (y ^ 2)⁻¹ + ‖ω‖⁻¹ * ‖a‖ * ‖w + N * ω‖⁻¹
  have hK'0 : 0 ≤ K' := by positivity
  have heb : ∀ N, ‖e N‖ ≤ β N := by
    intro N
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by
      have := hw 0
      simp only [Nat.cast_zero, add_zero, zero_mul] at this
      exact lt_of_lt_of_le (by positivity) this)
    have he' : e N = -(∑ n ∈ range N, L (w + n * ω) - (ω⁻¹ * (w⁻¹ - (w + N * ω)⁻¹)) • a) +
        ((ω⁻¹ * (((m : ℂ) + 1)⁻¹ - w⁻¹)) • a + (ω⁻¹ * (w + N * ω)⁻¹) • a) := by
      simp only [e, smul_neg, neg_neg, smul_smul]
      module
    have hdiff : ‖((m : ℂ) + 1)⁻¹ - w⁻¹‖ ≤ 2 * |r| / c * (y ^ 2)⁻¹ := by
      have hm0 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have hnm : ‖(m : ℂ) + 1‖ = y := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      rw [inv_sub_inv hm0 hw0, norm_div, norm_mul, hnm,
        show ‖w - ((m : ℂ) + 1)‖ = ‖u‖ by simp [w], div_le_iff₀ (by positivity)]
      have h0 := hw 0
      simp only [Nat.cast_zero, add_zero, zero_mul] at h0
      refine (hu.trans (le_abs_self r)).trans ?_
      calc |r| = 2 * |r| / c * (y ^ 2)⁻¹ * (y * (c / 2 * y)) := by field_simp
        _ ≤ _ := by gcongr
    rw [he']
    refine (norm_add_le _ _).trans ((add_le_add (le_of_eq (norm_neg _))
      (norm_add_le _ _)).trans ?_)
    rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_inv, norm_inv]
    refine (add_le_add ((hlog w y (hm2.trans (le_add_of_nonneg_right zero_le_one)) hw N).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))) (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity))
          (norm_nonneg a)) le_rfl)).trans_eq ?_
    simp only [β, hK']
    ring
  have hβ : Tendsto β atTop (𝓝 (K' * (y ^ 2)⁻¹)) := by
    have h0 : Tendsto (fun N : ℕ => ‖w + N * ω‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono hw
        ((tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop).const_mul_atTop
          (half_pos hc)))
    simpa using (h0.const_mul (‖ω‖⁻¹ * ‖a‖)).const_add (K' * (y ^ 2)⁻¹)
  have hlt : K' * (y ^ 2)⁻¹ < δ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hy1 two_ne_zero) hδ.le]
  have hlim := ((h.tendsto_stepSolution hω (add_natCast_mem_stepSet hur m)).mul_const
    (NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a))))).sub_const 1
  have hfin := le_of_tendsto_of_tendsto hlim.norm (hβ.const_mul C')
    ((hβ.eventually (eventually_lt_nhds hlt)).mono fun N hN => ?_)
  · exact hfin.trans_eq (mul_assoc _ _ _).symm
  · show ‖(∏ n ∈ range N, B (w + n * ω)) * _ - 1‖ ≤ _
    rw [(hlog w y (hm2.trans (le_add_of_nonneg_right zero_le_one)) hw N).1, ← cexp_add]
    exact (he _ ((heb N).trans hN.le)).trans (mul_le_mul_of_nonneg_left (heb N) hC')

/-- The regularised products converge on the regular set to analytic units. -/
theorem IsStep.regStepSolution_spec (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ regStepSet F ω) :
    Tendsto (fun N : ℕ => NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • -(ω⁻¹ • a)) *
        ∏ m ∈ range N, (stepSolution B ω (s + ((m : ℂ) + 1)) *
          NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a)))))
        atTop (𝓝 (regStepSolution B ω (-(ω⁻¹ • a)) s)) ∧
      AnalyticAt ℂ (regStepSolution B ω (-(ω⁻¹ • a))) s ∧
      IsUnit (regStepSolution B ω (-(ω⁻¹ • a)) s) := by
  have hspec := tendsto_analyticAt_isUnit_prod (b := fun (m : ℕ) v =>
      stepSolution B ω (v + ((m : ℂ) + 1)) * NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a))))
    (isOpen_regStepSet hω F)
    (fun m u hu => ((h.analyticAt_stepSolution hω (add_natCast_mem_stepSet hu m)).comp_of_eq
      (f := fun v : ℂ => v + ((m : ℂ) + 1)) (by fun_prop) rfl).mul analyticAt_const)
    (fun m u hu => (h.isUnit_stepSolution hω (add_natCast_mem_stepSet hu m)).mul (isUnit_cexp _))
    (h.exists_regFactor_bound hω)
  set κ := -(ω⁻¹ • a)
  set E := NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • κ)
  have heq : ∀ v ∈ regStepSet F ω, regStepSolution B ω κ v = E * limUnder atTop fun N : ℕ =>
      ∏ m ∈ range N, (stepSolution B ω (v + ((m : ℂ) + 1)) *
        NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ))) :=
    fun v hv => ((hspec v hv).1.const_mul E).limUnder_eq
  refine ⟨(heq s hs).symm ▸ (hspec s hs).1.const_mul E, ?_, ?_⟩
  · exact (analyticAt_const.mul (hspec s hs).2.1).congr
      (eventually_of_mem ((isOpen_regStepSet hω F).mem_nhds hs) fun v hv => (heq v hv).symm)
  · rw [heq s hs]
    exact (isUnit_cexp _).mul (hspec s hs).2.2

/-- The regularised product is analytic on the regular set. -/
theorem IsStep.analyticAt_regStepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    {s : ℂ} (hs : s ∈ regStepSet F ω) :
    AnalyticAt ℂ (regStepSolution B ω (-(ω⁻¹ • a))) s :=
  (h.regStepSolution_spec hω hs).2.1

/-- The regularised product has unit values on the regular set. -/
theorem IsStep.isUnit_regStepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ regStepSet F ω) : IsUnit (regStepSolution B ω (-(ω⁻¹ • a)) s) :=
  (h.regStepSolution_spec hω hs).2.2

/-- **The difference equation** of the regularised product. -/
theorem IsStep.regStepSolution_eq (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ}
    (hs : s ∈ regStepSet F ω) :
    regStepSolution B ω (-(ω⁻¹ • a)) s =
      stepSolution B ω (s + 1) * regStepSolution B ω (-(ω⁻¹ • a)) (s + 1) := by
  set κ := -(ω⁻¹ • a)
  have h0 : Tendsto (fun N : ℕ => NormedSpace.exp (-(((N : ℂ) + 1)⁻¹ • κ))) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const κ
    simpa [NormedSpace.exp_zero, Function.comp_def] using
      (continuous_cexp.tendsto _).comp this.neg
  refine tendsto_nhds_unique ((h.regStepSolution_spec hω hs).1.comp (tendsto_add_atTop_nat 1)) ?_
  have h1 := (((h.regStepSolution_spec hω (add_one_mem_regStepSet hs)).1.const_mul
    (stepSolution B ω (s + 1))).mul h0)
  rw [mul_one] at h1
  refine h1.congr fun N => ?_
  simp only [Function.comp_apply, prod_mul_distrib]
  rw [prod_range_succ' (fun m : ℕ => stepSolution B ω (s + ((m : ℂ) + 1))), prod_range_succ]
  have hp : ∀ m : ℕ, s + (((m + 1 : ℕ) : ℂ) + 1) = s + 1 + ((m : ℂ) + 1) := fun m => by
    push_cast; ring
  simp only [hp, Nat.cast_zero, zero_add]
  ring

/-- Several steps of the difference equation. -/
theorem IsStep.regStepSolution_eq_prod_mul (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    {s : ℂ} (hs : s ∈ regStepSet F ω) (M : ℕ) :
    s + M ∈ regStepSet F ω ∧ regStepSolution B ω (-(ω⁻¹ • a)) s =
      (∏ m ∈ range M, stepSolution B ω (s + ((m : ℂ) + 1))) *
        regStepSolution B ω (-(ω⁻¹ • a)) (s + M) := by
  induction M with
  | zero => simp [hs]
  | succ M ih =>
    rw [Nat.cast_succ, ← add_assoc, prod_range_succ, mul_assoc,
      show s + ((M : ℂ) + 1) = s + M + 1 from (add_assoc _ _ _).symm,
      ← h.regStepSolution_eq hω ih.1]
    exact ⟨add_one_mem_regStepSet ih.1, ih.2⟩

/-- **The regularised product is meromorphic.** -/
theorem IsStep.meromorphicAt_regStepSolution (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    (x : ℂ) : MeromorphicAt (regStepSolution B ω (-(ω⁻¹ • a))) x := by
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ∀ p ∈ F, ‖p‖ ≤ ρ :=
    ⟨∑ p ∈ F, ‖p‖, fun p hp => single_le_sum (f := fun p => ‖p‖) (fun _ _ => norm_nonneg _) hp⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((‖x‖ + ρ) / c)
  have hmem : x + M ∈ regStepSet F ω := fun n m hn => by
    rw [div_lt_iff₀ hc] at hM
    have h1 : c * ((M + m + 1 : ℝ) + n) ≤ ‖((M : ℂ) + m + 1) + n * ω‖ := by
      simpa using hcone (M + m + 1) n (by positivity) n.cast_nonneg
    have h2 := norm_sub_le (x + M + ((m : ℂ) + 1) + n * ω) x
    rw [show x + M + ((m : ℂ) + 1) + n * ω - x = ((M : ℂ) + m + 1) + n * ω by ring] at h2
    nlinarith [hρ _ hn, n.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : MeromorphicAt (fun s => (∏ m ∈ range M, stepSolution B ω (s + ((m : ℂ) + 1))) •
      regStepSolution B ω (-(ω⁻¹ • a)) (s + M)) x :=
    (meromorphicAt_prod_range M fun m _ => (h.meromorphicAt_stepSolution hω _).comp_analyticAt
      (g := fun s : ℂ => s + ((m : ℂ) + 1)) (by fun_prop)).fun_smul
      ((h.analyticAt_regStepSolution hω hmem).comp_of_eq (f := fun s : ℂ => s + M)
        (by fun_prop) rfl).meromorphicAt
  exact hm.congr ((eventually_mem_regStepSet hω F x).mono fun s hs =>
    ((h.regStepSolution_eq_prod_mul hω hs M).2.trans (smul_eq_mul _ _).symm).symm)

end QuantumGroup.GTL
