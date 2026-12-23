/-
Regularised products and monodromy of a commutative first order difference equation.
-/
import Canon.Lemmas.QuantumGroup.GTL.BanachProduct
import Canon.Lemmas.QuantumGroup.GTL.Jet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Regularised products and monodromy

For a function `ξ` with values in a commutative Banach algebra, analytic off a finite set `P` and
equal to `1 + a / u + O(u⁻²)` at infinity, the products of `ξ (u ± n)` regularised by
`exp (± a (γ - H_N))` converge to analytic functions, and the products of `ξ (u + n)`, `|n| ≤ N`,
to a periodic one with limits `exp (∓ πi a)` at `± i∞`.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]

/-- The function is analytic off `P` and is `1 + a / u + O(u⁻²)` at infinity, analytically. -/
structure IsRegular (ξ : ℂ → R) (a : R) (P : Finset ℂ) : Prop where
  /-- It is analytic off `P`. -/
  analytic : ∀ u ∉ P, AnalyticAt ℂ ξ u
  /-- It is analytic at infinity. -/
  atInfty : ∃ φ : ℂ → R, AnalyticAt ℂ φ 0 ∧ φ 0 = 1 ∧ HasDerivAt φ a 0 ∧
    ∃ L : ℝ, ∀ u : ℂ, L < ‖u‖ → ξ u = φ u⁻¹

/-- The `n`-th factor of the regularised product with step `η`. -/
def regFactor (η : ℂ) (ξ : ℂ → R) (a : R) (n : ℕ) (u : ℂ) : R :=
  ξ (u + η * (n + 1)) * NormedSpace.exp ((-(η * (n + 1))⁻¹) • a)

/-- The partial regularised products with step `η`. -/
def regPartial (η : ℂ) (ξ : ℂ → R) (a : R) (N : ℕ) (u : ℂ) : R :=
  NormedSpace.exp ((η⁻¹ * ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) • a) *
    ∏ n ∈ range N, ξ (u + η * (n + 1))

/-- The partial regularised products with step `1` or `-1`. -/
theorem regPartial_of_sign {η : ℂ} (hη : η = 1 ∨ η = -1) (ξ : ℂ → R) (a : R) (N : ℕ) (u : ℂ) :
    regPartial η ξ a N u =
      NormedSpace.exp ((η * ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) • a) *
        ∏ n ∈ range N, ξ (u + η * (n + 1)) := by
  rcases hη with rfl | rfl <;> simp only [regPartial, inv_neg, inv_one]

/-- The regularised product. -/
def regProd (η : ℂ) (ξ : ℂ → R) (a : R) (u : ℂ) : R :=
  limUnder atTop fun N => regPartial η ξ a N u

/-- The symmetric partial products. -/
def window (ξ : ℂ → R) (N : ℕ) (u : ℂ) : R :=
  ∏ k ∈ range (2 * N + 1), ξ (u + ((k : ℂ) - N))

omit [NormedAlgebra ℂ R] in
/-- The symmetric product is the middle factor times the products to either side of it. -/
theorem window_eq_mul (ξ : ℂ → R) (N : ℕ) (u : ℂ) :
    window ξ N u = (∏ n ∈ range N, ξ (u + 1 * ((n : ℂ) + 1))) * ξ u *
      ∏ n ∈ range N, ξ (u + -1 * ((n : ℂ) + 1)) := by
  induction N with
  | zero => simp [window]
  | succ N ih =>
    have h : window ξ (N + 1) u = window ξ N u * ξ (u + 1 * ((N : ℂ) + 1)) *
        ξ (u + -1 * ((N : ℂ) + 1)) := by
      rw [window, window, show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, prod_range_succ',
        prod_range_succ]
      congr 1
      · congr 1
        · refine prod_congr rfl fun k _ => congrArg ξ ?_
          push_cast
          ring
        · congr 1
          push_cast
          ring
      · congr 1
        push_cast
        ring
    rw [h, ih, prod_range_succ, prod_range_succ]
    ring

/-- The monodromy. -/
def monodromy (ξ : ℂ → R) (u : ℂ) : R :=
  limUnder atTop fun N => window ξ N u

/-- The points all whose translates `u + η n`, `n ≥ 1`, avoid `P`. -/
def regSet (η : ℂ) (P : Finset ℂ) : Set ℂ :=
  {u | ∀ n : ℕ, u + η * (n + 1) ∉ P}

/-- The points congruent to no element of `P`. -/
def perSet (P : Finset ℂ) : Set ℂ :=
  {u | ∀ p ∈ P, ∀ n : ℤ, u ≠ p + n}

/-- The points congruent to no element of `P` form an open set. -/
theorem isOpen_perSet (P : Finset ℂ) : IsOpen (perSet P) := by
  have h : perSet P = ⋂ p ∈ P, (fun u : ℂ => u - p) ⁻¹' (Set.range ((↑) : ℤ → ℂ))ᶜ := by
    ext u
    simp only [perSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_range, not_exists]
    refine forall₂_congr fun p _ => forall_congr' fun n => ?_
    rw [ne_eq, not_iff_not]
    exact ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  rw [h]
  exact isOpen_biInter_finset fun p _ =>
    Complex.isClosed_range_intCast.isOpen_compl.preimage (by fun_prop)

/-- The points whose translates avoid `P` form an open set. -/
theorem isOpen_regSet {η : ℂ} (hη : η = 1 ∨ η = -1) (P : Finset ℂ) : IsOpen (regSet η P) := by
  have h : regSet η P = ⋂ p ∈ P, (fun u : ℂ => η * (p - u)) ⁻¹'
      (((↑) : ℤ → ℂ) '' Set.Ioi 0)ᶜ := by
    ext u
    simp only [regSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_image, Set.mem_Ioi, not_exists, not_and]
    constructor
    · intro h p hp n hn he
      refine h (n - 1).toNat ?_
      have hn' : (((n - 1).toNat : ℕ) : ℂ) + 1 = n := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [hn', he]
      rcases hη with rfl | rfl <;> simpa using hp
    · intro h n hp
      refine h _ hp (n + 1) (by omega) ?_
      rcases hη with rfl | rfl <;> push_cast <;> ring
  rw [h]
  exact isOpen_biInter_finset fun p _ =>
    (Complex.isClosedEmbedding_intCast.isClosedMap _
      (isClosed_discrete _)).isOpen_compl.preimage (by fun_prop)

/-- Points congruent to no element of `P` are regular for both signs. -/
theorem perSet_subset_regSet {η : ℂ} (hη : η = 1 ∨ η = -1) (P : Finset ℂ) :
    perSet P ⊆ regSet η P := by
  intro u hu n hn
  rcases hη with rfl | rfl
  · exact hu _ hn (-((n : ℤ) + 1)) (by push_cast; ring)
  · exact hu _ hn ((n : ℤ) + 1) (by push_cast; ring)

/-- Points congruent to no element of `P` have all translates outside `P`. -/
theorem add_intCast_notMem_of_mem_perSet {P : Finset ℂ} {u : ℂ} (hu : u ∈ perSet P) (n : ℤ) :
    u + n ∉ P := fun h => hu _ h (-n) (by push_cast; ring)

/-- The set of points congruent to no element of `P` is invariant under translation by one. -/
theorem add_one_mem_perSet {P : Finset ℂ} {u : ℂ} (hu : u ∈ perSet P) : u + 1 ∈ perSet P :=
  fun p hp n h => hu p hp (n - 1) (by push_cast; linear_combination h)

variable [CompleteSpace R] {ξ : ℂ → R} {a : R} {P : Finset ℂ} {η : ℂ}

/-- In a commutative Banach algebra the exponential turns sums into products. -/
theorem cexp_add (x y : R) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  letI := NormedAlgebra.restrictScalars ℚ ℂ R
  NormedSpace.exp_add

/-- In a commutative Banach algebra the exponential turns finite sums into products. -/
theorem cexp_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    NormedSpace.exp (∑ i ∈ s, f i) = ∏ i ∈ s, NormedSpace.exp (f i) :=
  letI := NormedAlgebra.restrictScalars ℚ ℂ R
  NormedSpace.exp_sum s f

/-- The exponential is continuous. -/
theorem continuous_cexp : Continuous (NormedSpace.exp : R → R) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

/-- Exponentials are units. -/
theorem isUnit_cexp (x : R) : IsUnit (NormedSpace.exp x) :=
  letI := NormedAlgebra.restrictScalars ℚ ℂ R
  NormedSpace.isUnit_exp x

/-- The quadratic estimate of `ξ z exp(-a/z) - 1`. -/
theorem IsRegular.exists_bound (h : IsRegular ξ a P) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ z : ℂ, L < ‖z‖ →
      ‖ξ z * NormedSpace.exp ((-z⁻¹) • a) - 1‖ ≤ C * (‖z‖ ^ 2)⁻¹ := by
  obtain ⟨φ, hφ, h0, h1, L, hL⟩ := h.atInfty
  set ψ : ℂ → R := fun t => φ t * NormedSpace.exp ((-t) • a)
  have hlin : AnalyticAt ℂ (fun t : ℂ => (-t) • a) 0 := by fun_prop
  have hψ : AnalyticAt ℂ ψ 0 :=
    hφ.mul ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hlin)
  have hψ0 : ψ 0 = 1 := by simp [ψ, h0, NormedSpace.exp_zero]
  have hψ1 : deriv ψ 0 = 0 := by
    have e1 : HasDerivAt (fun t : ℂ => NormedSpace.exp ((-t) • a)) (-a) 0 := by
      have := (hasDerivAt_exp_smul_const (𝕂 := ℂ) a (-0)).scomp (0 : ℂ) (hasDerivAt_id (0 : ℂ)).neg
      simpa [Function.comp_def, NormedSpace.exp_zero] using this
    have := h1.fun_mul e1
    rw [this.deriv]
    simp [h0, NormedSpace.exp_zero]
  have hd : AnalyticAt ℂ (dslope (dslope ψ 0) 0) 0 := analyticAt_dslope (analyticAt_dslope hψ)
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ‖dslope (dslope ψ 0) 0 t‖ ≤ ‖dslope (dslope ψ 0) 0 0‖ + 1 :=
    (hd.continuousAt.norm.eventually_lt_const (lt_add_one _)).mono fun t ht => ht.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨‖dslope (dslope ψ 0) 0 0‖ + 1, max (max L δ⁻¹) 0, by positivity, le_max_right _ _,
    fun z hz => ?_⟩
  have hzL : L < ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hz
  have hzδ : δ⁻¹ < ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hz
  have ht : dist z⁻¹ 0 < δ := by
    rw [dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hδ hzδ
  have e := sub_smul_dslope ψ 0 z⁻¹
  have e2 := sub_smul_dslope (dslope ψ 0) 0 z⁻¹
  rw [dslope_same, hψ1, sub_zero, sub_zero] at e2
  rw [hψ0, ← e2, sub_zero, smul_smul] at e
  rw [hL z hzL]
  change ‖ψ z⁻¹ - 1‖ ≤ _
  rw [← e, norm_smul, norm_mul, norm_inv, ← sq, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hball ht) (by positivity)

/-- Partial regularised products are products of the factors. -/
theorem regPartial_eq (η : ℂ) (ξ : ℂ → R) (a : R) (N : ℕ) (u : ℂ) :
    regPartial η ξ a N u =
      NormedSpace.exp ((η⁻¹ * Real.eulerMascheroniConstant) • a) *
        ∏ n ∈ range N, regFactor η ξ a n u := by
  simp only [regPartial, regFactor, prod_mul_distrib, ← cexp_sum, ← Finset.sum_smul]
  rw [mul_comm (∏ n ∈ range N, ξ _), ← mul_assoc, ← cexp_add, ← add_smul]
  congr 3
  have hsum : ∑ n ∈ range N, -(η * ((n : ℂ) + 1))⁻¹ = -(η⁻¹ * (harmonic N : ℂ)) := by
    simp only [harmonic, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    push_cast
    rw [mul_inv]
  rw [hsum]
  ring

/-- The factors are near one, uniformly on bounded sets. -/
theorem IsRegular.exists_regFactor_bound (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) (r : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ u : ℂ, ‖u‖ ≤ r →
      ‖regFactor η ξ a n u - 1‖ ≤ C * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  obtain ⟨C, L, hC, hL, hb⟩ := h.exists_bound
  obtain ⟨C', δ, hδ, hC', he⟩ := exists_norm_exp_sub_one_le (R := R)
  set r' := max r 0
  refine ⟨4 * C * (C' * δ + 1) + C' * (2 * r' * ‖a‖),
    ⌈2 * r' + 2 * L + 2 * r' * ‖a‖ / δ⌉₊, fun n hn u hu => ?_⟩
  have hn' : 2 * r' + 2 * L + 2 * r' * ‖a‖ / δ ≤ n := Nat.ceil_le.1 hn
  have hr' : 0 ≤ r' := le_max_right _ _
  have hpos : 0 ≤ 2 * r' * ‖a‖ / δ := by positivity
  set m : ℂ := η * (n + 1)
  have hm : ‖m‖ = (n : ℝ) + 1 := by
    have : ‖η‖ = 1 := by rcases hη with rfl | rfl <;> simp
    rw [norm_mul, this, one_mul]
    norm_cast
  have hz : ((n : ℝ) + 1) / 2 ≤ ‖u + m‖ := by
    have := norm_sub_le (u + m) u
    rw [add_sub_cancel_left, hm] at this
    linarith [hu.trans (le_max_left r 0)]
  have hz0 : u + m ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hz)
  have hm0 : m ≠ 0 := norm_pos_iff.1 (by rw [hm]; positivity)
  set z := u + m
  have hxy : regFactor η ξ a n u =
      (ξ z * NormedSpace.exp ((-z⁻¹) • a)) * NormedSpace.exp ((z⁻¹ - m⁻¹) • a) := by
    rw [mul_assoc, ← cexp_add, ← add_smul, regFactor]
    congr 3
    ring
  have hdiff : ‖(z⁻¹ - m⁻¹) • a‖ ≤ 2 * r' * ‖a‖ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have e : z⁻¹ - m⁻¹ = -u / (z * m) := by
      rw [inv_sub_inv hz0 hm0]
      simp [z]
    rw [norm_smul, e, norm_div, norm_neg, norm_mul, hm, mul_right_comm _ ‖a‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ (mul_pos (norm_pos_iff.2 hz0) (by positivity))]
    calc ‖u‖ ≤ r' := hu.trans (le_max_left _ _)
      _ = 2 * r' * (((n : ℝ) + 1) ^ 2)⁻¹ * (((n : ℝ) + 1) / 2 * ((n : ℝ) + 1)) := by
          field_simp
      _ ≤ _ := by gcongr
  have hdδ : ‖(z⁻¹ - m⁻¹) • a‖ ≤ δ := by
    refine hdiff.trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    have : 2 * r' * ‖a‖ ≤ δ * n := by
      rw [← div_le_iff₀' hδ]
      linarith
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    nlinarith [sq_nonneg (n : ℝ)]
  rw [hxy]
  refine (norm_mul_sub_one_le _ _).trans ?_
  have h1 := (hb z (by linarith)).trans (mul_le_mul_of_nonneg_left
    (show (‖z‖ ^ 2)⁻¹ ≤ 4 * (((n : ℝ) + 1) ^ 2)⁻¹ by
      rw [inv_le_comm₀ (pow_pos (norm_pos_iff.2 hz0) 2) (by positivity), mul_inv, inv_inv]
      nlinarith) hC)
  have h2 := (he _ hdδ).trans (mul_le_mul_of_nonneg_left hdiff hC')
  have h3 := (he _ hdδ).trans (mul_le_mul_of_nonneg_left hdδ hC')
  calc _ ≤ C * (4 * (((n : ℝ) + 1) ^ 2)⁻¹) * (C' * δ) + C * (4 * (((n : ℝ) + 1) ^ 2)⁻¹) +
        C' * (2 * r' * ‖a‖ * (((n : ℝ) + 1) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

/-- Near a regular point the partial products converge uniformly on a ball, the deviations of the
factors being summable. -/
theorem IsRegular.exists_ball (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) {u₀ : ℂ}
    (hu : u₀ ∈ regSet η P) :
    ∃ r > 0, Metric.ball u₀ r ⊆ regSet η P ∧
      ∃ ε : ℕ → ℝ, Summable ε ∧
        ∀ n, ∀ u ∈ Metric.ball u₀ r, ‖regFactor η ξ a n u - 1‖ ≤ ε n := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_regSet hη P) u₀ hu
  obtain ⟨C, N, hN⟩ := h.exists_regFactor_bound hη (‖u₀‖ + r)
  have hcpt : ∀ n, ∃ B, ∀ u ∈ Metric.closedBall u₀ (r / 2), ‖regFactor η ξ a n u - 1‖ ≤ B := by
    intro n
    refine (isCompact_closedBall _ _).exists_bound_of_continuousOn ?_
    intro u hu'
    refine ((ContinuousAt.mul ?_ continuousAt_const).sub
      continuousAt_const).continuousWithinAt
    exact (h.analytic _ (hsub (Metric.closedBall_subset_ball (half_lt_self hr) hu')
      n)).continuousAt.comp_of_eq (by fun_prop) rfl
  choose B hB using hcpt
  refine ⟨r / 2, half_pos hr, (Metric.ball_subset_ball (half_le_self hr.le)).trans hsub,
    fun n => if N ≤ n then C * (((n : ℝ) + 1) ^ 2)⁻¹ else B n, ?_, fun n u hu' => ?_⟩
  · have h0 : Summable fun n : ℕ => C * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      refine Summable.mul_left C ?_
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine h0.of_norm_bounded_eventually_nat ?_ |>.congr fun n => rfl
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [if_pos hn]
    exact le_of_eq (Real.norm_of_nonneg (by
      have := hN n hn u₀ (by linarith)
      exact (norm_nonneg _).trans this))
  · dsimp only
    split_ifs with hn
    · refine hN n hn u ?_
      have := norm_le_norm_add_norm_sub' u u₀
      rw [Metric.mem_ball, dist_eq_norm] at hu'
      linarith
    · exact hB n u (Metric.ball_subset_closedBall hu')

/-- The regularised products converge locally uniformly. -/
theorem IsRegular.tendstoLocallyUniformlyOn (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) :
    TendstoLocallyUniformlyOn (fun N u => regPartial η ξ a N u) (regProd η ξ a) atTop
      (regSet η P) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro u₀ hu₀
  obtain ⟨r, hr, hsub, ε, hε, hb⟩ := h.exists_ball hη hu₀
  obtain ⟨G, hG⟩ := exists_tendstoUniformlyOn_prod hε hb
  set e := NormedSpace.exp ((η⁻¹ * Real.eulerMascheroniConstant) • a) with he
  have hG' : TendstoUniformlyOn (fun N u => regPartial η ξ a N u) (fun u => e * G u) atTop
      (Metric.ball u₀ r) := by
    simp only [regPartial_eq, ← he]
    exact (UniformContinuous.comp_tendstoUniformlyOn
      ((ContinuousLinearMap.mul ℂ R e).uniformContinuous) hG :)
  have heq : ∀ u ∈ Metric.ball u₀ r, regProd η ξ a u = e * G u := fun u hu =>
    (hG'.tendsto_at hu).limUnder_eq
  have h1 := (hG'.congr_right fun u hu => (heq u hu).symm).tendstoLocallyUniformlyOn
  have h2 := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h1) u₀ (Metric.mem_ball_self hr)
  rwa [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds u₀ hr),
    ← nhdsWithin_eq_nhds.2 ((isOpen_regSet hη P).mem_nhds hu₀)] at h2

/-- The partial products converge at regular points. -/
theorem IsRegular.tendsto_regProd (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) {u : ℂ}
    (hu : u ∈ regSet η P) :
    Tendsto (fun N => regPartial η ξ a N u) atTop (𝓝 (regProd η ξ a u)) :=
  (h.tendstoLocallyUniformlyOn hη).tendsto_at hu

omit [CompleteSpace R] in
/-- The partial products are analytic at regular points. -/
theorem IsRegular.analyticAt_regPartial (h : IsRegular ξ a P) {u : ℂ} (hu : u ∈ regSet η P)
    (N : ℕ) : AnalyticAt ℂ (regPartial η ξ a N) u :=
  analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun n _ =>
    (h.analytic _ (hu n)).comp_of_eq (f := fun v => v + η * (n + 1)) (by fun_prop) rfl)

/-- The regularised product is analytic at regular points. -/
theorem IsRegular.analyticAt_regProd (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) {u : ℂ}
    (hu : u ∈ regSet η P) : AnalyticAt ℂ (regProd η ξ a) u := by
  refine DifferentiableOn.analyticAt ?_ ((isOpen_regSet hη P).mem_nhds hu)
  exact (h.tendstoLocallyUniformlyOn hη).differentiableOn
    (Eventually.of_forall fun N v hv =>
      (h.analyticAt_regPartial hv N).differentiableAt.differentiableWithinAt)
    (isOpen_regSet hη P)

/-- The regularised product is a unit where all its factors are. -/
theorem IsRegular.isUnit_regProd (h : IsRegular ξ a P) (hη : η = 1 ∨ η = -1) {u : ℂ}
    (hu : u ∈ regSet η P) (hunit : ∀ n : ℕ, IsUnit (ξ (u + η * (n + 1)))) :
    IsUnit (regProd η ξ a u) := by
  obtain ⟨r, hr, -, ε, hε, hb⟩ := h.exists_ball hη hu
  obtain ⟨e, he⟩ := isUnit_cexp ((η⁻¹ * Real.eulerMascheroniConstant) • a)
  have hlim := (h.tendsto_regProd hη hu).const_mul (↑e⁻¹ : R)
  simp only [regPartial_eq, ← he, ← mul_assoc, Units.inv_mul, one_mul] at hlim
  have h1 := isUnit_of_tendsto_prod (fun n => (hunit n).mul (isUnit_cexp _))
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hb n u (Metric.mem_ball_self hr)) hε) hlim
  simpa [← mul_assoc] using e.isUnit.mul h1

/-- A symmetric window is the product of the two regularised partial products and the middle
factor. -/
theorem window_eq (ξ : ℂ → R) (a : R) (N : ℕ) (u : ℂ) :
    window ξ N u = regPartial 1 ξ a N u * ξ u * regPartial (-1) ξ a N u := by
  have key : window ξ N u = (∏ n ∈ range N, ξ (u + (n + 1))) * ξ u *
      ∏ n ∈ range N, ξ (u + -1 * (n + 1)) := by
    induction N with
    | zero => simp [window]
    | succ N ih =>
      have hw : window ξ (N + 1) u =
          window ξ N u * ξ (u + (N + 1)) * ξ (u + -1 * (N + 1)) := by
        rw [window, show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by omega, prod_range_succ',
          prod_range_succ, window]
        congr 1
        · congr 1
          · refine prod_congr rfl fun k _ => ?_
            push_cast
            ring_nf
          · push_cast
            ring_nf
        · push_cast
          ring_nf
      rw [hw, ih, prod_range_succ, prod_range_succ]
      ring
  rw [key]
  simp only [regPartial, inv_one, inv_neg, one_mul, neg_mul, neg_smul]
  set x : R := ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ)) • a
  have h1 : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
    rw [← cexp_add, add_neg_cancel, NormedSpace.exp_zero]
  linear_combination -((∏ n ∈ range N, ξ (u + (n + 1))) * ξ u *
    ∏ n ∈ range N, ξ (u + -(n + 1 : ℂ))) * h1

/-- The symmetric products converge to `g⁺ ξ g⁻`. -/
theorem IsRegular.tendsto_window (h : IsRegular ξ a P) {u : ℂ} (h1 : u ∈ regSet 1 P)
    (h2 : u ∈ regSet (-1) P) :
    Tendsto (fun N => window ξ N u) atTop
      (𝓝 (regProd 1 ξ a u * ξ u * regProd (-1) ξ a u)) := by
  simp only [window_eq ξ a]
  exact ((h.tendsto_regProd (.inl rfl) h1).mul_const _).mul (h.tendsto_regProd (.inr rfl) h2)

/-- The monodromy is `g⁺ ξ g⁻`. -/
theorem IsRegular.monodromy_eq (h : IsRegular ξ a P) {u : ℂ} (h1 : u ∈ regSet 1 P)
    (h2 : u ∈ regSet (-1) P) :
    monodromy ξ u = regProd 1 ξ a u * ξ u * regProd (-1) ξ a u :=
  (h.tendsto_window h1 h2).limUnder_eq

/-- The symmetric products converge to the monodromy off the translates of `P`. -/
theorem IsRegular.tendsto_monodromy (h : IsRegular ξ a P) {u : ℂ} (hu : u ∈ perSet P) :
    Tendsto (fun N => window ξ N u) atTop (𝓝 (monodromy ξ u)) := by
  have h1 := perSet_subset_regSet (.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1) P hu
  have h2 := perSet_subset_regSet (.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1) P hu
  rw [h.monodromy_eq h1 h2]
  exact h.tendsto_window h1 h2

/-- The monodromy is analytic off the translates of `P`. -/
theorem IsRegular.analyticAt_monodromy (h : IsRegular ξ a P) {u : ℂ} (hu : u ∈ perSet P) :
    AnalyticAt ℂ (monodromy ξ) u := by
  have h1 : perSet P ⊆ regSet 1 P := perSet_subset_regSet (.inl rfl) P
  have h2 : perSet P ⊆ regSet (-1) P := perSet_subset_regSet (.inr rfl) P
  refine (((h.analyticAt_regProd (.inl rfl) (h1 hu)).mul (h.analytic u ?_)).mul
    (h.analyticAt_regProd (.inr rfl) (h2 hu))).congr ?_
  · simpa using add_intCast_notMem_of_mem_perSet hu 0
  · filter_upwards [(isOpen_perSet P).mem_nhds hu] with v hv
    exact (h.monodromy_eq (h1 hv) (h2 hv)).symm

omit [CompleteSpace R] in
/-- Far away the function is near one. -/
theorem IsRegular.tendsto_one (h : IsRegular ξ a P) :
    Tendsto ξ (Bornology.cobounded ℂ) (𝓝 1) := by
  obtain ⟨φ, hφ, h0, -, L, hL⟩ := h.atInfty
  have h1 : Tendsto (fun u : ℂ => φ u⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    rw [← h0]
    exact hφ.continuousAt.tendsto.comp (Filter.tendsto_inv₀_cobounded)
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop L)] with u hu
  exact (hL u hu).symm

/-- The monodromy has period one. -/
theorem IsRegular.monodromy_add_one (h : IsRegular ξ a P) {u : ℂ} (hu : u ∈ perSet P) :
    monodromy ξ (u + 1) = monodromy ξ u := by
  have hfar : ∀ c : ℕ → ℂ, (∀ N : ℕ, (N : ℝ) ≤ ‖c N‖ + ‖u‖ + 1) →
      Tendsto (fun N => ξ (c N)) atTop (𝓝 1) := fun c hc => by
    refine h.tendsto_one.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    refine tendsto_atTop_mono (fun N => ?_)
      (tendsto_atTop_add_const_right _ (-(‖u‖ + 1)) (tendsto_natCast_atTop_atTop (R := ℝ)))
    linarith [hc N]
  have e : ∀ N : ℕ, window ξ N (u + 1) * ξ (u - N) = window ξ N u * ξ (u + (N + 1)) := by
    intro N
    have hx : ∏ k ∈ range (2 * N + 1 + 1), ξ (u + ((k : ℂ) - N)) =
        window ξ N u * ξ (u + (N + 1)) := by
      rw [prod_range_succ, window]
      congr 1
      push_cast
      ring_nf
    rw [← hx, prod_range_succ', window]
    congr 1
    · refine prod_congr rfl fun k _ => ?_
      push_cast
      ring_nf
    · push_cast
      ring_nf
  have h1 : Tendsto (fun N : ℕ => ξ (u - N)) atTop (𝓝 1) := hfar _ fun N => by
    have := norm_sub_le u (u - N)
    simp only [sub_sub_cancel, Complex.norm_natCast] at this
    linarith
  have h2 : Tendsto (fun N : ℕ => ξ (u + (N + 1))) atTop (𝓝 1) := hfar _ fun N => by
    have := norm_sub_le (u + (N + 1)) (u + 1)
    simp only [add_sub_add_left_eq_sub, add_sub_cancel_right, Complex.norm_natCast] at this
    linarith [norm_add_le u 1, norm_one (α := ℂ)]
  have ha := ((h.tendsto_monodromy (add_one_mem_perSet hu)).mul h1).congr e
  have hb := (h.tendsto_monodromy hu).mul h2
  simpa using tendsto_nhds_unique ha hb

end QuantumGroup.GTL
