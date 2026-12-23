/-
Local flows of derivations in complex time.
-/
import Canon.Lemmas.Analysis.ExponentialSum
import Canon.Lemmas.Analysis.MajorantDerivation
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow.Entire
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.FiniteType

/-!
# Local flows of derivations in complex time

A derivation `δ` of a finitely generated `ℂ`-algebra moves the characters `χ` for small complex
times `w`: the value of the moved character at `g` is `∑ n, w ^ n χ (δ ^ n g) / n!`.

## Main results

* `LocalFlow.exists_growth`, `LocalFlow.exists_flow`: the convergence, uniformly on bounded sets of
  characters, and the flow.
* `LocalFlow.eventually_exists_flow`: a curve whose velocity is at each time a complex multiple of
  `δ` stays in the orbits of the flow.
-/

noncomputable section

open Finset Set Filter Topology
open scoped Nat

namespace LocalFlow

/-- The terms of an exponential sum with coefficients `O(K ^ n n!)` at an argument of norm at most
`R`. -/
theorem norm_term_le {F : ℕ → ℂ} {K M R : ℝ} (hF : ∀ n, ‖F n‖ ≤ M * K ^ n * n !)
    {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) : ‖z ^ n / (n ! : ℂ) * F n‖ ≤ M * (R * K) ^ n := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc ‖z‖ ^ n * ‖F n‖ ≤ R ^ n * (M * K ^ n * n !) := by
        gcongr
        exact hF n
    _ = M * (R * K) ^ n * n ! := by rw [mul_pow]; ring

/-- An exponential sum with coefficients `O(K ^ n n!)` converges absolutely for `|z| K < 1`. -/
theorem summable_norm_term {F : ℕ → ℂ} {K M : ℝ} (hK : 0 ≤ K)
    (hF : ∀ n, ‖F n‖ ≤ M * K ^ n * n !) {z : ℂ} (hz : ‖z‖ * K < 1) :
    Summable fun n => ‖z ^ n / (n ! : ℂ) * F n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hF le_rfl)
    ((summable_geometric_of_lt_one (by positivity) hz).mul_left M)

/-- The derivative of an exponential sum with coefficients `O(K ^ n n!)`. -/
theorem hasDerivAt_expSum {F : ℕ → ℂ} {K M : ℝ} (hK : 0 < K)
    (hF : ∀ n, ‖F n‖ ≤ M * K ^ n * n !) {z : ℂ} (hz : ‖z‖ * K < 1) :
    HasDerivAt (ExpSeries.expSum F) (ExpSeries.expSum (fun n => F (n + 1)) z) z := by
  obtain ⟨R, hzR, hRK⟩ : ∃ R, ‖z‖ < R ∧ R * K < 1 := by
    obtain ⟨R, h1, h2⟩ := exists_between ((lt_div_iff₀ hK).2 hz)
    exact ⟨R, h1, (lt_div_iff₀ hK).1 h2⟩
  have hR : 0 < R := (norm_nonneg z).trans_lt hzR
  let g' : ℕ → ℂ → ℂ := fun n y => (n : ℂ) * y ^ (n - 1) / (n ! : ℂ) * F n
  let u : ℕ → ℝ := fun n => M / R * (n * (R * K) ^ n)
  have hu : Summable u := by
    have h1 : ‖R * K‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
    simpa [u] using (summable_pow_mul_geometric_of_norm_lt_one 1 h1).mul_left (M / R)
  have hb : ∀ n y, y ∈ Metric.ball (0 : ℂ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases n with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', u, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Nat.add_sub_cancel]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc ((n + 1 : ℕ) : ℝ) * ‖y‖ ^ n * ‖F (n + 1)‖
          ≤ (n + 1 : ℕ) * R ^ n * (M * K ^ (n + 1) * (n + 1)!) := by
            gcongr
            exact hF _
        _ = M / R * ((n + 1 : ℕ) * (R * K) ^ (n + 1)) * (n + 1)! := by
            rw [mul_pow]
            field_simp
            ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n y => y ^ n / (n ! : ℂ) * F n) (g' := g')
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n y _ => ((hasDerivAt_pow n y).div_const _).mul_const _) hb
    (y₀ := z) (by simpa using hzR) (summable_norm_term hK.le hF hz).of_norm (y := z)
    (by simpa using hzR)
  have e : ∑' n, g' n z = ExpSeries.expSum (fun n => F (n + 1)) z := by
    rw [Summable.tsum_eq_zero_add]
    · simp only [g', Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel,
        ExpSeries.expSum]
      refine tsum_congr fun n => ?_
      rw [Nat.factorial_succ]
      push_cast
      have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      field_simp
    · exact Summable.of_norm_bounded hu fun n => hb n z (by simpa using hzR)
  rw [e] at h
  exact h

variable {A : Type*} [CommRing A] [Algebra ℂ A] {δ : A →ₗ[ℂ] A}

/-- **The iterates of a derivation grow at most like `K ^ n n!` at bounded points.** -/
theorem exists_growth [Algebra.FiniteType ℂ A] (hδ : ∀ f g, δ (f * g) = δ f * g + f * δ g)
    {B : Set (A →ₐ[ℂ] ℂ)} (hB : ∀ g : A, ∃ C : ℝ, ∀ χ ∈ B, ‖χ g‖ ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : A, ∃ M : ℝ, ∀ χ ∈ B, ∀ n, ‖χ (δ^[n] g)‖ ≤ M * K ^ n * n ! := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ A).FG)
  let a : s → A := Subtype.val
  have hsurj : ∀ f : A, ∃ Q : MvPolynomial s ℂ, MvPolynomial.aeval a Q = f := fun f => by
    have h : f ∈ Algebra.adjoin ℂ (Set.range a) := by
      rw [Subtype.range_coe_subtype]
      exact hs ▸ Algebra.mem_top
    rwa [Algebra.adjoin_range_eq_range_aeval] at h
  choose σ hσ using hsurj
  choose C hC using hB
  let ρ : ℝ := ∑ i : s, |C (a i)|
  have hρ : 0 ≤ ρ := sum_nonneg fun i _ => abs_nonneg _
  have hρχ : ∀ χ ∈ B, ‖fun i : s => χ (a i)‖ ≤ ρ := fun χ hχ =>
    (pi_norm_le_iff_of_nonneg hρ).2 fun i => (hC _ χ hχ).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i : s => |C (a i)|) (fun i _ => abs_nonneg _) (mem_univ i)))
  obtain ⟨K, hK, hE⟩ := MvPolynomial.exists_majorant_iterate_le hρ fun i => σ (δ (a i))
  set E : MvPolynomial s ℂ → MvPolynomial s ℂ :=
    fun Q => ∑ i, σ (δ (a i)) * MvPolynomial.pderiv i Q
  have hδ1 : δ 1 = 0 := by simpa using hδ 1 1
  have hED : ∀ Q, MvPolynomial.aeval a (E Q) = δ (MvPolynomial.aeval a Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [E, Algebra.algebraMap_eq_smul_one, hδ1]
    | add p q hp hq =>
      rw [map_add, map_add, ← hp, ← hq, ← map_add]
      simp only [E, map_add, mul_add, sum_add_distrib]
    | mul_X p i hp =>
      rw [map_mul, hδ, ← hp, ← map_mul, MvPolynomial.aeval_X, ← hσ (δ (a i)), ← map_mul]
      classical
      simp only [E, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_mul, map_add,
        map_sum, mul_add, sum_add_distrib, MvPolynomial.aeval_X, sum_mul]
      rw [add_comm]
      congr 1
      · exact sum_congr rfl fun j _ => by ring
      · rw [sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hj
          simp [hj.symm]
        · simp
  have hiter : ∀ n Q, MvPolynomial.aeval a (E^[n] Q) = δ^[n] (MvPolynomial.aeval a Q) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro Q; rw [Function.iterate_succ_apply, ih, hED, Function.iterate_succ_apply]
  refine ⟨K, hK, fun g => ⟨MvPolynomial.majorant (ρ + 1) (σ g), fun χ hχ n => ?_⟩⟩
  refine le_trans ?_ (hE (σ g) n)
  have e : χ (δ^[n] g) = MvPolynomial.eval (fun i => χ (a i)) (E^[n] (σ g)) := by
    rw [← hσ g, ← hiter, hσ g]
    have : χ.comp (MvPolynomial.aeval a) = MvPolynomial.aeval fun i => χ (a i) :=
      MvPolynomial.algHom_ext fun i => by simp
    rw [← MvPolynomial.coe_aeval_eq_eval, ← this]
    rfl
  rw [e]
  exact MvPolynomial.norm_eval_le_majorant _ (hρχ χ hχ)

/-- **The local flow of a derivation in complex time**: if the iterates of `δ` grow at most like
`K ^ n n!` at the point `χ`, the sums `∑ n, w ^ n χ (δ ^ n g) / n!` are the values of points that
move along `δ` for `|w| < 1 / K`. -/
theorem exists_flow (hδ : ∀ f g, δ (f * g) = δ f * g + f * δ g) {χ : A →ₐ[ℂ] ℂ} {K : ℝ}
    (hK : 0 < K) (hχ : ∀ g : A, ∃ M : ℝ, ∀ n, ‖χ (δ^[n] g)‖ ≤ M * K ^ n * n !) :
    ∃ Γ : ℂ → A →ₐ[ℂ] ℂ, ∀ w : ℂ, ‖w‖ * K < 1 → ∀ g : A,
      HasSum (fun n => w ^ n / (n ! : ℂ) * χ (δ^[n] g)) (Γ w g) ∧
        HasDerivAt (fun z => Γ z g) (Γ w (δ g)) w := by
  have hδ1 : δ 1 = 0 := by simpa using hδ 1 1
  have hsum : ∀ w : ℂ, ‖w‖ * K < 1 → ∀ g,
      HasSum (fun n => w ^ n / (n ! : ℂ) * χ (δ^[n] g))
        (ExpSeries.expSum (fun n => χ (δ^[n] g)) w) := fun w hw g => by
    obtain ⟨M, hM⟩ := hχ g
    exact (summable_norm_term hK.le hM hw).of_norm.hasSum
  have hzero : ∀ g, δ g = 0 → ∀ w, ExpSeries.expSum (fun n => χ (δ^[n] g)) w = χ g := by
    intro g hg w
    rw [ExpSeries.expSum, tsum_eq_single 0 fun n hn => ?_]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [Function.iterate_succ_apply, hg, iterate_map_zero]
  let Γ₀ : ∀ w : ℂ, ‖w‖ * K < 1 → A →ₐ[ℂ] ℂ := fun w hw =>
    { toFun := fun g => ExpSeries.expSum (fun n => χ (δ^[n] g)) w
      map_one' := by rw [hzero 1 hδ1, map_one]
      map_zero' := by rw [hzero 0 (map_zero δ), map_zero]
      map_add' := fun f g => (hsum w hw (f + g)).unique
        (((hsum w hw f).add (hsum w hw g)).congr_fun fun n => by
          simp [iterate_map_add, mul_add])
      commutes' := fun c => by
        rw [hzero _ (by rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]),
          AlgHom.commutes]
      map_mul' := fun f g => by
        obtain ⟨M, hM⟩ := hχ f
        obtain ⟨N, hN⟩ := hχ g
        refine (hsum w hw (f * g)).unique ((hasSum_sum_range_mul_of_summable_norm
          (summable_norm_term hK.le hM hw) (summable_norm_term hK.le hN hw)).congr_fun fun n => ?_)
        rw [ExponentialFlow.iterate_leibniz hδ, map_sum, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have h1 : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
        have h2 : (n ! : ℂ) = n.choose k * k ! * (n - k)! := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
        have h3 : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
        have h4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        have h5 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
        rw [h1, h2, map_mul, map_mul, map_natCast]
        field_simp }
  classical
  refine ⟨fun w => if hw : ‖w‖ * K < 1 then Γ₀ w hw else χ, fun w hw g => ⟨?_, ?_⟩⟩
  · simp only [dif_pos hw]
    exact hsum w hw g
  · simp only [dif_pos hw]
    obtain ⟨M, hM⟩ := hχ g
    have h := hasDerivAt_expSum hK hM hw
    have hopen : ∀ᶠ z in nhds w, ‖z‖ * K < 1 :=
      (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds hw)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hopen] with z hz
      rw [dif_pos hz]
      rfl
    · simp only [Function.iterate_succ_apply]
      rfl

/-- **A curve that moves in the complex direction of a derivation moves along its flow**: near each
of its points `γ c`, the points of the curve are joined to `γ c` by flows of complex multiples of
the derivation. -/
theorem eventually_exists_flow [Algebra.FiniteType ℂ A]
    (hδ : ∀ f g, δ (f * g) = δ f * g + f * δ g) {γ : ℝ → A →ₐ[ℂ] ℂ} {u : ℝ → ℂ} {a b c : ℝ}
    (hc : c ∈ Icc a b) (hu : ContinuousOn u (Icc a b))
    (hγ : ∀ g : A, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun r => γ r g) (u s * γ s (δ g)) (Icc a b) s) :
    ∀ᶠ s in 𝓝[Icc a b] c, ∃ (w : ℂ) (Γ : ℝ → A →ₐ[ℂ] ℂ), Γ 0 = γ s ∧ Γ 1 = γ c ∧
      ∀ g : A, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => Γ r g) (w * Γ r (δ g)) r := by
  have hab : a ≤ b := hc.1.trans hc.2
  -- bounds along the curve
  obtain ⟨K, hK, hgrow⟩ := exists_growth hδ (B := γ '' Icc a b) fun g => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun r => γ r g) fun s hs => (hγ g s hs).continuousWithinAt
    exact ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs⟩
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hCu0 : 0 ≤ Cu := (norm_nonneg _).trans (hCu c hc)
  -- a primitive of `u`
  let v : ℝ → ℂ := IccExtend hab fun x : Icc a b => u x
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.1 hu).Icc_extend'
  have hvu : ∀ s ∈ Icc a b, v s = u s := fun s hs => IccExtend_of_mem hab _ hs
  let U : ℝ → ℂ := fun s => ∫ x in c..s, v x
  have hU : ∀ s, HasDerivAt U (v s) s := fun s => (hv.integral_hasStrictDerivAt c s).hasDerivAt
  have hUc : U c = 0 := intervalIntegral.integral_same
  obtain ⟨ε, hε, hUε⟩ : ∃ ε > 0, ∀ s, |s - c| < ε → ‖U s‖ * K < 1 / 2 := by
    have h1 : ContinuousAt (fun s => ‖U s‖ * K) c :=
      (hU c).continuousAt.norm.mul continuousAt_const
    have h2 : ∀ᶠ s in 𝓝 c, ‖U s‖ * K < 1 / 2 :=
      h1.eventually (gt_mem_nhds (by simp [hUc]))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨ε, hε, fun s hs => h hs⟩
  have hball : ∀ᶠ s in 𝓝[Icc a b] c, |s - c| < ε :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hε)
  filter_upwards [hball, self_mem_nhdsWithin] with s hs hsab
  obtain ⟨Γ, hΓ⟩ := exists_flow hδ (χ := γ s) hK fun g => by
    obtain ⟨M, hM⟩ := hgrow g
    exact ⟨M, hM _ ⟨s, hsab, rfl⟩⟩
  have hsK := hUε s hs
  have hw : ∀ r ∈ Icc (0 : ℝ) 1, ‖(r : ℂ) * -U s‖ * K < 1 := fun r hr => by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1]
    have : r * ‖U s‖ * K ≤ 1 * ‖U s‖ * K := by
      have := hr.2
      gcongr
    linarith
  refine ⟨-U s, fun r => Γ (r * -U s), ?_, ?_, fun g r hr => ?_⟩
  · ext g
    have h0 := (hΓ 0 (by simp) g).1
    simp only [Complex.ofReal_zero, zero_mul]
    refine h0.unique ?_
    convert hasSum_single (f := fun n => (0 : ℂ) ^ n / (n ! : ℂ) * γ s (δ^[n] g)) 0
      fun n hn => by simp [zero_pow hn]
    simp
  · ext g
    have h1 := (hΓ (-U s) (by rw [norm_neg]; linarith) g).1.tendsto_sum_nat
    simp only [Complex.ofReal_one, one_mul]
    refine tendsto_nhds_unique (h1.comp (tendsto_add_atTop_nat 1)) ?_
    obtain ⟨M, hM⟩ := hgrow g
    obtain ⟨M', hM'⟩ : ∃ M', M' = max M 0 := ⟨_, rfl⟩
    -- the partial sums along the curve
    let F : ℕ → ℝ → ℂ := fun N r =>
      ∑ n ∈ range (N + 1), (-U r) ^ n / (n ! : ℂ) * γ r (δ^[n] g)
    have hF : ∀ N, ∀ r ∈ Icc a b, HasDerivWithinAt (F N)
        (u r * ((-U r) ^ N / (N ! : ℂ) * γ r (δ^[N + 1] g))) (Icc a b) r := by
      intro N r hr
      induction N with
      | zero =>
        have := hγ g r hr
        simpa [F] using this
      | succ N ih =>
        have hUr : HasDerivWithinAt (fun r => -U r) (-u r) (Icc a b) r := by
          rw [← hvu r hr]
          exact (hU r).neg.hasDerivWithinAt
        have h2 := ((hUr.pow (N + 1)).div_const ((N + 1)! : ℂ)).mul (hγ (δ^[N + 1] g) r hr)
        have h3 := ih.add h2
        have e : F (N + 1) = fun r => F N r +
            ((-U r) ^ (N + 1) / ((N + 1)! : ℂ)) * γ r (δ^[N + 1] g) := by
          funext r
          exact sum_range_succ _ _
        rw [e]
        refine h3.congr_deriv ?_
        rw [← Function.iterate_succ_apply' (⇑δ) (N + 1) g, Nat.factorial_succ]
        simp only [Pi.pow_apply, Nat.add_sub_cancel]
        push_cast
        have : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
        field_simp
        ring
    have hbound : ∀ N, ‖F N s - F N c‖ ≤ Cu * (M' * K * ((N + 1) * (1 / 2) ^ N)) * ‖s - c‖ := by
      intro N
      have hconv : Convex ℝ (Icc a b ∩ Metric.ball c ε) := (convex_Icc a b).inter (convex_ball c ε)
      refine hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun r => u r * ((-U r) ^ N / (N ! : ℂ) * γ r (δ^[N + 1] g)))
        (fun r hr => (hF N r hr.1).mono inter_subset_left) (fun r hr => ?_)
        ⟨hc, Metric.mem_ball_self hε⟩ ⟨hsab, hs⟩
      have h1 := hM _ ⟨r, hr.1, rfl⟩ (N + 1)
      have h2 := hUε r hr.2
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      refine mul_le_mul (hCu r hr.1) ?_ (by positivity) hCu0
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc ‖U r‖ ^ N * ‖γ r (δ^[N + 1] g)‖
          ≤ ‖U r‖ ^ N * (M' * K ^ (N + 1) * (N + 1)!) := by
            gcongr
            refine h1.trans ?_
            gcongr
            exact hM' ▸ le_max_left _ _
        _ = M' * K * ((N + 1) * (‖U r‖ * K) ^ N) * N ! := by
            rw [Nat.factorial_succ, mul_pow]
            push_cast
            ring
        _ ≤ M' * K * ((N + 1) * (1 / 2) ^ N) * N ! := by
            have : 0 ≤ M' := hM' ▸ le_max_right _ _
            gcongr
    have hFc : ∀ N, F N c = γ c g := fun N => by
      simp only [F, hUc, neg_zero]
      rw [sum_eq_single 0 (fun n _ hn => by simp [zero_pow hn]) (by simp)]
      simp
    have hlim : Tendsto (fun N : ℕ => Cu * (M' * K * ((N + 1) * (1 / 2) ^ N)) * ‖s - c‖) atTop
        (𝓝 0) := by
      have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
      have h3 := (((h1.add h2).const_mul (M' * K)).const_mul Cu).mul_const ‖s - c‖
      simp only [add_zero, mul_zero, zero_mul] at h3
      exact h3.congr fun N => by ring
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun N => ?_) hlim)
    rw [← hFc N]
    exact hbound N
  · have h1 := (hΓ _ (hw r hr) g).2
    have h2 := (h1.comp (r : ℂ) (hasDerivAt_mul_const (-U s))).comp_ofReal
    refine h2.congr_deriv ?_
    ring

end LocalFlow

end
