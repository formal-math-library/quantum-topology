/-
The solutions of a difference equation move past the partial fractions of a current.
-/
import Canon.Lemmas.QuantumGroup.GTL.Pairing
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct
import Canon.Lemmas.QuantumGroup.GTL.Tensor.JetShift
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepSolution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The step solutions and the currents

Let the commutator of `L(w)` with the coefficients of a current at `p` be given by the Taylor
coefficients of `v (μ z + w + ω) - v (μ z + w)`, where `exp (v y) = G y` near infinity and
`v (∞) = 0`.  The sums telescope: the step solution at `s` moves by `G (μ z + s)`, wherever both
sides are defined, and the regularised product moves by the regularised product of `G`.
-/

noncomputable section

open Filter Topology Finset Bornology

namespace QuantumGroup.GTL

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {B : Type*} [NormedCommRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B] [FiniteDimensional ℂ B] {ι : B →ₐ[ℂ] A} {x : ℕ → A}
  {K : ℕ} {p μ ω : ℂ} {b : ℂ → B} {L : ℂ → B} {a : B} {F : Finset ℂ}

/-- The data of a logarithm `v` at infinity of `G` and the commutators of `L` with the current. -/
structure IsMovedBy (ι : B →ₐ[ℂ] A) (x : ℕ → A) (K : ℕ) (p μ ω : ℂ) (L v G : ℂ → B)
    (Q : Finset ℂ) : Prop where
  /-- The coefficients vanish from the order on. -/
  eq_zero : ∀ l, K ≤ l → x l = 0
  /-- The direction is not degenerate. -/
  ne_zero : μ ≠ 0
  /-- The multiplier is analytic. -/
  analytic : ∀ y ∉ Q, AnalyticAt ℂ G y
  /-- Its logarithm at infinity, and the commutators. -/
  atInfty : ∃ r : ℝ, (∀ y : ℂ, r < ‖y‖ → AnalyticAt ℂ v y ∧ G y = NormedSpace.exp (v y)) ∧
    Tendsto v (cobounded ℂ) (𝓝 0) ∧
    ∀ w : ℂ, r < ‖w‖ → r < ‖μ * p + w‖ → r < ‖μ * p + w + ω‖ → ∀ l,
      ι (L w) * x l = x l * ι (L w) + ∑ n ∈ range K, x (l + n) *
        ι (jet (fun z => v (μ * z + w + ω)) p n - jet (fun z => v (μ * z + w)) p n)

variable {v G : ℂ → B} {Q : Finset ℂ}

/-- The finite products move by telescoping exponentials. -/
theorem IsMovedBy.exists_moves_prod (hm : IsMovedBy ι x K p μ ω L v G Q) {B' : ℂ → B} {r : ℝ}
    (hB : ∀ w : ℂ, r < ‖w‖ → B' w = NormedSpace.exp (-(L w))) :
    ∃ R : ℝ, ∀ s : ℂ, (∀ n : ℕ, R < ‖s + n * ω‖ ∧ R < ‖μ * p + s + n * ω‖) → ∀ N : ℕ,
      Moves ι x K p (∏ n ∈ range N, B' (s + n * ω))
        fun z => G (μ * z + s) * NormedSpace.exp (-v (μ * z + s + N * ω)) := by
  obtain ⟨r₀, hv, -, hc⟩ := hm.atInfty
  refine ⟨max r r₀, fun s hs N => ?_⟩
  have h0 : r₀ < ‖μ * p + s‖ := by
    have := (le_max_right r r₀).trans_lt (hs 0).2
    simpa using this
  set V : ℕ → ℂ → B := fun n z => v (μ * z + s + n * ω)
  have hVa : ∀ n : ℕ, ∀ᶠ z in 𝓝 p, AnalyticAt ℂ (V n) z := fun n => by
    have hlt : r₀ < ‖μ * p + s + n * ω‖ := (le_max_right r r₀).trans_lt (hs n).2
    filter_upwards [(show ContinuousAt (fun z => ‖μ * z + s + n * ω‖) p by fun_prop).eventually
      (eventually_gt_nhds hlt)] with z hz
    exact (hv _ hz).1.comp_of_eq (f := fun z => μ * z + s + n * ω) (by fun_prop) rfl
  have hcomm : ∀ M l, ι (-∑ n ∈ range M, L (s + n * ω)) * x l =
      x l * ι (-∑ n ∈ range M, L (s + n * ω)) +
        ∑ n ∈ range K, x (l + n) * ι (jet (V 0) p n - jet (V M) p n) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      intro l
      have hstep := hc (s + M * ω) ((le_max_right r r₀).trans_lt (hs M).1)
        (by
          have := (le_max_right r r₀).trans_lt (hs M).2
          rwa [← add_assoc])
        (by
          have := (le_max_right r r₀).trans_lt (hs (M + 1)).2
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at this
          rwa [← add_assoc (μ * p)]) l
      rw [show (fun z => v (μ * z + (s + M * ω) + ω)) = V (M + 1) from
          funext fun z => congrArg v (by push_cast; ring),
        show (fun z => v (μ * z + (s + M * ω))) = V M from
          funext fun z => congrArg v (by ring)] at hstep
      rw [sum_range_succ, neg_add, map_add, add_mul, ih, mul_add, map_neg ι (L _), neg_mul, hstep]
      simp only [map_sub, mul_sub, sum_sub_distrib]
      noncomm_ring
  obtain ⟨U, hUV, hU, hpU⟩ := eventually_nhds_iff.1 ((hVa 0).and (hVa N))
  have hmoves := Moves.exp hm.eq_zero hU hpU (Λ := -∑ n ∈ range N, L (s + n * ω))
    (h := fun z => V 0 z - V N z) (fun z hz => (hUV z hz).1.sub (hUV z hz).2)
    (fun l => by rw [hcomm]; simp only [jet_sub (hUV p hpU).1 (hUV p hpU).2])
  rw [show ∏ n ∈ range N, B' (s + n * ω) = NormedSpace.exp (-∑ n ∈ range N, L (s + n * ω)) by
    rw [← sum_neg_distrib, cexp_sum]
    exact prod_congr rfl fun n _ => hB _ ((le_max_left r r₀).trans_lt (hs n).1)]
  refine hmoves.congr ?_
  filter_upwards [(show ContinuousAt (fun z => ‖μ * z + s‖) p by fun_prop).eventually
    (eventually_gt_nhds h0)] with z hz
  rw [sub_eq_add_neg, cexp_add, (hv _ hz).2]
  simp [V]

/-- The step solution moves by the multiplier far out. -/
theorem IsMovedBy.exists_moves_stepSolution (hm : IsMovedBy ι x K p μ ω L v G Q)
    (hB : IsStep b L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) :
    ∃ R : ℝ, ∀ s : ℂ, (∀ n : ℕ, R < ‖s + n * ω‖ ∧ R < ‖μ * p + s + n * ω‖) →
      Moves ι x K p (stepSolution b ω s) fun z => G (μ * z + s) := by
  obtain ⟨r, _, hr⟩ := hB.atInfty
  obtain ⟨R, hR⟩ := hm.exists_moves_prod fun w hw => (hr w hw).2.2.1
  obtain ⟨r₀, hv, hv0, -⟩ := hm.atInfty
  have hω0 : ω ≠ 0 := by simpa using hω 0 le_rfl
  refine ⟨max R (max r r₀), fun s hs => ?_⟩
  have hsF : s ∈ stepSet F ω := fun n =>
    (hr _ (((le_max_left r r₀).trans (le_max_right _ _)).trans_lt (hs n).1)).1
  have hs0 : r₀ < ‖μ * p + s‖ := by
    have := ((le_max_right r r₀).trans (le_max_right R _)).trans_lt (hs 0).2
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ContinuousAt (fun z => ‖μ * z + s‖) p by fun_prop).eventually (eventually_gt_nhds hs0))
  refine Moves.tendsto (Eventually.of_forall fun N => hR s (fun n =>
      ⟨(le_max_left _ _).trans_lt (hs n).1, (le_max_left _ _).trans_lt (hs n).2⟩) N)
    (hB.tendsto_stepSolution hω hsF) fun n _ => ?_
  have hunif : ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ Metric.ball p δ,
      r₀ < ‖μ * z + s + N * ω‖ ∧ ‖v (μ * z + s + N * ω)‖ < η := by
    intro η hη
    have h : ∀ᶠ y : ℂ in cobounded ℂ, r₀ < ‖y‖ ∧ ‖v y‖ < η :=
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop r₀).and
        ((tendsto_zero_iff_norm_tendsto_zero.1 hv0).eventually (eventually_lt_nhds hη))
    obtain ⟨T, -, hT⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 h
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|T| + ‖μ‖ * (‖p‖ + δ) + ‖s‖) / ‖ω‖)
    filter_upwards [eventually_ge_atTop N₀] with N hN z hz
    refine hT ?_
    have hz' : ‖z‖ ≤ ‖p‖ + δ := by
      have := norm_le_norm_add_norm_sub' z p
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    have h1 : |T| + ‖μ‖ * (‖p‖ + δ) + ‖s‖ < N * ‖ω‖ := by
      rw [← div_lt_iff₀ (norm_pos_iff.2 hω0)]
      exact hN₀.trans_le (by exact_mod_cast hN)
    have h2 : (N : ℝ) * ‖ω‖ ≤ ‖μ * z + s + N * ω‖ + (‖μ * z‖ + ‖s‖) := by
      calc (N : ℝ) * ‖ω‖ = ‖(μ * z + s + N * ω) - (μ * z + s)‖ := by simp
        _ ≤ ‖μ * z + s + N * ω‖ + (‖μ * z‖ + ‖s‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have h3 : ‖μ * z‖ ≤ ‖μ‖ * (‖p‖ + δ) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz' (norm_nonneg _)
    have := le_abs_self T
    simp only [Set.mem_ofPred_eq]
    linarith
  have hexp : TendstoUniformlyOn (fun (N : ℕ) z => NormedSpace.exp (-v (μ * z + s + N * ω)))
      (fun _ => (1 : B)) atTop (Metric.ball p δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨η', hη', hclose⟩ := Metric.continuousAt_iff.1 (continuous_cexp (R := B)).continuousAt η hη
    filter_upwards [hunif η' hη'] with N hN z hz
    rw [dist_comm, ← NormedSpace.exp_zero]
    exact hclose (by rw [dist_zero_right, norm_neg]; exact (hN z hz).2)
  have hGa : ∀ z ∈ Metric.ball p δ, AnalyticAt ℂ (fun z => G (μ * z + s)) z := fun z hz => by
    have h : G =ᶠ[𝓝 (μ * z + s)] fun y => NormedSpace.exp (v y) :=
      ((show Continuous fun y : ℂ => ‖y‖ by fun_prop).continuousAt.eventually
        (eventually_gt_nhds (hball z hz))).mono fun y hy => (hv y hy).2
    exact ((((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (hv _ (hball z hz)).1)).congr
      h.symm).comp_of_eq (f := fun z => μ * z + s) (by fun_prop) rfl
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hunif 1 one_pos)
  set E : ℕ → ℂ → B := fun N z => NormedSpace.exp (-v (μ * z + s + (N + N₁ : ℕ) * ω))
  have hEa : ∀ N, ∀ z ∈ Metric.ball p δ, AnalyticAt ℂ (E N) z := fun N z hz =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((hv _ (hN₁ _ (Nat.le_add_left N₁ N) z hz).1).1.comp_of_eq
      (f := fun z => μ * z + s + ((N + N₁ : ℕ) : ℂ) * ω) (by fun_prop) rfl).neg
  have hE : TendstoLocallyUniformlyOn E (fun _ => (1 : B)) atTop (Metric.ball p δ) :=
    TendstoUniformlyOn.tendstoLocallyUniformlyOn fun u hu =>
      (tendsto_add_atTop_nat N₁).eventually (hexp u hu)
  have hjetE : ∀ m, Tendsto (fun N => jet (E N) p m) atTop (𝓝 (jet (fun _ => (1 : B)) p m)) :=
    fun m => tendsto_jet Metric.isOpen_ball hE hEa (Metric.mem_ball_self hδ) m
  have hp := Metric.mem_ball_self (x := p) hδ
  refine (tendsto_add_atTop_iff_nat N₁).1 ?_
  rw [show (fun z => G (μ * z + s)) = fun z => G (μ * z + s) * (fun _ => (1 : B)) z by simp,
    jet_mul (hGa p hp) analyticAt_const]
  refine (tendsto_finsetSum _ fun m _ => (hjetE (n - m)).const_mul
    (jet (fun z => G (μ * z + s)) p m)).congr fun N => ?_
  exact (jet_mul (hGa p hp) (hEa N p hp) n).symm

/-- **The step solution moves by the multiplier** wherever both are regular. -/
theorem IsMovedBy.moves_stepSolution (hm : IsMovedBy ι x K p μ ω L v G Q)
    (hB : IsStep b L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {s : ℂ} (hs : s ∈ stepSet F ω)
    (hsQ : μ * p + s ∉ Q) : Moves ι x K p (stepSolution b ω s) fun z => G (μ * z + s) := by
  obtain ⟨R, hR⟩ := hm.exists_moves_stepSolution hB hω
  obtain ⟨c, hc, hcone⟩ := exists_mul_le_norm_add_mul hω
  set S : Set ℂ := stepSet F ω ∩ {s | μ * p + s ∉ Q}
  have hSc : Sᶜ.Countable := by
    rw [Set.compl_inter]
    refine Set.Countable.union ?_ ((Q.finite_toSet.image fun q => q - μ * p).subset ?_).countable
    · refine (Set.countable_iUnion fun N : ℕ => (finite_compl_stepSet hω F N).countable).mono ?_
      intro z hz
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      exact Set.mem_iUnion.2 ⟨N, hz, by simpa using hN⟩
    · intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hz
      exact ⟨_, hz, by ring⟩
  have hconn : IsPreconnected S := by
    have := (hSc.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
    rwa [compl_compl] at this
  have hsub : ∀ t : ℂ, (fun z => G (μ * z + t)) = fun z => (fun y => G (μ * y)) (z + t / μ) :=
    fun t => funext fun z => congrArg G (by field_simp [hm.ne_zero])
  have hjet : ∀ t ∈ S, ∀ n, AnalyticAt ℂ (fun t => jet (fun z => G (μ * z + t)) p n) t := by
    intro t ht n
    have hGt : AnalyticAt ℂ (fun y => G (μ * y)) (p + t / μ) :=
      (hm.analytic _ ht.2).comp_of_eq (f := fun y => μ * y) (by fun_prop)
        (by field_simp [hm.ne_zero])
    refine ((analyticAt_jet hGt n).comp_of_eq (f := fun t : ℂ => p + t / μ) (by fun_prop) rfl).congr
      ?_
    filter_upwards [(show ContinuousAt (fun t : ℂ => μ * p + t) t by fun_prop).eventually
      (Q.finite_toSet.isClosed.isOpen_compl.mem_nhds ht.2)] with t' ht'
    simp only [Function.comp_apply, hsub]
    exact (jet_comp_add_const ((hm.analytic _ ht').comp_of_eq (f := fun y => μ * y) (by fun_prop)
      (by field_simp [hm.ne_zero])) n).symm
  intro l
  set ιL : B →L[ℂ] A := ⟨ι.toLinearMap, ι.toLinearMap.continuous_of_finiteDimensional⟩
  have hl : AnalyticOnNhd ℂ (fun t => ιL (stepSolution b ω t) * x l) S := fun t ht =>
    ((ιL.analyticAt _).comp (hB.analyticAt_stepSolution hω ht.1)).mul analyticAt_const
  have hr' : AnalyticOnNhd ℂ (fun t => ∑ n ∈ range K,
      x (l + n) * ιL (jet (fun z => G (μ * z + t)) p n * stepSolution b ω t)) S := fun t ht =>
    Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.mul
      ((ιL.analyticAt _).comp ((hjet t ht n).mul (hB.analyticAt_stepSolution hω ht.1)))
  obtain ⟨r, _, hr⟩ := hB.atInfty
  obtain ⟨r₀, hv, -, -⟩ := hm.atInfty
  obtain ⟨M, hM⟩ := exists_nat_gt
    (((max (max R r) 0 + ∑ q ∈ Q, ‖q‖) + ‖μ * p‖ + 2) / c)
  have hgood : ∀ t ∈ Metric.ball (M : ℂ) 1, ∀ n : ℕ,
      max (max R r) 0 + ∑ q ∈ Q, ‖q‖ < ‖t + n * ω‖ ∧
        max (max R r) 0 + ∑ q ∈ Q, ‖q‖ < ‖μ * p + t + n * ω‖ := by
    intro t ht n
    have h1 := hcone M n M.cast_nonneg n.cast_nonneg
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have h2 : max (max R r) 0 + ∑ q ∈ Q, ‖q‖ + ‖μ * p‖ + 2 < c * (M + n) :=
      ((div_lt_iff₀' hc).1 hM).trans_le (by nlinarith [n.cast_nonneg (α := ℝ)])
    push_cast at h1
    have e1 : ‖(M : ℂ) + n * ω‖ ≤ ‖t + n * ω‖ + ‖t - M‖ :=
      le_of_eq_of_le (by ring_nf) (norm_sub_le (t + n * ω) (t - M))
    have e2 : ‖(M : ℂ) + n * ω‖ ≤ ‖μ * p + t + n * ω‖ + ‖μ * p + (t - M)‖ :=
      le_of_eq_of_le (by ring_nf) (norm_sub_le (μ * p + t + n * ω) (μ * p + (t - M)))
    have := norm_add_le (μ * p) (t - M)
    constructor <;> linarith [norm_nonneg (μ * p)]
  have hsum0 : 0 ≤ ∑ q ∈ Q, ‖q‖ := sum_nonneg fun q _ => norm_nonneg q
  have hM0 : (M : ℂ) ∈ S := by
    refine ⟨fun n => (hr _ ?_).1, fun hq => ?_⟩
    · have := (hgood M (Metric.mem_ball_self one_pos) n).1
      linarith [le_max_right R r, le_max_left (max R r) 0]
    · have := (hgood M (Metric.mem_ball_self one_pos) 0).2
      rw [Nat.cast_zero, zero_mul, add_zero] at this
      linarith [single_le_sum (fun q _ => norm_nonneg q) hq (f := fun q : ℂ => ‖q‖),
        le_max_right (max R r) 0]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hl hr' hconn hM0 ?_ ⟨hs, hsQ⟩
  filter_upwards [Metric.ball_mem_nhds (M : ℂ) one_pos] with t ht
  exact hR t (fun n => ⟨by linarith [(hgood t ht n).1, le_max_left R r, le_max_left (max R r) 0],
    by linarith [(hgood t ht n).2, le_max_left R r, le_max_left (max R r) 0]⟩) l

/-- **The regularised product moves by the regularised product of the multiplier.** -/
theorem IsMovedBy.moves_regStepSolution (hm : IsMovedBy ι x K p μ ω L v G Q)
    (hB : IsStep b L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {g : B} (hG : IsRegular G g Q)
    (hκ : ∀ l, ι (-(ω⁻¹ • a)) * x l = x l * ι (-(ω⁻¹ • a)) + x l * ι g) {s : ℂ}
    (hs : s ∈ regStepSet F ω) (hsQ : μ * p + s ∈ regSet 1 Q) :
    Moves ι x K p (regStepSolution b ω (-(ω⁻¹ • a)) s)
      fun z => regProd 1 G g (μ * z + s) := by
  have hκ' : ∀ c : ℂ, Moves ι x K p (NormedSpace.exp (c • -(ω⁻¹ • a)))
      fun _ => NormedSpace.exp (c • g) := by
    intro c
    refine Moves.exp hm.eq_zero isOpen_univ (Set.mem_univ p) (fun _ _ => analyticAt_const) fun l => ?_
    rw [map_smul, smul_mul_assoc, hκ, smul_add, mul_smul_comm]
    congr 1
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [hm.eq_zero l l.zero_le]
    rw [sum_eq_single_of_mem 0 (mem_range.2 hK) fun n _ hn => by simp [jet_const, hn]]
    simp
  have hG' : ∀ m : ℕ, AnalyticAt ℂ (fun z => G (μ * z + s + ((m : ℂ) + 1))) p := fun m =>
    (hG.analytic _ (by simpa using hsQ m)).comp_of_eq
      (f := fun z => μ * z + s + ((m : ℂ) + 1)) (by fun_prop) rfl
  have hfac : ∀ m : ℕ, Moves ι x K p (stepSolution b ω (s + ((m : ℂ) + 1)) *
      NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a))))
      fun z => regFactor 1 G g m (μ * z + s) := by
    intro m
    rw [← neg_smul]
    refine (((hm.moves_stepSolution hB hω (add_natCast_mem_stepSet hs m)
      (by rw [← add_assoc]; simpa using hsQ m)).mul hm.eq_zero (hκ' _) ?_
      analyticAt_const)).congr (.of_eq (funext fun z => ?_))
    · simpa only [← add_assoc] using hG' m
    · simp only [regFactor, one_mul, ← add_assoc]
  have hpart : ∀ N, Moves ι x K p (NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) •
      -(ω⁻¹ • a)) * ∏ m ∈ range N, (stepSolution b ω (s + ((m : ℂ) + 1)) *
        NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a)))))
      fun z => regPartial 1 G g N (μ * z + s) := by
    intro N
    have hfa : ∀ m, AnalyticAt ℂ (fun z => regFactor 1 G g m (μ * z + s)) p := fun m => by
      refine AnalyticAt.congr ((hG' m).mul (analyticAt_const
        (v := NormedSpace.exp ((-((m : ℂ) + 1)⁻¹) • g)))) (.of_eq (funext fun z => ?_))
      simp [regFactor]
    have hprod : Moves ι x K p (∏ m ∈ range N, (stepSolution b ω (s + ((m : ℂ) + 1)) *
        NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • -(ω⁻¹ • a)))))
        fun z => ∏ m ∈ range N, regFactor 1 G g m (μ * z + s) := by
      induction N with
      | zero => simpa using Moves.one hm.eq_zero
      | succ N ih =>
        simp only [prod_range_succ]
        exact ih.mul hm.eq_zero (hfac N) (Finset.analyticAt_fun_prod _ fun m _ => hfa m) (hfa N)
    refine ((hκ' _).mul hm.eq_zero hprod analyticAt_const
      (Finset.analyticAt_fun_prod _ fun m _ => hfa m)).congr (.of_eq (funext fun z => ?_))
    simp [regPartial_eq]
  refine Moves.tendsto (Eventually.of_forall hpart) (hB.regStepSolution_spec hω hs).1 fun n _ => ?_
  have hO : IsOpen ((fun z => μ * z + s) ⁻¹' regSet 1 Q) :=
    (isOpen_regSet (.inl rfl) Q).preimage (by fun_prop)
  refine tendsto_jet hO ((hG.tendstoLocallyUniformlyOn (.inl rfl)).comp (fun z => μ * z + s)
    (fun z hz => hz) (by fun_prop)) (fun N z hz => ?_) hsQ n
  exact (hG.analyticAt_regPartial hz N).comp_of_eq (f := fun z => μ * z + s) (by fun_prop) rfl

end QuantumGroup.GTL
