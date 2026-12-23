import Canon.Lemmas.FurtherNotions.AbelianQKZ.Asymptotics

/-!
# The asymptotic expansion of the step solutions

For a step `B` and every `ω ≠ 0` the product of the `B (w + n ω)`, `n ≥ 0`, has an expansion
`1 + c₁ / w + c₂ / w² + …` in every half-plane `Re (w / ω) > m`, and it is analytic and invertible
where `Re (w / ω)` is large.

## Main results

* `QuantumGroup.GTL.IsStep.stepSolution_spec_of_ne_zero`
* `QuantumGroup.GTL.IsStep.exists_expansion`
* `QuantumGroup.GTL.IsStep.exists_forall_mem_stepSet`
-/

noncomputable section

open Filter Topology Finset Asymptotics

namespace QuantumGroup.GTL

section Expansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An analytic function is its Taylor polynomial up to a power of the variable. -/
theorem exists_eq_sum_jet_add {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    ∃ h : ℂ → E, AnalyticAt ℂ h 0 ∧
      ∀ x, f x = ∑ n ∈ range N, x ^ n • jet f 0 n + x ^ N • h x := by
  induction N generalizing f with
  | zero => exact ⟨f, hf, fun x => by simp⟩
  | succ N ih =>
    obtain ⟨h, hh, he⟩ := ih (analyticAt_dslope hf)
    refine ⟨h, hh, fun x => ?_⟩
    have h1 := sub_smul_dslope f 0 x
    rw [sub_zero] at h1
    rw [sum_range_succ', ← sub_add_cancel (f x) (f 0), ← h1, he x, smul_add, smul_sum, jet_zero,
      pow_zero, one_smul]
    simp only [jet_succ, smul_smul, ← pow_succ']
    abel

/-- A sum of different inverse powers is small only if its coefficients vanish. -/
theorem eq_zero_of_sum_isBigO {l : Filter ℂ} [l.NeBot] (hl : l ≤ cocompact ℂ) {a : ℕ → E} {N : ℕ}
    (h : (fun w : ℂ => ∑ n ∈ range N, (w ^ n)⁻¹ • a n) =O[l] fun w => (w ^ N)⁻¹) :
    ∀ n < N, a n = 0 := by
  have hinv : Tendsto (fun w : ℂ => w⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left
    (hl.trans_eq Metric.cobounded_eq_cocompact.symm)
  have hpow : ∀ k : ℕ, (fun w : ℂ => (w ^ (k + 1))⁻¹) =O[l] fun w => (w ^ k)⁻¹ := fun k => by
    have h1 : (fun w : ℂ => w⁻¹) =O[l] fun _ => (1 : ℂ) := hinv.isBigO_one ℂ
    exact ((isBigO_refl (fun w : ℂ => (w ^ k)⁻¹) l).mul h1).congr
      (fun w => by rw [pow_succ, mul_inv]) fun w => mul_one _
  induction N with
  | zero => simp
  | succ N ih =>
    have hlast : (fun w : ℂ => (w ^ N)⁻¹ • a N) =O[l] fun w => (w ^ N)⁻¹ :=
      .of_bound ‖a N‖ (.of_forall fun w => by rw [norm_smul, mul_comm])
    have h0 := ih (((h.trans (hpow N)).sub hlast).congr_left fun w => by
      rw [sum_range_succ, add_sub_cancel_right])
    intro n hn
    rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with hn | rfl
    · exact h0 n hn
    have h1 : (fun w : ℂ => (w ^ n)⁻¹ • a n) =O[l] fun w => (w ^ (n + 1))⁻¹ :=
      h.congr_left fun w => by
        rw [sum_range_succ, sum_eq_zero fun k hk => by rw [h0 k (mem_range.1 hk), smul_zero],
          zero_add]
    have hne : ∀ᶠ w : ℂ in l, w ≠ 0 := hl (isCompact_singleton.compl_mem_cocompact)
    have h2 : (fun _ : ℂ => a n) =O[l] fun w => w⁻¹ := by
      have h3 := (isBigO_refl (fun w : ℂ => w ^ n) l).smul h1
      refine h3.congr' ?_ ?_
      · filter_upwards [hne] with w hw
        rw [smul_inv_smul₀ (pow_ne_zero n hw)]
      · filter_upwards [hne] with w hw
        rw [pow_succ, smul_eq_mul]
        field_simp
    have h3 := h2.trans_tendsto hinv
    exact tendsto_nhds_unique tendsto_const_nhds h3

/-- **Expansions to every order have common coefficients.** -/
theorem exists_isBigO_of_forall_exists {l : Filter ℂ} [l.NeBot] (hl : l ≤ cocompact ℂ)
    {ι : Type*} {k : ι → Filter ℂ} {i₀ : ι} (hi₀ : k i₀ = l) {f : ℂ → E} {a : E}
    (h : ∀ N, ∃ c : ℕ → E, c 0 = a ∧ ∀ i,
      (fun w => f w - ∑ n ∈ range N, (w ^ n)⁻¹ • c n) =O[k i] fun w => (w ^ N)⁻¹) :
    ∃ c : ℕ → E, c 0 = a ∧ ∀ i N,
      (fun w => f w - ∑ n ∈ range N, (w ^ n)⁻¹ • c n) =O[k i] fun w => (w ^ N)⁻¹ := by
  choose c hc0 hc using h
  have hinv : Tendsto (fun w : ℂ => w⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left
    (hl.trans_eq Metric.cobounded_eq_cocompact.symm)
  -- the expansion to a higher order gives that to a lower one
  have htrunc : ∀ M N, M ≤ N →
      (fun w => f w - ∑ n ∈ range M, (w ^ n)⁻¹ • c N n) =O[l] fun w => (w ^ M)⁻¹ := by
    intro M N hMN
    have hpow : ∀ n, M ≤ n → (fun w : ℂ => (w ^ n)⁻¹) =O[l] fun w => (w ^ M)⁻¹ := fun n hn => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 : (fun w : ℂ => (w ^ j)⁻¹) =O[l] fun _ => (1 : ℂ) := by
        simpa using ((hinv.isBigO_one ℂ).pow j)
      exact ((isBigO_refl (fun w : ℂ => (w ^ M)⁻¹) l).mul h1).congr
        (fun w => by rw [pow_add, mul_inv]) fun w => mul_one _
    have h1 := (hi₀ ▸ hc N i₀).trans (hpow N hMN)
    have h2 : (fun w : ℂ => ∑ n ∈ Ico M N, (w ^ n)⁻¹ • c N n) =O[l] fun w => (w ^ M)⁻¹ :=
      IsBigO.fun_sum fun n hn => (IsBigO.of_bound ‖c N n‖ (.of_forall fun w => by
        rw [norm_smul, mul_comm])).trans (hpow n (mem_Ico.1 hn).1)
    refine (h1.add h2).congr_left fun w => ?_
    rw [← sum_range_add_sum_Ico _ hMN]
    abel
  have heq : ∀ N n, n < N → c N n = c (n + 1) n := fun N n hn => by
    refine sub_eq_zero.1 (eq_zero_of_sum_isBigO hl (N := n + 1) (a := fun j => c N j - c (n + 1) j)
      (((htrunc (n + 1) (n + 1) le_rfl).sub (htrunc (n + 1) N hn)).congr_left fun w => ?_) n
        n.lt_succ_self)
    simp only [smul_sub, sum_sub_distrib]
    abel
  refine ⟨fun n => c (n + 1) n, hc0 1, fun i N => (hc N i).congr_left fun w => ?_⟩
  exact congrArg _ (sum_congr rfl fun n hn => by rw [heq N n (mem_range.1 hn)])

end Expansion

section Telescope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ω : ℂ}

/-- A function of `z⁻¹` of second order at infinity is, up to any order, the difference of the values
of such a function at `z` and at `z + ω`. -/
theorem exists_telescope {g : ℂ → E} (hg : AnalyticAt ℂ g 0) (hω : ω ≠ 0) (N : ℕ) :
    ∃ P h : ℂ → E, AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧ AnalyticAt ℂ h 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), x ^ 2 • g x = P x - P (x / (1 + ω * x)) + x ^ (N + 2) • h x := by
  induction N with
  | zero => exact ⟨0, g, analyticAt_const, rfl, hg, .of_forall fun x => by simp⟩
  | succ N ih =>
    obtain ⟨P, h, hP, hP0, hh, he⟩ := ih
    set u : ℂ → ℂ := fun x => ((1 + ω * x) ^ (N + 1))⁻¹
    have hu : AnalyticAt ℂ u 0 := by
      refine AnalyticAt.inv ?_ (by simp)
      fun_prop
    have hu' : deriv u 0 = -((N + 1) * ω) := by
      have h1 : HasDerivAt (fun x : ℂ => (1 + ω * x) ^ (N + 1)) ((N + 1 : ℕ) * ω) 0 := by
        have := (((hasDerivAt_id (0 : ℂ)).const_mul ω).const_add 1).fun_pow (N + 1)
        simpa using this
      have := h1.fun_inv (by simp)
      simpa using this.deriv
    set c : E := ((N + 1 : ℂ) * ω)⁻¹ • h 0 with hc
    have hN : (N + 1 : ℂ) * ω ≠ 0 := mul_ne_zero (by exact_mod_cast N.succ_ne_zero) hω
    refine ⟨fun x => P x + x ^ (N + 1) • c,
      fun x => dslope h 0 x + dslope (dslope u 0) 0 x • c, ?_, by simp [hP0], ?_, ?_⟩
    · exact hP.fun_add ((analyticAt_id.fun_pow _).fun_smul analyticAt_const)
    · exact (analyticAt_dslope hh).fun_add
        ((analyticAt_dslope (analyticAt_dslope hu)).fun_smul analyticAt_const)
    · have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + ω * x ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) (by simp)
      filter_upwards [he, h1] with x hx hx1
      have e1 : h x = h 0 + x • dslope h 0 x := by
        have := sub_smul_dslope h 0 x
        rw [sub_zero] at this
        rw [this]; abel
      have e2 : u x = 1 + x * (-((N + 1) * ω) + x * dslope (dslope u 0) 0 x) := by
        have h2 := sub_smul_dslope u 0 x
        have h3 := sub_smul_dslope (dslope u 0) 0 x
        rw [dslope_same, hu'] at h3
        simp only [sub_zero, smul_eq_mul] at h2 h3
        have h4 : u 0 = 1 := by simp [u]
        rw [h3, sub_neg_eq_add, neg_add_cancel_comm_assoc, h2, h4]
        ring
      have e3 : (x / (1 + ω * x)) ^ (N + 1) = x ^ (N + 1) * u x := by
        rw [div_pow, div_eq_mul_inv]
      rw [hx, e3, e2, e1]
      have e4 : h 0 = ((N + 1 : ℂ) * ω) • c := by rw [hc, smul_inv_smul₀ hN]
      rw [e4]
      module

end Telescope

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] {B L : ℂ → R} {a : R} {F : Finset ℂ}
  {ω : ℂ}

/-- The logarithm of a step is an analytic function of `z⁻¹` at infinity. -/
theorem IsStep.exists_analyticAt [CompleteSpace R] (h : IsStep B L a F) :
    ∃ g : ℂ → R, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝[≠] (0 : ℂ), L x⁻¹ = x ^ 2 • g x := by
  obtain ⟨r, C, hr⟩ := h.atInfty
  set g : ℂ → R := Function.update (fun x => (x ^ 2)⁻¹ • L x⁻¹) 0 a
  have hg : ∀ x ≠ 0, g x = (x ^ 2)⁻¹ • L x⁻¹ := fun x hx => Function.update_of_ne hx _ _
  have hfar : ∀ᶠ x in 𝓝[≠] (0 : ℂ), r < ‖x⁻¹‖ :=
    (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).eventually_gt_atTop r
  refine ⟨g, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_, ?_⟩
  · have hopen := eventually_eventually_nhdsWithin.2 hfar
    filter_upwards [hfar, self_mem_nhdsWithin] with x hx hx0
    have hx0' : x ≠ 0 := hx0
    have h1 : AnalyticAt ℂ (fun x : ℂ => (x ^ 2)⁻¹ • L x⁻¹) x := by
      refine AnalyticAt.fun_smul ?_ ?_
      · exact (analyticAt_id.fun_pow 2).fun_inv (by simpa using hx0')
      · exact (hr _ hx).2.1.comp_of_eq (f := fun x : ℂ => x⁻¹) (analyticAt_id.fun_inv hx0') rfl
    refine h1.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx0'] with y hy using hg y hy
  · have h0 : g 0 = a := Function.update_self ..
    rw [continuousAt_iff_punctured_nhds, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun x : ℂ => C * ‖x‖) ?_ ?_
    · filter_upwards [hfar, self_mem_nhdsWithin] with x hx hx0
      have hx0' : x ≠ 0 := hx0
      have h1 := (hr _ hx).2.2.2
      have h2 : g x - a = (x ^ 2)⁻¹ • (L x⁻¹ - ((x⁻¹) ^ 2)⁻¹ • a) := by
        rw [hg x hx0', smul_sub, smul_smul, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero 2 hx0'),
          one_smul]
      rw [norm_norm, h2, norm_smul]
      refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq ?_
      rw [norm_inv, norm_inv, norm_pow]
      have := norm_pos_iff.2 hx0'
      field_simp
    · have : Tendsto (fun x : ℂ => C * ‖x‖) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖)) :=
        (continuous_norm.tendsto 0).const_mul C
      rw [norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [hg x hx', smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hx'), one_smul]

/-- A step read backwards is a step. -/
theorem IsStep.comp_neg (h : IsStep B L a F) :
    IsStep (fun z => B (-z)) (fun z => L (-z)) a (F.image Neg.neg) := by
  classical
  obtain ⟨r, C, hr⟩ := h.atInfty
  have hF : ∀ {z : ℂ}, z ∉ F.image Neg.neg → -z ∉ F := fun {z} hz hm =>
    hz (mem_image.2 ⟨-z, hm, neg_neg z⟩)
  refine ⟨fun z => (h.meromorphic (-z)).comp_analyticAt (g := fun z : ℂ => -z) (by fun_prop),
    fun z hz => (h.analytic _ (hF hz)).comp_of_eq (f := fun z : ℂ => -z) (by fun_prop) rfl,
    fun z hz => h.isUnit _ (hF hz), r, C, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hr (-z) (by rwa [norm_neg])
  refine ⟨fun hm => ?_, h2.comp_of_eq (f := fun z : ℂ => -z) (by fun_prop) rfl, h3, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hm
    exact h1 (by rwa [neg_neg])
  · simpa [norm_neg] using h4

/-- **The products of a step converge** to analytic units, for every step `ω`. -/
theorem IsStep.stepSolution_spec_of_ne_zero [CompleteSpace R] (h : IsStep B L a F) (hω : ω ≠ 0)
    {s : ℂ} (hs : s ∈ stepSet F ω) :
    Tendsto (fun N => ∏ n ∈ range N, B (s + n * ω)) atTop (𝓝 (stepSolution B ω s)) ∧
      AnalyticAt ℂ (stepSolution B ω) s ∧ IsUnit (stepSolution B ω s) := by
  by_cases hω' : ∀ t : ℝ, t ≤ 0 → ω ≠ t
  · exact h.stepSolution_spec hω' hs
  push Not at hω'
  obtain ⟨t, ht, rfl⟩ := hω'
  have ht0 : ∀ t' : ℝ, t' ≤ 0 → -(t : ℂ) ≠ t' := fun t' ht' e => hω (by
    have : -t = t' := by exact_mod_cast e
    rw [show t = 0 by linarith, Complex.ofReal_zero])
  have e : ∀ (s : ℂ) (n : ℕ), -(-s + n * -(t : ℂ)) = s + n * t := fun s n => by ring
  have hsol : (fun s => stepSolution (fun z => B (-z)) (-t) (-s)) = stepSolution B t := by
    funext s
    simp only [stepSolution, e]
  have h1 := h.comp_neg.stepSolution_spec ht0 (s := -s) fun n hn => by
    obtain ⟨y, hy, hy'⟩ := mem_image.1 hn
    refine hs n ?_
    rwa [← e, ← hy', neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsol]
    simpa only [e] using h1.1
  · rw [← hsol]
    exact h1.2.1.comp_of_eq (f := fun z : ℂ => -z) (by fun_prop) rfl
  · rw [← hsol]
    exact h1.2.2

open FurtherNotions.AbelianQKZ in
/-- **The step solution away from its poles** is, up to any order, an analytic function of `w⁻¹`. -/
theorem IsStep.exists_stepSolution_sub_le [CompleteSpace R] (h : IsStep B L a F) (hω : ω ≠ 0)
    (N : ℕ) : ∃ G : ℂ → R, AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧ ∃ D K : ℝ, 0 < D ∧ ∀ (w : ℂ) (d : ℝ),
      D ≤ d → (∀ n : ℕ, d ≤ ‖w + n * ω‖) → w ∈ stepSet F ω ∧
        ‖stepSolution B ω w - G w⁻¹‖ ≤ K * (d ^ (N + 2))⁻¹ := by
  obtain ⟨g, hg, hgL⟩ := h.exists_analyticAt
  obtain ⟨P, k, hP, hP0, hk, hPk⟩ := exists_telescope hg hω (N + 1)
  obtain ⟨r₀, C₀, hr₀⟩ := h.atInfty
  obtain ⟨C', δ, hδ, hC', hexp⟩ := exists_norm_exp_sub_one_le (R := R)
  have hb : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hG : AnalyticAt ℂ (fun x => NormedSpace.exp (-P x)) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (-P 0)).comp_of_eq hP.fun_neg rfl
  have hG0 : NormedSpace.exp (-P 0) = 1 := by rw [hP0, neg_zero, NormedSpace.exp_zero]
  -- the three functions near zero
  obtain ⟨ρ, hρ, hnear⟩ : ∃ ρ > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ →
      L x⁻¹ = P x - P (x / (1 + ω * x)) + x ^ (N + 3) • k x ∧ ‖k x‖ ≤ ‖k 0‖ + 1 ∧
        ‖NormedSpace.exp (-P x)‖ ≤ ‖(1 : R)‖ + 1 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), ‖k x‖ ≤ ‖k 0‖ + 1 :=
      (hk.continuousAt.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
    have h2 : ∀ᶠ x in 𝓝 (0 : ℂ), ‖NormedSpace.exp (-P x)‖ ≤ ‖(1 : R)‖ + 1 := by
      have := hG.continuousAt.norm
      exact (this.eventually_lt_const (u := ‖(1 : R)‖ + 1)
        ((congrArg norm hG0).trans_lt (lt_add_one _))).mono fun _ h => h.le
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (((eventually_nhdsWithin_iff.1 hgL).and hPk).and (h1.and h2))
    refine ⟨ρ, hρ, fun x hx hxρ => ?_⟩
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hball (by rwa [dist_zero_right])
    exact ⟨(e1 hx).trans e2, e3, e4⟩
  set K : ℝ := (‖k 0‖ + 1) * (256 * ‖ω‖⁻¹)
  have hK : 0 ≤ K := by positivity
  refine ⟨fun x => NormedSpace.exp (-P x), hG, hG0, max (max ‖ω‖ (r₀ + 1)) (max (ρ⁻¹ + 1)
    (max 1 (K / δ + 1))), C' * K * (‖(1 : R)‖ + 1), hb.trans_le (by simp), fun w d hd hw => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨hd1, hd2⟩, hd3, hd4, hd5⟩ := hd
  have hd0 : 0 < d := hb.trans_le hd1
  set z : ℕ → ℂ := fun n => w + n * ω with hz
  have hpos : ∀ n : ℕ, 0 < ‖z n‖ := fun n => hd0.trans_le (hw n)
  have hne : ∀ n, z n ≠ 0 := fun n => norm_pos_iff.1 (hpos n)
  have hfar : ∀ n : ℕ, r₀ < ‖z n‖ := fun n => by linarith [hw n]
  have hmem : w ∈ stepSet F ω := fun n => (hr₀ _ (hfar n)).1
  have hsmall : ∀ n, ‖(z n)⁻¹‖ < ρ := fun n => by
    rw [norm_inv, inv_lt_comm₀ (hpos n) hρ]
    linarith [hw n]
  have hsucc : ∀ n, (z n)⁻¹ / (1 + ω * (z n)⁻¹) = (z (n + 1))⁻¹ := fun n => by
    have h1 := hne (n + 1)
    have e : z (n + 1) = z n + ω := by simp only [hz]; push_cast; ring
    rw [e] at h1 ⊢
    have h2 := hne n
    field_simp
  have hL : ∀ n, L (z n) = P (z n)⁻¹ - P (z (n + 1))⁻¹ + (z n)⁻¹ ^ (N + 3) • k (z n)⁻¹ := fun n => by
    have := (hnear _ (inv_ne_zero (hne n)) (hsmall n)).1
    rwa [inv_inv, hsucc] at this
  refine ⟨hmem, ?_⟩
  -- the sums of the logarithms
  set e : ℕ → R := fun M => -(∑ n ∈ range M, L (z n)) + P w⁻¹
  set β : ℕ → ℝ := fun M => K * (d ^ (N + 2))⁻¹ + ‖P (z M)⁻¹‖
  have heb : ∀ M, ‖e M‖ ≤ β M := fun M => by
    have e1 : e M = -(∑ n ∈ range M, (z n)⁻¹ ^ (N + 3) • k (z n)⁻¹) + P (z M)⁻¹ := by
      simp only [e, hL, sum_add_distrib]
      rw [sum_range_sub' (fun n => P (z n)⁻¹)]
      simp only [hz, Nat.cast_zero, zero_mul, add_zero]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_neg]
    have h3 : ∀ n ∈ range M, ‖(z n)⁻¹ ^ (N + 3) • k (z n)⁻¹‖ ≤
        (‖k 0‖ + 1) * (d ^ N)⁻¹ * (‖z n‖ ^ 3)⁻¹ := fun n _ => by
      rw [norm_smul, norm_pow, norm_inv, pow_add, mul_comm, mul_assoc, inv_pow, inv_pow]
      refine mul_le_mul (hnear _ (inv_ne_zero (hne n)) (hsmall n)).2.1 ?_ (by positivity)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hd0.le (hw n) N)) (by positivity)
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_cube_le hω hd1 hw M) (by positivity)).trans_eq ?_
    simp only [K]
    rw [pow_add, mul_inv]
    ring
  have hβ : Tendsto β atTop (𝓝 (K * (d ^ (N + 2))⁻¹)) := by
    have h0 : Tendsto (fun M => (z M)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1
        (tendsto_atTop_mono (f := fun M : ℕ => ‖ω‖ * M - ‖w‖) (fun M => ?_)
          (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hb))))
      have := norm_sub_le (z M) w
      rw [hz, add_sub_cancel_left, norm_mul, Complex.norm_natCast] at this
      linarith [mul_comm (M : ℝ) ‖ω‖]
    have h1 := (hP.continuousAt.tendsto.comp h0).norm.const_add (K * (d ^ (N + 2))⁻¹)
    simpa [hP0] using h1
  have hlt : K * (d ^ (N + 2))⁻¹ < δ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have h1 : K < δ * d := by
      have := (div_lt_iff₀ hδ).1 (show K / δ < d by linarith)
      linarith [mul_comm d δ]
    exact h1.trans_le (mul_le_mul_of_nonneg_left (le_self_pow₀ hd4 (by omega)) hδ.le)
  have hlim := ((h.stepSolution_spec_of_ne_zero hω hmem).1.mul_const
    (NormedSpace.exp (P w⁻¹))).sub_const 1
  have hfin := le_of_tendsto_of_tendsto hlim.norm (hβ.const_mul C')
    ((hβ.eventually (eventually_lt_nhds hlt)).mono fun M hM => by
      have e2 : ∏ n ∈ range M, B (w + n * ω) = NormedSpace.exp (-∑ n ∈ range M, L (z n)) := by
        rw [← sum_neg_distrib, cexp_sum]
        exact prod_congr rfl fun n _ => (hr₀ _ (hfar n)).2.2.1
      change ‖(∏ n ∈ range M, B (w + n * ω)) * _ - 1‖ ≤ _
      rw [e2, ← cexp_add]
      exact (hexp _ ((heb M).trans hM.le)).trans (mul_le_mul_of_nonneg_left (heb M) hC'))
  have e3 : stepSolution B ω w - NormedSpace.exp (-P w⁻¹) =
      (stepSolution B ω w * NormedSpace.exp (P w⁻¹) - 1) * NormedSpace.exp (-P w⁻¹) := by
    rw [sub_mul, one_mul, mul_assoc, ← cexp_add, add_neg_cancel, NormedSpace.exp_zero, mul_one]
  rw [e3]
  have h0 : z 0 = w := by simp [hz]
  refine (norm_mul_le _ _).trans ((mul_le_mul hfin
    (hnear w⁻¹ (inv_ne_zero (h0 ▸ hne 0)) (h0 ▸ hsmall 0)).2.2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring))

/-- The translates of a point of a half-plane by multiples of the step keep its distance. -/
theorem norm_sub_le_norm_add_natCast_mul (hω : ω ≠ 0) {m : ℝ} {w : ℂ} (hw : m < (w / ω).re)
    (n : ℕ) : ‖w‖ - |m| * ‖ω‖ ≤ ‖w + n * ω‖ := by
  set z := w / ω
  have hz : w = z * ω := (div_mul_cancel₀ w hω).symm
  rw [hz, ← add_mul, norm_mul, norm_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases le_total 0 z.re with h | h
  · have h1 : ‖z‖ ≤ ‖z + n‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
      nlinarith [n.cast_nonneg (α := ℝ), mul_nonneg h (n.cast_nonneg (α := ℝ))]
    linarith [abs_nonneg m]
  · have h1 := Complex.norm_le_abs_re_add_abs_im z
    have h2 : |z.im| ≤ ‖z + n‖ := by simpa using Complex.abs_im_le_norm (z + n)
    have h3 : |z.re| ≤ |m| := by
      rw [abs_of_nonpos h, abs_of_nonpos (hw.le.trans h)]
      linarith
    linarith

/-- The step solution is regular far out in the direction of the step. -/
theorem IsStep.exists_forall_mem_stepSet (h : IsStep B L a F) (hω : ω ≠ 0) :
    ∃ M : ℝ, ∀ w : ℂ, M < (w / ω).re → w ∈ stepSet F ω := by
  obtain ⟨r, C, hr⟩ := h.atInfty
  have hb : 0 < ‖ω‖ := norm_pos_iff.2 hω
  refine ⟨|r| / ‖ω‖, fun w hw n => (hr _ ?_).1⟩
  have h1 : (w / ω).re + n ≤ ‖w / ω + n‖ := by simpa using Complex.re_le_norm (w / ω + n)
  have h2 : w + n * ω = (w / ω + n) * ω := by rw [add_mul, div_mul_cancel₀ w hω]
  rw [h2, norm_mul]
  refine (le_abs_self r).trans_lt ?_
  rw [div_lt_iff₀ hb] at hw
  exact hw.trans_le (mul_le_mul_of_nonneg_right (by linarith [n.cast_nonneg (α := ℝ)]) hb.le)

/-- **The asymptotic expansion of the step solution** in the half-planes. -/
theorem IsStep.exists_expansion [CompleteSpace R] (h : IsStep B L a F) (hω : ω ≠ 0) :
    ∃ c : ℕ → R, c 0 = 1 ∧ ∀ (m : ℝ) (N : ℕ),
      (fun w => stepSolution B ω w - ∑ n ∈ range N, (w ^ n)⁻¹ • c n)
        =O[cocompact ℂ ⊓ 𝓟 {w | m < (w / ω).re}] fun w => (w ^ N)⁻¹ := by
  have hb : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have : (cocompact ℂ ⊓ 𝓟 {w | 0 < (w / ω).re}).NeBot := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℂ) + 1) * ω) atTop
        (cocompact ℂ ⊓ 𝓟 {w | 0 < (w / ω).re}) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun n => ?_)⟩
      · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (f := fun n : ℕ => n * ‖ω‖) (fun n => ?_)
          (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ hb.le
        have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]
        push_cast
        linarith
      · show 0 < (((n : ℂ) + 1) * ω / ω).re
        rw [mul_div_cancel_right₀ _ hω]
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity
    exact h1.neBot
  refine exists_isBigO_of_forall_exists (i₀ := (0 : ℝ)) inf_le_left rfl fun N => ?_
  obtain ⟨G, hG, hG0, D, K, hD, hw⟩ := h.exists_stepSolution_sub_le hω N
  obtain ⟨k, hk, hGk⟩ := exists_eq_sum_jet_add hG N
  refine ⟨jet G 0, hG0, fun m => ?_⟩
  have hfar : ∀ c : ℝ, ∀ᶠ w : ℂ in cocompact ℂ, c ≤ ‖w‖ := fun c =>
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop c
  -- the difference to the analytic function
  have h1 : (fun w => stepSolution B ω w - G w⁻¹) =O[cocompact ℂ ⊓ 𝓟 {w | m < (w / ω).re}]
      fun w => (w ^ N)⁻¹ := by
    refine .of_bound (|K| * 2 ^ (N + 2)) ?_
    filter_upwards [mem_inf_of_left (hfar (2 * D)), mem_inf_of_left (hfar (2 * (|m| * ‖ω‖))),
      mem_inf_of_left (hfar 1), mem_inf_of_right (mem_principal_self _)] with w hw1 hw2 hw3 hwm
    have hwm' : m < (w / ω).re := hwm
    refine (hw w (‖w‖ / 2) (by linarith) fun n => ?_).2.trans ?_
    · linarith [norm_sub_le_norm_add_natCast_mul hω hwm' n]
    · have h0 : 0 < ‖w‖ := by linarith
      refine (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans ?_
      rw [div_pow, inv_div, norm_inv, norm_pow, mul_assoc, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (abs_nonneg K)
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hw3 (by omega))
  -- the Taylor polynomial of the analytic function
  have h2 : (fun w : ℂ => (w ^ N)⁻¹ • k w⁻¹) =O[cocompact ℂ ⊓ 𝓟 {w | m < (w / ω).re}]
      fun w => (w ^ N)⁻¹ := by
    have h3 : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ ⊓ 𝓟 {w | m < (w / ω).re}) (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left (inf_le_left.trans_eq Metric.cobounded_eq_cocompact.symm)
    have h4 : (fun w : ℂ => k w⁻¹) =O[cocompact ℂ ⊓ 𝓟 {w | m < (w / ω).re}] fun _ => (1 : ℂ) :=
      (hk.continuousAt.tendsto.comp h3).isBigO_one ℂ
    exact ((isBigO_refl (fun w : ℂ => (w ^ N)⁻¹) _).smul h4).congr_right fun w => mul_one _
  refine (h1.add h2).congr_left fun w => ?_
  rw [hGk w⁻¹]
  simp only [inv_pow]
  abel

end QuantumGroup.GTL
