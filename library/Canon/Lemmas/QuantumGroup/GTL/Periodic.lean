/-
Periodic functions with finitely many poles modulo the integers and limits at both ends.
-/
import Canon.Lemmas.QuantumGroup.GTL.PeriodicKernel
import Mathlib.Analysis.Complex.Liouville

/-!
# Residue expansion of periodic functions

A function of period one, analytic outside finitely many classes modulo `ℤ`, polar there and with
limits at `±i∞`, is a constant plus a combination of powers of the periodic kernel.  Hence its
expansions in `exp (2πiu)` far up and far down have as coefficients the sums of the residues of
`exp (2πimu)` times the function.

## Main results

* `QuantumGroup.GTL.hasSum_of_periodic`
-/

noncomputable section

open Filter Topology Finset Complex
open scoped Real

namespace QuantumGroup.GTL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The upper end of the period strip. -/
abbrev upperEnd : Filter ℂ := comap Complex.im atTop ⊓ 𝓟 {u | |u.re| ≤ 1}

/-- The lower end of the period strip. -/
abbrev lowerEnd : Filter ℂ := comap Complex.im atBot ⊓ 𝓟 {u | |u.re| ≤ 1}

/-- The coefficients of a scalar function times a constant. -/
theorem jet_smul_const {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) (c : E) (l : ℕ) :
    jet (fun z => f z • c) p l = jet f p l • c :=
  jet_clm (ContinuousLinearMap.toSpanSingleton ℂ c) hf l

/-- The residue of `exp (2πimu)` times a translate of a power of the kernel. -/
theorem jet_exp_mul_kernelFactor (m : ℤ) (p : ℂ) (l : ℕ) :
    2 * π * I * jet (fun u => exp (2 * π * I * m * u) * kernelFactor (u - p) ^ (l + 1)) p l =
      ((Ring.choose (m - 1) l : ℤ) : ℂ) * exp (2 * π * I * m * p) := by
  have h : (fun u => exp (2 * π * I * m * u) * kernelFactor (u - p) ^ (l + 1)) = fun u =>
      exp (2 * π * I * m * p) •
        (fun t => exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1)) (u - p) := by
    funext u
    rw [smul_eq_mul, ← mul_assoc, ← exp_add]
    ring_nf
  have ha : AnalyticAt ℂ (fun t => exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1)) 0 :=
    (analyticAt_exp_mul m 0).mul (analyticAt_kernelFactor_zero.pow _)
  have ha' : AnalyticAt ℂ (fun u => exp (2 * π * I * m * (u - p)) *
      kernelFactor (u - p) ^ (l + 1)) p :=
    AnalyticAt.comp_of_eq ha (analyticAt_id.sub analyticAt_const) (sub_self p)
  rw [h, jet_smul ha',
    jet_comp_sub (fun t => exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1)),
    ← kernelResidue, smul_eq_mul, ← two_pi_I_mul_kernelResidue]
  ring

theorem tendsto_periodicKernel_top (p : ℂ) :
    Tendsto (fun u => periodicKernel (u - p)) upperEnd (𝓝 (-1)) := by
  have h : Tendsto (fun u => exp (2 * π * I * (u - p))) upperEnd (𝓝 0) := by
    refine tendsto_exp_nhds_zero_iff.2 ?_
    have him : Tendsto (fun u : ℂ => -(2 * π) * u.im + 2 * π * p.im) upperEnd atBot :=
      tendsto_atBot_add_const_right _ _
        ((tendsto_comap.mono_left inf_le_left).const_mul_atTop_of_neg
          (by have := Real.pi_pos; linarith))
    refine him.congr fun u => ?_
    simp [mul_re, mul_im]
    ring
  simpa [periodicKernel, inv_neg] using (h.sub_const 1).inv₀ (by norm_num)

theorem tendsto_periodicKernel_bot (p : ℂ) :
    Tendsto (fun u => periodicKernel (u - p)) lowerEnd (𝓝 0) := by
  have h : Tendsto (fun u => exp (-(2 * π * I * (u - p)))) lowerEnd (𝓝 0) := by
    refine tendsto_exp_nhds_zero_iff.2 ?_
    have him : Tendsto (fun u : ℂ => 2 * π * u.im + -(2 * π * p.im)) lowerEnd atBot :=
      tendsto_atBot_add_const_right _ _
        ((tendsto_comap.mono_left inf_le_left).const_mul_atBot
          (by have := Real.pi_pos; linarith))
    refine him.congr fun u => ?_
    simp [mul_re, mul_im]
    ring
  have h2 := h.mul ((tendsto_const_nhds.sub h).inv₀ (by simp : (1 : ℂ) - 0 ≠ 0))
  rw [zero_mul] at h2
  refine h2.congr fun u => ?_
  rw [periodicKernel, exp_neg, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ (exp_ne_zero _)]

theorem upperEnd_neBot : NeBot upperEnd :=
  neBot_of_le (f := Filter.map (fun y : ℝ => (y : ℂ) * I) atTop)
    (le_inf (tendsto_comap_iff.2 (by
      simp only [Function.comp_def, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, mul_one, mul_zero, add_zero]
      exact fun _ h => h))
      (by simp))

theorem lowerEnd_neBot : NeBot lowerEnd :=
  neBot_of_le (f := Filter.map (fun y : ℝ => (y : ℂ) * I) atBot)
    (le_inf (tendsto_comap_iff.2 (by
      simp only [Function.comp_def, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, mul_one, mul_zero, add_zero]
      exact fun _ h => h))
      (by simp))

/-- Near a point, a translate of the integers is missed except possibly at the point. -/
theorem eventually_ne_add_int (p u : ℂ) : ∀ᶠ v in 𝓝[≠] u, ∀ n : ℤ, v ≠ p + n := by
  by_cases hu : ∀ n : ℤ, u - p ≠ n
  · have hc : ContinuousAt (fun v => exp (2 * π * I * (v - p)) - 1) u := by fun_prop
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (hc.eventually_ne (exp_sub_one_ne_zero hu))] with v hv n hn
    apply hv
    rw [hn, add_sub_cancel_left, show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring,
      exp_int_mul_two_pi_mul_I, sub_self]
  · obtain ⟨k, hk⟩ := not_forall_not.1 hu
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds u one_pos),
      self_mem_nhdsWithin] with v hv hne n hn
    rw [dist_eq, hn, show p + n - u = ((n - k : ℤ) : ℂ) by
      push_cast; linear_combination -hk, norm_intCast, ← Int.cast_abs] at hv
    have : n = k := by
      have : |n - k| < 1 := by exact_mod_cast hv
      exact Int.sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
    exact hne (by rw [Set.mem_singleton_iff, hn, this]; linear_combination -hk)

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- An entire function of period one with limits at both ends of the period strip is constant,
equal to both limits. -/
theorem eq_limit_of_periodic {F : ℂ → E} (hF : Differentiable ℂ F)
    (hper : Function.Periodic F 1) {A B : E} (hA : Tendsto F upperEnd (𝓝 A))
    (hB : Tendsto F lowerEnd (𝓝 B)) : (∀ u, F u = B) ∧ A = B := by
  have hb : Bornology.IsBounded (Set.range F) := by
    obtain ⟨R₁, h₁⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_inf_principal.1
      (hA.norm.eventually (eventually_le_nhds (lt_add_one ‖A‖)))))
    obtain ⟨R₂, h₂⟩ := eventually_atBot.1 (eventually_comap.1 (eventually_inf_principal.1
      (hB.norm.eventually (eventually_le_nhds (lt_add_one ‖B‖)))))
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (1 + |R₁| + |R₂|)).image
      hF.continuous).isBounded.exists_norm_le
    refine (isBounded_iff_forall_norm_le).2 ⟨max M (max (‖A‖ + 1) (‖B‖ + 1)), ?_⟩
    rintro _ ⟨u, rfl⟩
    set v := u - (⌊u.re⌋ : ℤ) with hv
    have hFv : F u = F v := by
      rw [hv]
      simpa using (hper.sub_int_mul_eq (x := u) ⌊u.re⌋).symm
    have hre : |v.re| ≤ 1 := by
      rw [abs_le, show v.re = Int.fract u.re by rw [hv, sub_re, intCast_re]; rfl]
      exact ⟨by linarith [Int.fract_nonneg u.re], (Int.fract_lt_one u.re).le⟩
    rw [hFv]
    rcases le_or_gt R₁ v.im with h | h
    · exact (h₁ _ h v rfl hre).trans ((le_max_left _ _).trans (le_max_right _ _))
    rcases le_or_gt v.im R₂ with h' | h'
    · exact (h₂ _ h' v rfl hre).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine (hM _ ⟨v, ?_, rfl⟩).trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    have him : |v.im| ≤ |R₁| + |R₂| := abs_le.2
      ⟨by linarith [neg_abs_le R₂, abs_nonneg R₁], by linarith [le_abs_self R₁, abs_nonneg R₂]⟩
    linarith [norm_le_abs_re_add_abs_im v]
  have hconst := hF.apply_eq_apply_of_bounded hb
  have := upperEnd_neBot
  have := lowerEnd_neBot
  have hA0 : F 0 = A := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun u => hconst 0 u) hA
  have hB0 : F 0 = B := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun u => hconst 0 u) hB
  exact ⟨fun u => (hconst u 0).trans hB0, hA0.symm.trans hB0⟩

/-- **Residue expansion of a periodic function.**  Let `f` have period one, be analytic outside
`P + ℤ`, with poles of order at most `K` at the points of `P`, and have limits `Lp`, `Lm` at
`±i∞`.  If `T m` is `2πi` times the sum over `P` of the residues of `exp (2πimu) f u`, then
`T 0 = Lm - Lp` and `-T (-k)`, `T k` are the coefficients of the expansions at the two ends. -/
theorem hasSum_of_periodic (P : Finset ℂ)
    (hP : ∀ a ∈ P, ∀ b ∈ P, ∀ n : ℤ, a - b = n → n = 0) (K : ℕ) (f : ℂ → E)
    (h : ℂ → ℕ → ℂ → E)
    (hper : ∀ u, (∀ p ∈ P, ∀ n : ℤ, u ≠ p + n) → f (u + 1) = f u)
    (han : ∀ u, (∀ p ∈ P, ∀ n : ℤ, u ≠ p + n) → AnalyticAt ℂ f u)
    (hh : ∀ p ∈ P, ∀ l, AnalyticAt ℂ (h p l) p)
    (hpole : ∀ p ∈ P, ∃ h0 : ℂ → E, AnalyticAt ℂ h0 p ∧
      f =ᶠ[𝓝[≠] p] fun u => h0 u + ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • h p l u)
    (Lp Lm : E) (htop : Tendsto f upperEnd (𝓝 Lp)) (hbot : Tendsto f lowerEnd (𝓝 Lm))
    (T : ℤ → E)
    (hT : ∀ m : ℤ, T m = (2 * Real.pi * Complex.I) • ∑ p ∈ P, ∑ l ∈ range K,
      jet (fun u => Complex.exp (2 * Real.pi * Complex.I * m * u) • h p l u) p l) :
    T 0 = Lm - Lp ∧ ∃ R : ℝ, ∀ u : ℂ,
      (R < u.im → HasSum (fun k : ℕ => Complex.exp (2 * Real.pi * Complex.I * u) ^ k •
        (if k = 0 then Lp else -T (-(k : ℤ)))) (f u)) ∧
      (u.im < -R → HasSum (fun k : ℕ => (Complex.exp (2 * Real.pi * Complex.I * u))⁻¹ ^ k •
        (if k = 0 then Lm else T k)) (f u)) := by
  choose! h₀ h₀a hf using hpole
  have hex : ∀ p ∈ P, ∃ (C : ℕ → E) (g : ℂ → E), AnalyticAt ℂ g p ∧
      (fun u => h₀ p u + ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • h p l u) =ᶠ[𝓝[≠] p]
        fun u => g u + ∑ l ∈ range K, periodicKernel (u - p) ^ (l + 1) • C l :=
    fun p hp => exists_kernel_combination (h₀a p hp) (hh p hp)
  choose! C g hga hgeq using hex
  let Off : ℂ → Prop := fun u => ∀ p ∈ P, ∀ n : ℤ, u ≠ p + n
  let S : ℂ → E := fun u => ∑ p ∈ P, ∑ l ∈ range K, periodicKernel (u - p) ^ (l + 1) • C p l
  let G : ℂ → E := fun u => f u - S u
  have hOff : ∀ u, ∀ᶠ v in 𝓝[≠] u, Off v := fun u =>
    (P.eventually_all).2 fun p _ => eventually_ne_add_int p u
  have hOff_add : ∀ u, Off u → ∀ m : ℤ, Off (u + m) := fun u hu m p hp n hn =>
    hu p hp (n - m) (by push_cast; linear_combination hn)
  have hfper : ∀ u, Off u → ∀ m : ℤ, f (u + m) = f u := by
    intro u hu m
    induction m using Int.inductionOn' (b := 0) with
    | zero => simp
    | succ k _ hk => rw [← hk, ← hper _ (hOff_add u hu k)]; congr 1; push_cast; ring
    | pred k _ hk => rw [← hk, ← hper _ (hOff_add u hu (k - 1))]; congr 1; push_cast; ring
  have hSper : ∀ u (m : ℤ), S (u + m) = S u := fun u m => by
    simp only [S]
    refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
    rw [add_sub_right_comm, periodicKernel_add_int]
  have hGper : ∀ u, Off u → ∀ m : ℤ, G (u + m) = G u := fun u hu m => by
    simp only [G, hfper u hu m, hSper u m]
  have hterm : ∀ {u p : ℂ}, (∀ n : ℤ, u ≠ p + n) → ∀ l : ℕ,
      AnalyticAt ℂ (fun v => periodicKernel (v - p) ^ (l + 1) • C p l) u := fun {u p} hu l =>
    (((analyticAt_periodicKernel (t := u - p) fun n hn => hu n (by linear_combination hn)).comp
      (f := fun v => v - p) (analyticAt_id.sub analyticAt_const)).fun_pow _).fun_smul
      analyticAt_const
  have hGa : ∀ u, Off u → AnalyticAt ℂ G u := fun u hu =>
    (han u hu).fun_sub (Finset.analyticAt_fun_sum _ fun p hp =>
      Finset.analyticAt_fun_sum _ fun l _ => hterm (hu p hp) l)
  -- near every point `G` is the restriction of an analytic function
  have hloc : ∀ u, ∃ G' : ℂ → E, AnalyticAt ℂ G' u ∧ G =ᶠ[𝓝[≠] u] G' := by
    intro u
    by_cases hu : Off u
    · exact ⟨G, hGa u hu, EventuallyEq.rfl⟩
    simp only [Off, not_forall, not_not] at hu
    obtain ⟨p, hp, n, rfl⟩ := hu
    let G₀ : ℂ → E := fun v =>
      g p v - ∑ q ∈ P.erase p, ∑ l ∈ range K, periodicKernel (v - q) ^ (l + 1) • C q l
    have hG₀a : AnalyticAt ℂ G₀ p := (hga p hp).fun_sub (Finset.analyticAt_fun_sum _ fun q hq =>
      Finset.analyticAt_fun_sum _ fun l _ => hterm (fun k hk => (Finset.ne_of_mem_erase hq).symm (by
        rw [hP p hp q (Finset.mem_of_mem_erase hq) k (by linear_combination hk), Int.cast_zero,
          add_zero] at hk
        exact hk)) l)
    have hG₀ : G =ᶠ[𝓝[≠] p] G₀ := by
      filter_upwards [hf p hp, hgeq p hp] with v hv hv'
      simp only [G, S, G₀, hv, hv', ← Finset.add_sum_erase P _ hp]
      abel
    refine ⟨fun v => G₀ (v - n), AnalyticAt.comp_of_eq hG₀a
      (analyticAt_id.sub analyticAt_const) (add_sub_cancel_right p _), ?_⟩
    have htr : Tendsto (fun v : ℂ => v - n) (𝓝[≠] (p + n)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun v : ℂ => v - n) (𝓝 (p + n)) (𝓝 (p + n - n)) :=
          (continuous_id.sub continuous_const).tendsto _
        rw [add_sub_cancel_right] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        simpa [sub_eq_iff_eq_add] using hv
    filter_upwards [htr.eventually hG₀, hOff (p + n)] with v hv hvOff
    rw [← hv, ← hGper _ hvOff (-n), Int.cast_neg, ← sub_eq_add_neg]
  choose G' hG'a hG' using hloc
  let F : ℂ → E := fun u => G' u u
  have huniq : ∀ {g₁ g₂ : ℂ → E} {v : ℂ}, AnalyticAt ℂ g₁ v → AnalyticAt ℂ g₂ v →
      g₁ =ᶠ[𝓝[≠] v] g₂ → g₁ v = g₂ v := fun h₁ h₂ he =>
    ((h₁.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h₂.continuousAt).1 he).eq_of_nhds
  have hFloc : ∀ u, F =ᶠ[𝓝 u] G' u := fun u => by
    have h1 := eventually_nhdsWithin_iff.1 (hG' u)
    filter_upwards [eventually_eventually_nhds.2 h1, (hG'a u).eventually_analyticAt] with v hv hva
    rcases eq_or_ne v u with rfl | hne
    · rfl
    refine huniq (g₁ := G' v) (hG'a v) hva ((hG' v).symm.trans ?_)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hv,
      eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.eventually_mem hne)] with w hw hw'
    exact hw hw'
  have hFd : Differentiable ℂ F := fun u => ((hG'a u).congr (hFloc u).symm).differentiableAt
  have hFG : ∀ u, Off u → F u = G u := fun u hu =>
    huniq (g₁ := G' u) (hG'a u) (hGa u hu) (hG' u).symm
  have hFper : Function.Periodic F 1 := fun u => by
    refine huniq (g₁ := fun v => G' (u + 1) (v + 1)) (g₂ := G' u)
      (AnalyticAt.comp_of_eq (hG'a (u + 1)) (analyticAt_id.add analyticAt_const) rfl) (hG'a u) ?_
    have htr : Tendsto (fun v : ℂ => v + 1) (𝓝[≠] u) (𝓝[≠] (u + 1)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨((continuous_id.add continuous_const).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      simpa using hv
    filter_upwards [htr.eventually (hG' (u + 1)), hG' u, hOff u] with v hv hv' hvOff
    rw [← hv, ← hv']
    simpa using hGper v hvOff 1
  set R : ℝ := ∑ p ∈ P, |p.im| with hR
  have hle : ∀ p ∈ P, |p.im| ≤ R := fun p hp =>
    Finset.single_le_sum (f := fun p : ℂ => |p.im|) (fun _ _ => abs_nonneg _) hp
  have hfar : ∀ u : ℂ, R < |u.im| → Off u := fun u hu p hp n hn => by
    have := hle p hp
    rw [hn, add_im, intCast_im, add_zero] at hu
    linarith
  have hlim : ∀ {L : Filter ℂ} {Lf : E} {κ : ℂ}, (∀ᶠ u in L, R < |u.im|) →
      Tendsto f L (𝓝 Lf) → (∀ p, Tendsto (fun u => periodicKernel (u - p)) L (𝓝 κ)) →
      Tendsto F L (𝓝 (Lf - ∑ p ∈ P, ∑ l ∈ range K, κ ^ (l + 1) • C p l)) := by
    intro L Lf κ hL hfL hκ
    refine Tendsto.congr' ?_ (hfL.sub (tendsto_finsetSum P fun p _ =>
      tendsto_finsetSum (range K) fun l _ => ((hκ p).pow (l + 1)).smul_const (C p l)))
    filter_upwards [hL] with u hu
    rw [hFG u (hfar u hu)]
  have hA := hlim ((tendsto_abs_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)).eventually
    (eventually_gt_atTop R)) htop tendsto_periodicKernel_top
  have hB := hlim ((tendsto_abs_atBot_atTop.comp (tendsto_comap.mono_left inf_le_left)).eventually
    (eventually_gt_atTop R)) hbot tendsto_periodicKernel_bot
  simp only [zero_pow (Nat.succ_ne_zero _), zero_smul, sum_const_zero, sub_zero] at hB
  obtain ⟨hFc, hLp⟩ := eq_limit_of_periodic hFd hFper hA hB
  have hfS : ∀ u, Off u → f u = Lm + S u := fun u hu => by
    have := (hFG u hu).symm.trans (hFc u)
    simp only [G] at this
    rw [← this, sub_add_cancel]
  -- the residues are those of the powers of the kernel
  have hres : ∀ p ∈ P, ∀ m : ℤ, (2 * π * I) • ∑ l ∈ range K,
      jet (fun u => exp (2 * π * I * m * u) • h p l u) p l =
        ∑ l ∈ range K,
          (((Ring.choose (m - 1) l : ℤ) : ℂ) * exp (2 * π * I * m * p)) • C p l := by
    intro p hp m
    let e : ℂ → ℂ := fun u => exp (2 * π * I * m * u)
    let k : ℕ → ℂ → ℂ := fun l u => e u * kernelFactor (u - p) ^ (l + 1)
    have hka : ∀ l, AnalyticAt ℂ (k l) p := fun l => (analyticAt_exp_mul m p).mul
      ((AnalyticAt.comp_of_eq (g := kernelFactor) analyticAt_kernelFactor_zero
        (analyticAt_id.sub analyticAt_const) (sub_self p)).pow _)
    have ha₁ : ∀ l, AnalyticAt ℂ (fun u => e u • h p l u) p := fun l =>
      (analyticAt_exp_mul m p).fun_smul (hh p hp l)
    have ha₂ : ∀ l, AnalyticAt ℂ (fun u => k l u • C p l) p := fun l =>
      (hka l).fun_smul analyticAt_const
    have hz := sum_jet_eq_zero_of_polar (h₀ := fun u => e u • (h₀ p u - g p u)) (K := K)
      (h := fun l u => e u • h p l u - k l u • C p l)
      ((analyticAt_exp_mul m p).fun_smul ((h₀a p hp).fun_sub (hga p hp)))
      (fun l _ => (ha₁ l).fun_sub (ha₂ l)) (by
        filter_upwards [hgeq p hp] with u hu
        simp only [k, mul_smul, ← smul_sub, smul_comm (((u - p) ^ (_ + 1))⁻¹) (e u),
          ← Finset.smul_sum, ← smul_add]
        rw [← sub_eq_zero] at hu
        conv_rhs => rw [← smul_zero (e u), ← hu]
        congr 1
        simp only [smul_sub, Finset.sum_sub_distrib, periodicKernel_eq, mul_pow, inv_pow,
          mul_smul]
        abel)
    rw [sum_congr rfl fun l _ => jet_sub (ha₁ l) (ha₂ l) l, Finset.sum_sub_distrib,
      sub_eq_zero] at hz
    rw [hz, Finset.smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [jet_smul_const (hka l), smul_smul, jet_exp_mul_kernelFactor]
  have hTC : ∀ m : ℤ, T m = ∑ p ∈ P, ∑ l ∈ range K,
      (((Ring.choose (m - 1) l : ℤ) : ℂ) * exp (2 * π * I * m * p)) • C p l := fun m => by
    rw [hT, Finset.smul_sum]
    exact sum_congr rfl fun p hp => hres p hp m
  have hchoose : ∀ l, ((Ring.choose (-1 : ℤ) l : ℤ) : ℂ) = (-1) ^ l := fun l => by
    rw [Ring.choose_neg, show (1 : ℤ) + l - 1 = (l : ℤ) by ring, Ring.choose_natCast,
      Nat.choose_self, Units.smul_def, Int.coe_negOnePow_natCast]
    simp
  have hT0 : Lp = Lm - T 0 := by
    rw [sub_eq_iff_eq_add'] at hLp
    rw [hLp, hTC, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ rfl (sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [show (0 : ℤ) - 1 = -1 from rfl, hchoose, Int.cast_zero, mul_zero, zero_mul, exp_zero,
      mul_one, ← neg_smul]
    congr 1
    ring
  refine ⟨by rw [hT0]; abel, R, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rw [hfS u (hfar u (hu.trans_le (le_abs_self _)))]
    have hs := (hasSum_ite_eq (0 : ℕ) Lm).add (hasSum_sum (s := P) fun p hp =>
      hasSum_sum (s := range K) fun l _ => (hasSum_periodicKernel_top l (t := u - p)
        (by rw [sub_im]; linarith [(abs_le.1 (hle p hp)).2])).smul_const (C p l))
    refine hs.congr_fun fun k => ?_
    have hq : ∀ p : ℂ, exp (2 * π * I * (u - p)) ^ k =
        exp (2 * π * I * u) ^ k * exp (2 * π * I * ((-(k : ℤ) : ℤ) : ℂ) * p) := fun p => by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      push_cast
      ring_nf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [if_pos rfl, if_pos rfl, hT0, hTC, pow_zero, one_smul, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      refine congrArg _ (sum_congr rfl fun p _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun l _ => ?_
      simp
    · rw [if_neg hk.ne', if_neg hk.ne', zero_add, hTC, ← Finset.sum_neg_distrib, Finset.smul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [hq, ← neg_smul, smul_smul]
      congr 1
      ring
  · rw [hfS u (hfar u (by linarith [neg_le_abs u.im]))]
    have hs := (hasSum_ite_eq (0 : ℕ) Lm).add (hasSum_sum (s := P) fun p hp =>
      hasSum_sum (s := range K) fun l _ => (hasSum_periodicKernel_bot l (t := u - p)
        (by rw [sub_im]; linarith [(abs_le.1 (hle p hp)).1])).smul_const (C p l))
    refine hs.congr_fun fun k => ?_
    have hq : ∀ p : ℂ, (exp (2 * π * I * (u - p)))⁻¹ ^ k =
        (exp (2 * π * I * u))⁻¹ ^ k * exp (2 * π * I * ((k : ℤ) : ℂ) * p) := fun p => by
      rw [← exp_neg, ← exp_neg, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      push_cast
      ring_nf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_neg hk.ne', if_neg hk.ne', zero_add, hTC, Finset.smul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [if_neg hk.ne', hq, smul_smul]
      congr 1
      ring

end QuantumGroup.GTL

end
