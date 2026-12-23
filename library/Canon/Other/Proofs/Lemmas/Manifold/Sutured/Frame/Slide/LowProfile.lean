import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Low profiles of translations

A height on `ℂ × ℝ` with the sign of the last coordinate climbs along the graph of a translation
near zero, however the translation runs. So the translation can be switched off within any small
height while the height still climbs: the switch is made on a logarithmic scale, on which its
slope at `x` is small against `1 / x`.

## Main results

* `Canon.Sutured.exists_lowProfile`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace Canon.Sutured

variable {H : ℂ × ℝ → ℝ} {U : Set (ℂ × ℝ)}

/-- On the zero level the derivative vanishes on horizontal vectors and is positive upwards. -/
private theorem fderiv_on_zeroLevel (hU : IsOpen U) (hH : DifferentiableOn ℝ H U)
    (hside : ∀ p ∈ U, (0 < H p ↔ 0 < p.2) ∧ (H p = 0 ↔ p.2 = 0))
    (hreg : ∀ p ∈ U, p.2 = 0 → fderiv ℝ H p ≠ 0) {z : ℂ} (hz : (z, (0 : ℝ)) ∈ U) :
    (∀ w, fderiv ℝ H (z, 0) (w, 0) = 0) ∧ 0 < fderiv ℝ H (z, 0) (0, 1) := by
  have hd := (hH.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have h0 : ∀ w, fderiv ℝ H (z, 0) (w, 0) = 0 := fun w => by
    have hc : Continuous fun t : ℝ => ((z + t • w, 0) : ℂ × ℝ) := by fun_prop
    have h1 : HasDerivAt (fun t : ℝ => ((z + t • w, 0) : ℂ × ℝ)) (w, 0) 0 := by
      simpa using HasDerivAt.prodMk (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z)
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    refine (hd.comp_hasDerivAt_of_eq 0 h1 (by simp)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(hU.preimage hc).mem_nhds (by simpa using hz)] with t ht
    exact (hside _ ht).2.2 rfl
  refine ⟨h0, lt_of_le_of_ne ?_ fun he => hreg _ hz rfl (ContinuousLinearMap.ext fun p => ?_)⟩
  · have hc : Continuous fun t : ℝ => ((z, t) : ℂ × ℝ) := by fun_prop
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hd.comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z) (hasDerivAt_id (0 : ℝ))))).mono_left
      (nhdsWithin_mono _ fun t (ht : t ∈ Ioi 0) => (ne_of_gt ht : t ≠ 0))) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hU.preimage hc).mem_nhds hz)] with t (ht : 0 < t) htU
    simp only [slope_def_field, Function.comp_apply, (hside _ hz).2.2 rfl, sub_zero]
    exact (div_pos ((hside _ htU).1.2 ht) ht).le
  · rw [show p = (p.1, 0) + p.2 • ((0, 1) : ℂ × ℝ) by simp, map_add, map_smul, h0, ← he]
    simp

/-- A switch from one to zero between `δ` and `δ * exp k` with slope at most `S / (k * x)`. -/
private theorem exists_logSwitch : ∃ S : ℝ, ∀ δ k : ℝ, 0 < δ → 0 < k →
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧
      (∀ x, s x ∈ Icc 0 1 ∧ (x ≤ δ → s x = 1) ∧ (δ * exp k ≤ x → s x = 0)) ∧
      ∀ x, 0 ≤ x → x ≤ δ * exp k → x * |deriv s x| ≤ S / k := by
  have hst : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hst.continuous_deriv (by simp)).continuousOn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨S, fun δ k hδ hk => ?_⟩
  let s : ℝ → ℝ := fun x => if x ≤ δ then 1 else 1 - smoothTransition (log (x / δ) / k)
  have hbelow : ∀ x < δ, s =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [eventually_lt_nhds hx] with y hy using if_pos hy.le
  have habove : ∀ x, 0 < x → s =ᶠ[𝓝 x] fun y => 1 - smoothTransition (log (y / δ) / k) :=
    fun x hx => by
      filter_upwards [eventually_gt_nhds hx] with y hy
      by_cases h : y ≤ δ
      · simp only [s, if_pos h]
        rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (log_nonpos (by positivity) ((div_le_one hδ).2 h)) hk.le), sub_zero]
      · exact if_neg h
  refine ⟨s, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ⟨?_, fun h => if_pos h, fun h => ?_⟩,
    fun x hx0 hx => ?_⟩
  · rcases lt_or_ge x δ with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hbelow x h)
    · exact (contDiffAt_const.sub (hst.contDiffAt.comp x (((contDiffAt_id.div_const δ).log
        (div_pos (hδ.trans_le h) hδ).ne').div_const k))).congr_of_eventuallyEq
        (habove x (hδ.trans_le h))
  · simp only [s]
    split_ifs
    · simp
    · exact ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩
  · have hδx : δ < x := lt_of_lt_of_le (lt_mul_of_one_lt_right hδ (one_lt_exp_iff.2 hk)) h
    simp only [s, if_neg hδx.not_ge]
    rw [smoothTransition.one_of_one_le ((one_le_div hk).2 ((le_log_iff_exp_le
      (div_pos (hδ.trans hδx) hδ)).2 ((le_div_iff₀ hδ).2 (by linarith)))), sub_self]
  rcases lt_or_ge x δ with h | h
  · rw [(hbelow x h).deriv_eq, deriv_const, abs_zero, mul_zero]
    positivity
  · have hxpos := hδ.trans_le h
    have hξ : log (x / δ) / k ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (log_nonneg ((one_le_div hδ).2 h)) hk.le, (div_le_one hk).2
        ((log_le_iff_le_exp (div_pos hxpos hδ)).2 ((div_le_iff₀ hδ).2 (by linarith)))⟩
    have hd : HasDerivAt (fun y => 1 - smoothTransition (log (y / δ) / k))
        (-(deriv smoothTransition (log (x / δ) / k) * ((1 / δ) / (x / δ) / k))) x :=
      (((hst.differentiable (by simp) _).hasDerivAt).comp x
        ((((hasDerivAt_id x).div_const δ).log (div_pos hxpos hδ).ne').div_const k)).const_sub 1
    rw [(habove x hxpos).deriv_eq, hd.deriv, abs_neg, abs_mul, abs_of_pos (a := 1 / δ / (x / δ) / k)
      (by positivity)]
    calc x * (|deriv smoothTransition (log (x / δ) / k)| * (1 / δ / (x / δ) / k))
        = |deriv smoothTransition (log (x / δ) / k)| / k := by field_simp
      _ ≤ S / k := by gcongr; exact hS _ hξ

/-- Some factor is one up to some height and zero from a small height on, and along the profile
`s L` the height `H` climbs and stays below `m`. -/
theorem exists_lowProfile (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hside : ∀ p ∈ U, (0 < H p ↔ 0 < p.2) ∧ (H p = 0 ↔ p.2 = 0))
    (hreg : ∀ p ∈ U, p.2 = 0 → fderiv ℝ H p ≠ 0) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ×ˢ Icc (0 : ℝ) 1 ⊆ U) {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) {m : ℝ} (hm : 0 < m) :
    ∃ (ε δ : ℝ) (s : ℝ → ℝ), 0 < δ ∧ δ < ε ∧ ε < m ∧ ε ≤ 1 ∧ ContDiff ℝ ∞ s ∧
      (∀ x, s x ∈ Icc 0 1 ∧ (x ≤ δ → s x = 1) ∧ (ε ≤ x → s x = 0)) ∧
      ∀ z ∈ K, ∀ x ∈ Icc 0 ε, H (z, x) < m ∧
        0 < fderiv ℝ H (z, x) (((deriv (fun y => s y * L y) x : ℝ) : ℂ), 1) := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ H) U := hH.fderiv_of_isOpen hU (WithTop.coe_le_coe.2 le_top)
  set h : ℂ × ℝ → ℝ := fun p => fderiv ℝ H p (1, 0)
  have hh : ContDiffOn ℝ 1 h U := hD.clm_apply contDiffOn_const
  have hzero := fun z (hz : z ∈ K) => fderiv_on_zeroLevel hU (hH.differentiableOn (by simp)) hside
    hreg (hKU ⟨hz, left_mem_Icc.2 zero_le_one⟩)
  -- horizontally the derivative is small near the zero level
  obtain ⟨B₀, hB₀⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ h p (0, 1))
    (((hh.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hKU)
  set B := max B₀ 0
  have hB : ∀ z ∈ K, ∀ x ∈ Icc (0 : ℝ) 1, |h (z, x)| ≤ B * x := by
    intro z hz x hx
    have hmv := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => h (z, t)) (f' := fun t => fderiv ℝ h (z, t) (0, 1)) (C := B)
      (fun t ht => ((((hh.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds
        (hKU ⟨hz, ht.1, ht.2.trans hx.2⟩))).hasFDerivAt).comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id t))).hasDerivWithinAt)
      (fun t ht => (hB₀ (z, t) ⟨hz, ht.1, ht.2.trans hx.2⟩).trans (le_max_left _ _))
      (left_mem_Icc.2 hx.1) (right_mem_Icc.2 hx.1)
    simpa [h, (hzero z hz).1, abs_of_nonneg hx.1] using hmv
  -- upwards it is bounded below
  have hup : ContinuousOn (fun p => fderiv ℝ H p (0, 1)) U :=
    hD.continuousOn.clm_apply continuousOn_const
  obtain ⟨c, hc, hcle⟩ := hK.exists_forall_le' (f := fun z => fderiv ℝ H (z, 0) (0, 1)) (a := 0)
    (hup.comp (f := fun z : ℂ => (z, (0 : ℝ))) (by fun_prop)
      fun z hz => hKU ⟨hz, left_mem_Icc.2 zero_le_one⟩)
    fun z hz => (hzero z hz).2
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ z ∈ K, c / 2 < fderiv ℝ H (z, x) (0, 1) ∧ H (z, x) < m := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hzU : U ∈ 𝓝 ((z, 0) : ℂ × ℝ) := hU.mem_nhds (hKU ⟨hz, left_mem_Icc.2 zero_le_one⟩)
    have ht : Tendsto (fun p : ℝ × ℂ => (p.2, p.1)) (𝓝 (0, z)) (𝓝 (z, 0)) :=
      continuous_swap.tendsto _
    exact ((((hup.continuousAt hzU).tendsto.comp ht).eventually_const_lt
      (by have := hcle z hz; show c / 2 < fderiv ℝ H (z, 0) (0, 1); linarith)).and
      (((hH.continuousOn.continuousAt hzU).tendsto.comp ht).eventually_lt_const
        (by rw [((hside _ (mem_of_mem_nhds hzU)).2.2 rfl)]; exact hm)))
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hL.continuous.continuousOn
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hL.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨S, hS⟩ := exists_logSwitch
  set k := 1 + 4 * (B * M * |S|) / c
  set ε := min (min 1 (m / 2)) (min (ε₀ / 2) (c / (4 * (B * M' + 1))))
  have hk : 0 < k := by positivity
  have hε : 0 < ε := by positivity
  have hlow : ε * exp (-k) * exp k = ε := by
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  obtain ⟨s, hs, hs01, hslope⟩ := hS (ε * exp (-k)) k (by positivity) hk
  refine ⟨ε, ε * exp (-k), s, by positivity,
    mul_lt_of_lt_one_right hε (exp_lt_one_iff.2 (by linarith)), ?_,
    (min_le_left _ _).trans (min_le_left _ _), hs,
    fun x => ⟨(hs01 x).1, (hs01 x).2.1, fun hx => (hs01 x).2.2 (hlow.le.trans hx)⟩,
    fun z hz x hx => ?_⟩
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hxε₀ : x ≤ ε₀ / 2 := hx.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨hclimb, hlt⟩ := hε₀sub (by rw [Real.dist_0_eq_abs, abs_of_nonneg hx.1]; linarith :
    dist x 0 < ε₀) z hz
  refine ⟨hlt, ?_⟩
  have hds : deriv (fun y => s y * L y) x = deriv s x * L x + s x * deriv L x :=
    ((hs.differentiable (by simp) x).hasDerivAt.mul
      (hL.differentiable (by simp) x).hasDerivAt).deriv
  have hsplit : ((((deriv (fun y => s y * L y) x : ℝ) : ℂ), 1) : ℂ × ℝ) =
      deriv (fun y => s y * L y) x • ((1, 0) : ℂ × ℝ) + (0, 1) := by simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, hds]
  change 0 < (_ + _) * h (z, x) + _
  have hkey : |(deriv s x * L x + s x * deriv L x) * h (z, x)| ≤
      B * M * (S / k) + B * M' * ε := by
    have hsx : |s x| ≤ 1 := by
      rw [abs_of_nonneg (hs01 x).1.1]
      exact (hs01 x).1.2
    have hB0 : 0 ≤ B := le_max_right _ _
    calc |(deriv s x * L x + s x * deriv L x) * h (z, x)|
        ≤ (|deriv s x| * M + 1 * M') * (B * x) := by
          rw [abs_mul]
          refine mul_le_mul ((abs_add_le _ _).trans ?_) (hB z hz x hx1) (abs_nonneg _)
            (by positivity)
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hM x hx1) (abs_nonneg _))
            (mul_le_mul hsx (hM' x hx1) (abs_nonneg _) zero_le_one)
      _ = B * M * (x * |deriv s x|) + B * M' * x := by ring
      _ ≤ B * M * (S / k) + B * M' * ε := add_le_add
          (mul_le_mul_of_nonneg_left (hslope x hx.1 (hx.2.trans hlow.ge)) (by positivity))
          (mul_le_mul_of_nonneg_left hx.2 (by positivity))
  have h1 : B * M * (S / k) < c / 4 := by
    rw [mul_div_assoc', div_lt_iff₀ hk]
    have : B * M * S ≤ B * M * |S| :=
      mul_le_mul_of_nonneg_left (le_abs_self S) (by positivity)
    have hck : c / 4 * k = c / 4 + B * M * |S| := by
      simp only [k]
      field_simp
    linarith
  have h2 : B * M' * ε ≤ c / 4 := by
    have he : ε ≤ c / (4 * (B * M' + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at he
    nlinarith
  linarith [neg_abs_le ((deriv s x * L x + s x * deriv L x) * h (z, x))]

end Canon.Sutured

end
