/-
Laurent expansions with a real parameter.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Periods
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Expansions of the derivative in a parameter

If a function of time and of a variable is smooth on a punctured disc at one time and has, at the
nearby times, expansions in the variable of orders bounded below, then its derivative in time has
at that time the expansion of the derivatives of the coefficients: these are integrals on a
circle.

## Main results

* `FarTopology.ConformalBlocks.hasDerivAt_circleIntegral`: differentiation under the integral.
* `FarTopology.ConformalBlocks.exists_isExpansionAtZero_deriv`: the expansion of the derivative.
-/

open Set Filter Metric
open scoped Real Topology ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- An integral on a circle is differentiated in a parameter under the integral. -/
theorem hasDerivAt_circleIntegral {Φ : ℝ × ℂ → ℂ} {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ 1 Φ O) {t ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmem : ∀ ζ ∈ sphere (0 : ℂ) ρ, (t, ζ) ∈ O) :
    HasDerivAt (fun τ => ∮ ζ in C(0, ρ), Φ (τ, ζ))
      (∮ ζ in C(0, ρ), fderiv ℝ Φ (t, ζ) (1, 0)) t := by
  set γ : ℝ → ℂ := fun s => circleMap 0 ρ (2 * π * s) with hγ
  set w : ℝ → ℂ := fun s => (2 * π : ℂ) * (γ s * Complex.I) with hw
  have hγc : ContDiff ℝ 1 γ := (contDiff_circleMap 0 ρ).comp (contDiff_const.mul contDiff_id)
  set J : ℝ × ℝ → ℂ := fun p => w p.2 * Φ (p.1, γ p.2) with hJdef
  have hinner : ∀ s, (t, γ s) ∈ O := fun s => hmem _ (circleMap_mem_sphere 0 hρ _)
  have hJ : ∀ s, ∀ᶠ p in 𝓝 (t, s), ContDiffAt ℝ 1 J p := by
    intro s
    have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1, γ p.2)) :=
      contDiff_fst.prodMk (hγc.comp contDiff_snd)
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds (hinner s))]
      with p hp
    exact ((contDiff_const.mul (hγc.mul contDiff_const)).comp contDiff_snd).contDiffAt.mul
      ((hΦ.contDiffAt (hO.mem_nhds hp)).comp p hc.contDiffAt)
  have hscale : ∀ G : ℂ → ℂ, (∫ s in (0 : ℝ)..1, w s * G (γ s)) = ∮ ζ in C(0, ρ), G ζ :=
      fun G => by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun θ => deriv (circleMap 0 ρ) θ • G (circleMap 0 ρ θ)) (2 * π)
    rw [mul_zero, mul_one, ← intervalIntegral.integral_smul] at h
    rw [circleIntegral, ← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hw, hγ, deriv_circleMap, Complex.real_smul, smul_eq_mul]
    push_cast
    exact mul_assoc _ _ _
  have h := hasDerivAt_intervalIntegral_of_contDiffAt fun s (_ : s ∈ Icc (0 : ℝ) 1) => hJ s
  have e : (∫ s in (0 : ℝ)..1, fderiv ℝ J (t, s) (1, 0)) =
      ∫ s in (0 : ℝ)..1, w s * fderiv ℝ Φ (t, γ s) (1, 0) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 := ((hJ s).self_of_nhds.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (f := fun τ => (τ, s)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    exact h1.unique ((((hΦ.contDiffAt (hO.mem_nhds (hinner s))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, γ s))
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))).const_mul (w s))
  rw [e, hscale fun ζ => fderiv ℝ Φ (t, ζ) (1, 0)] at h
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun τ => (hscale fun ζ => Φ (τ, ζ)).symm)

/-- A function on a punctured disc with an expansion of order at least `N` there has the
coefficients and, divided by the `N`th power, the values of Cauchy's integrals on a circle. -/
theorem cauchyIntegral_of_isExpansionAtZero {F : ℂ → ℂ} {c : LaurentSeries ℂ} {r ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r)
    (hd : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → DifferentiableAt ℂ F s) (hc : c.IsExpansionAtZero F) {N : ℤ}
    (hN : ∀ k < N, c.coeff k = 0) :
    (∀ n : ℕ, (∮ ζ in C(0, ρ), ζ⁻¹ ^ (n + 1) * (ζ ^ (-N) * F ζ)) =
      (2 * π * Complex.I : ℂ) * c.coeff (N + n)) ∧
    ∀ w : ℂ, w ≠ 0 → ‖w‖ < ρ → (∮ ζ in C(0, ρ), (ζ - w)⁻¹ * (ζ ^ (-N) * F ζ)) =
      (2 * π * Complex.I : ℂ) * (w ^ (-N) * F w) := by
  obtain ⟨A, hA, hFA, hco⟩ := hc.exists_eq_zpow_mul hN
  classical
  set G : ℂ → ℂ := Function.update (fun z => z ^ (-N) * F z) 0 (A 0) with hGdef
  have hGA : G =ᶠ[𝓝 0] A := by
    rw [eventuallyEq_iff_exists_mem]
    rw [eventually_nhdsWithin_iff] at hFA
    refine ⟨_, hFA, fun z hz => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hGdef]
    · rw [hGdef, Function.update_of_ne hz0, hz hz0, ← mul_assoc, ← zpow_add₀ hz0, neg_add_cancel,
        zpow_zero, one_mul]
  have hG : DifferentiableOn ℂ G (ball 0 r) := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact (hA.differentiableAt.congr_of_eventuallyEq hGA).differentiableWithinAt
    · refine (((differentiableAt_zpow (m := -N).2 (Or.inl hz0)).mul
        (hd z hz0 (mem_ball_zero_iff.1 hz))).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with v hv
      exact Function.update_of_ne hv _ _
  have hGc : DiffContOnCl ℂ G (ball 0 ρ) :=
    (hG.mono ((closedBall_subset_ball hρr).trans' closure_ball_subset_closedBall)).diffContOnCl
  have hcong : ∀ H : ℂ → ℂ, (∮ ζ in C(0, ρ), H ζ * G ζ) = ∮ ζ in C(0, ρ), H ζ * (ζ ^ (-N) * F ζ) :=
    fun H => circleIntegral.integral_congr hρ.le fun ζ hζ => by
      simp only [hGdef, Function.update_of_ne (ne_of_mem_sphere hζ hρ.ne')]
  have hcauchy : ∀ w : ℂ, ‖w‖ < ρ →
      (∮ ζ in C(0, ρ), (ζ - w)⁻¹ * G ζ) = (2 * π * Complex.I : ℂ) * G w := fun w hw => by
    simpa only [smul_eq_mul] using hGc.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hw)
  have hsum : ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun n : ℕ => (2 * π * Complex.I : ℂ)⁻¹ *
      (∮ ζ in C(0, ρ), ζ⁻¹ ^ (n + 1) * G ζ) * w ^ n) (G w) := fun w hw => by
    have h := hasSum_two_pi_I_cauchyPowerSeries_integral (c := 0)
      ((hG.continuousOn.mono ((sphere_subset_closedBall).trans
        (closedBall_subset_ball hρr))).circleIntegrable hρ.le) hw
    simp only [smul_eq_mul, sub_zero, zero_add, hcauchy w hw] at h
    have h2 := h.mul_left (2 * π * Complex.I : ℂ)⁻¹
    rw [inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero] at h2
    refine h2.congr_fun fun n => ?_
    rw [mul_assoc, mul_comm (∮ ζ in C(0, ρ), ζ⁻¹ ^ (n + 1) * G ζ),
      ← circleIntegral.integral_const_mul]
    refine congrArg _ (circleIntegral.integral_congr hρ.le fun ζ _ => ?_)
    rw [div_pow, pow_succ, inv_pow]
    ring
  refine ⟨fun n => ?_, fun w hw0 hw => ?_⟩
  · have h : TopologicalRecursion.taylorSeries A = PowerSeries.mk fun n : ℕ =>
        (2 * π * Complex.I : ℂ)⁻¹ * (∮ ζ in C(0, ρ), ζ⁻¹ ^ (n + 1) * G ζ) := by
      rw [← TopologicalRecursion.taylorSeries_congr hGA]
      exact TopologicalRecursion.taylorSeries_eq_of_hasSum (eventually_of_mem
        (ball_mem_nhds (0 : ℂ) hρ) fun w hw => hsum w (mem_ball_zero_iff.1 hw))
    have h' := hco n
    rw [h, PowerSeries.coeff_mk, hcong] at h'
    rw [← h', mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  · rw [← hcong, hcauchy w hw, hGdef, Function.update_of_ne hw0]

/-- **The expansion of the derivative in a parameter.** -/
theorem exists_isExpansionAtZero_deriv {F : ℝ × ℂ → ℂ} {r : ℝ} (hr : 0 < r) {t : ℝ}
    {O : Set (ℝ × ℂ)} (hO : IsOpen O) (hF : ContDiffOn ℝ 1 F O)
    (hmem : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (t, s) ∈ O)
    (hd : ∀ᶠ τ in 𝓝 t, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → DifferentiableAt ℂ (fun u => F (τ, u)) s)
    {C : ℝ → LaurentSeries ℂ}
    (hC : ∀ᶠ τ in 𝓝 t, (C τ).IsExpansionAtZero fun u => F (τ, u)) {N : ℤ}
    (hN : ∀ᶠ τ in 𝓝 t, ∀ k < N, (C τ).coeff k = 0) :
    ∃ C' : LaurentSeries ℂ, (∀ k, HasDerivAt (fun τ => (C τ).coeff k) (C'.coeff k) t) ∧
      (∀ k < N, C'.coeff k = 0) ∧
      C'.IsExpansionAtZero fun s => fderiv ℝ F (t, s) (1, 0) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
  set O' : Set (ℝ × ℂ) := O ∩ univ ×ˢ {0}ᶜ
  have hO' : IsOpen O' := hO.inter (isOpen_univ.prod isOpen_compl_singleton)
  set f : ℂ → ℂ := fun ζ => ζ ^ (-N) * fderiv ℝ F (t, ζ) (1, 0) with hfdef
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ≠ 0 ∧ (t, ζ) ∈ O' := fun ζ hζ => by
    have h0 : ζ ≠ 0 := ne_of_mem_sphere hζ hρ.ne'
    exact ⟨h0, hmem ζ h0 (by rwa [mem_sphere_zero_iff_norm.1 hζ]), trivial, h0⟩
  have hder : ∀ H : ℂ → ℂ, ∀ U : Set (ℝ × ℂ), IsOpen U → U ⊆ O' →
      (∀ ζ ∈ sphere (0 : ℂ) ρ, (t, ζ) ∈ U) →
      ContDiffOn ℝ 1 (fun p : ℝ × ℂ => H p.2 * p.2 ^ (-N)) U →
        HasDerivAt (fun τ => ∮ ζ in C(0, ρ), H ζ * (ζ ^ (-N) * F (τ, ζ)))
          (∮ ζ in C(0, ρ), H ζ * f ζ) t := by
    intro H U hU hUO hUm hH
    have hΦ : ContDiffOn ℝ 1 (fun p : ℝ × ℂ => H p.2 * p.2 ^ (-N) * F p) U :=
      hH.mul (hF.mono fun p hp => (hUO hp).1)
    have h := hasDerivAt_circleIntegral hU hΦ hρ.le hUm
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
    · exact circleIntegral.integral_congr hρ.le fun ζ _ => (mul_assoc _ _ _).symm
    · refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
      have h1 := ((hΦ.contDiffAt (hU.mem_nhds (hUm ζ hζ))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, ζ))
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t ζ))
      have h2 := (((hF.mono fun p hp => (hUO hp).1).contDiffAt
        (hU.mem_nhds (hUm ζ hζ))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (f := fun τ => (τ, ζ)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t ζ))
      rw [h1.unique (h2.const_mul (H ζ * ζ ^ (-N))), hfdef, mul_assoc]
  have hpow : ContDiffOn ℝ 1 (fun p : ℝ × ℂ => p.2 ^ (-N)) O' := fun p hp => by
    have hne : p.2 ≠ 0 := hp.2.2
    have h : ContDiffAt ℂ 1 (fun z : ℂ => z ^ (-N)) p.2 :=
      (analyticAt_id.zpow hne).contDiffAt
    exact ((h.restrict_scalars ℝ).comp p contDiffAt_snd).contDiffWithinAt
  set a : ℕ → ℂ := fun n =>
    (2 * π * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, ρ), ζ⁻¹ ^ (n + 1) * f ζ
  let C' : LaurentSeries ℂ := HahnSeries.ofSuppBddBelow
    (fun k => if k < N then 0 else a (k - N).toNat)
    ⟨N, fun k hk => not_lt.1 fun hlt => hk (if_pos hlt)⟩
  have hC' : ∀ k, C'.coeff k = if k < N then 0 else a (k - N).toNat := fun k => rfl
  have hgood := (hd.and hC).and hN
  refine ⟨C', fun k => ?_, fun k hk => by rw [hC', if_pos hk], ?_⟩
  · rw [hC']
    split_ifs with hk
    · exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        (hN.mono fun τ hτ => hτ k hk)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = N + n := ⟨(k - N).toNat, by omega⟩
      rw [add_sub_cancel_left, Int.toNat_natCast]
      refine ((hder (fun ζ => ζ⁻¹ ^ (n + 1)) O' hO' subset_rfl
        (fun ζ hζ => (hsphere ζ hζ).2) ?_).const_mul (2 * π * Complex.I : ℂ)⁻¹
          ).congr_of_eventuallyEq ?_
      · exact (((contDiff_snd.contDiffOn (s := O')).inv fun p hp => hp.2.2).pow (n + 1)).mul hpow
      · filter_upwards [hgood] with τ hτ
        rw [(cauchyIntegral_of_isExpansionAtZero hρ hρr hτ.1.1 hτ.1.2 hτ.2).1 n,
          inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  · rw [LaurentSeries.IsExpansionAtZero, eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw (hw0 : w ≠ 0)
    have hwn : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
    have hwO : (t, w) ∈ O' := ⟨hmem w hw0 (hwn.trans hρr), trivial, hw0⟩
    have hfc : ContinuousOn f (sphere (0 : ℂ) ρ) := fun ζ hζ => by
      have hp := (hsphere ζ hζ).2
      exact (((hpow.continuousOn.continuousAt (hO'.mem_nhds hp)).comp (x := ζ)
        (f := fun z => (t, z)) (Continuous.prodMk_right t).continuousAt).mul
        (((((hF.contDiffAt (hO.mem_nhds hp.1)).fderiv_right (m := 0) (by simp)).continuousAt
          ).clm_apply continuousAt_const).comp (x := ζ) (f := fun z => (t, z))
            (Continuous.prodMk_right t).continuousAt)).continuousWithinAt
    have h := hasSum_two_pi_I_cauchyPowerSeries_integral (c := 0) (hfc.circleIntegrable hρ.le) hwn
    simp only [smul_eq_mul, sub_zero, zero_add] at h
    have hval : (∮ ζ in C(0, ρ), (ζ - w)⁻¹ * f ζ) =
        (2 * π * Complex.I : ℂ) * (w ^ (-N) * fderiv ℝ F (t, w) (1, 0)) := by
      set U := O' ∩ univ ×ˢ {w}ᶜ
      refine (hder (fun ζ => (ζ - w)⁻¹) U
        (hO'.inter (isOpen_univ.prod isOpen_compl_singleton)) inter_subset_left
        (fun ζ hζ => ⟨(hsphere ζ hζ).2, trivial, fun e : ζ = w => by
          subst e; exact hwn.ne (mem_sphere_zero_iff_norm.1 hζ)⟩) ?_).unique ?_
      · exact (((contDiff_snd.contDiffOn (s := U)).sub contDiffOn_const).inv fun p hp =>
          sub_ne_zero.2 hp.2.2).mul (hpow.mono inter_subset_left)
      · refine ((((hF.contDiffAt (hO.mem_nhds hwO.1)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, w))
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))).const_mul
          ((2 * π * Complex.I : ℂ) * w ^ (-N))).congr_deriv
            (mul_assoc _ _ _) |>.congr_of_eventuallyEq ?_
        filter_upwards [hgood] with τ hτ
        rw [(cauchyIntegral_of_isExpansionAtZero hρ hρr hτ.1.1 hτ.1.2 hτ.2).2 w hw0 hwn,
          Function.comp_apply]
        ring
    rw [hval] at h
    have h2 := h.mul_left ((2 * π * Complex.I : ℂ)⁻¹ * w ^ N)
    rw [show (2 * π * Complex.I : ℂ)⁻¹ * w ^ N * ((2 * π * Complex.I : ℂ) *
        (w ^ (-N) * fderiv ℝ F (t, w) (1, 0))) = fderiv ℝ F (t, w) (1, 0) by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, ← mul_assoc,
        ← zpow_add₀ hw0, add_neg_cancel, zpow_zero, one_mul]] at h2
    have hinj : Function.Injective fun n : ℕ => N + (n : ℤ) := fun a b hab => by simpa using hab
    refine (hinj.hasSum_iff fun k hk => ?_).1 (h2.congr_fun fun n => ?_)
    · rw [hC', if_pos (lt_of_not_ge fun hle => hk ⟨(k - N).toNat, by
        show N + ((k - N).toNat : ℤ) = k
        omega⟩), zero_mul]
    · rw [Function.comp_apply, hC', if_neg (by omega), add_sub_cancel_left, Int.toNat_natCast,
        zpow_add₀ hw0, zpow_natCast]
      rw [show ∀ x y z : ℂ, x * (y * z) = y * z * x from fun x y z => mul_comm _ _]
      simp only [a, mul_assoc, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ.le fun ζ _ => ?_
      rw [div_pow, pow_succ, inv_pow]
      ring

end FarTopology.ConformalBlocks

end
