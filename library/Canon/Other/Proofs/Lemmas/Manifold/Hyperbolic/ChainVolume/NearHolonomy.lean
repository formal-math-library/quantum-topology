import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Variation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The volume near a parabolic representation

In a family of representations parametrised by the logarithm `u` of the squared eigenvalue of the
meridian, whose member at `0` is parabolic on the peripheral pair with non-real shape `s`, the
logarithmic derivative of the eigenvalue of the longitude at `0` is `s / 2`. Hence the derivative
of the volume on a peripheral chain along the segment from `0` to `u` has the sign of `s.im` for
all small `u`, and the volume vanishes at no small `u ≠ 0`.

## Main results

* `Canon.eventually_chainVolume_ne_zero`
-/

noncomputable section

open Complex Matrix Filter Topology
open scoped MatrixGroups

namespace Canon

open IdealTetrahedron

/-- If `A` has eigenvalue `L` on `![1, 0]` and commutes with `!![a, 1; 0, d]`, then `L - L⁻¹` is
its upper right entry times `a - d`. -/
theorem eigenvalue_sub_inv_of_commute {A B : SL(2, ℂ)} (h : Commute B A) {a d L : ℂ}
    (hB : B.1 = !![a, 1; 0, d]) (hA : A.1 *ᵥ ![1, 0] = L • ![1, 0]) :
    L ≠ 0 ∧ L - L⁻¹ = A.1 0 1 * (a - d) := by
  have h00 : A.1 0 0 = L := by simpa [mulVec, dotProduct] using congrFun hA 0
  have h10 : A.1 1 0 = 0 := by simpa [mulVec, dotProduct] using congrFun hA 1
  have hdet : L * A.1 1 1 = 1 := by
    have := A.2
    rw [det_fin_two, h00, h10] at this
    simpa using this
  have hne : L ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h01 := congrArg (fun C : SL(2, ℂ) => C.1 0 1) h.eq
  simp [mul_apply, Fin.sum_univ_two, hB, h00] at h01
  rw [show L⁻¹ = A.1 1 1 from inv_eq_of_mul_eq_one_right hdet]
  exact ⟨hne, by linear_combination -h01⟩

/-- The derivative at `0` of the eigenvalue of the longitude, when that of the meridian is
`exp (u / 2)`. -/
theorem deriv_div_self_eq_of_sub_inv_eq {L b : ℂ → ℂ} (hL : DifferentiableAt ℂ L 0)
    (hb : DifferentiableAt ℂ b 0) (hne : L 0 ≠ 0)
    (h : ∀ᶠ u in 𝓝 0, L u - (L u)⁻¹ = b u * (exp (u / 2) - exp (-(u / 2)))) :
    deriv L 0 / L 0 = b 0 / L 0 / 2 ∧ ‖L 0‖ = 1 := by
  have h0 : L 0 = (L 0)⁻¹ := sub_eq_zero.1 (by simpa using h.self_of_nhds)
  have hsq : L 0 ^ 2 = 1 := by
    calc L 0 ^ 2 = L 0 * L 0 := sq _
      _ = L 0 * (L 0)⁻¹ := by rw [← h0]
      _ = 1 := mul_inv_cancel₀ hne
  have hlin : HasDerivAt (fun u : ℂ => u / 2) (1 / 2) 0 := (hasDerivAt_id _).div_const 2
  have hR := hb.hasDerivAt.fun_mul (hlin.cexp.sub hlin.fun_neg.cexp)
  have hLd := hL.hasDerivAt.fun_sub (hL.hasDerivAt.fun_inv hne)
  have e := (hLd.congr_of_eventuallyEq (h.mono fun u hu => hu.symm)).unique hR
  norm_num [hsq] at e
  refine ⟨by rw [div_right_comm, ← e]; ring, ?_⟩
  have hn := congrArg norm hsq
  rw [norm_pow, norm_one] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn

/-- Near a parabolic point the derivative of the volume along the segment to `u` is
`t * q₀.im * ‖u‖ ^ 2`, up to an error quadratic in `u`. -/
theorem abs_log_arg_sub_le {q q₀ u : ℂ} {t x ε : ℝ} (ht : 0 ≤ t) (hq : ‖q - q₀‖ ≤ ε)
    (hx : |x - (t * u * q₀).re| ≤ ε * (t * ‖u‖)) :
    |2 * ((t * u / 2).re * (q * u).im - x * (u / 2).im) - t * q₀.im * ‖u‖ ^ 2| ≤
      2 * ε * t * ‖u‖ ^ 2 := by
  have hre : |(t : ℝ) * u.re| ≤ t * ‖u‖ := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm u) ht
  have him : |((q - q₀) * u).im| ≤ ε * ‖u‖ :=
    (abs_im_le_norm _).trans ((norm_mul_le _ _).trans (by gcongr))
  have hε : 0 ≤ ε := (norm_nonneg _).trans hq
  have e : 2 * ((t * u / 2).re * (q * u).im - x * (u / 2).im) - t * q₀.im * ‖u‖ ^ 2 =
      t * u.re * ((q - q₀) * u).im - (x - (t * u * q₀).re) * u.im := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (x - _)]
  have h₁ := mul_le_mul hre him (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hx (abs_im_le_norm u) (abs_nonneg _) (by positivity)
  linarith

/-- In a family through a representation that is parabolic of non-real shape on the peripheral
pair, the volume on a peripheral chain of positive multiplicity vanishes at no parameter near,
but different from, that representation. -/
theorem eventually_chainVolume_ne_zero {G : Type*} [Group G] {m l : G}
    {c : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hc : IsPeripheralChain m l c N) (hN : 0 < N) {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (hρ : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U) (hL : AnalyticOnNhd ℂ L U)
    (hm : ∀ u ∈ U, (ρ u m).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))])
    (hl : ∀ u ∈ U, (ρ u l).1 *ᵥ ![1, 0] = L u • ![1, 0]) (hml : Commute m l)
    (hsep : ∀ g, vecDet ![1, 0] ((ρ 0 g).1 *ᵥ ![1, 0]) = 0 → g ∈ Subgroup.closure {m, l})
    (hs : ((ρ 0 l).1 0 1 / L 0).im ≠ 0) :
    ∀ᶠ u in 𝓝[≠] 0, chainVolume c (ρ u) ![1, 0] ≠ 0 := by
  have halg : ∀ u ∈ U, L u ≠ 0 ∧
      L u - (L u)⁻¹ = (ρ u l).1 0 1 * (exp (u / 2) - exp (-(u / 2))) :=
    fun u hu => eigenvalue_sub_inv_of_commute (hml.map (ρ u)) (hm u hu) (hl u hu)
  have hne : L 0 ≠ 0 := (halg 0 h0).1
  obtain ⟨hq0, hnorm⟩ := deriv_div_self_eq_of_sub_inv_eq (hL 0 h0).differentiableAt
    (hρ l 0 1 0 h0).differentiableAt hne
    ((hU.eventually_mem h0).mono fun u hu => (halg u hu).2)
  set q : ℂ → ℂ := fun u => deriv L u / L u with hqdef
  set q₀ := q 0 with hq₀
  have hi : q₀.im ≠ 0 := by
    rw [hq₀, hqdef]
    simp only [hq0, Complex.div_ofNat_im]
    exact div_ne_zero hs two_ne_zero
  set ε := |q₀.im| / 4 with hε
  have hε0 : 0 < ε := by positivity
  have hsep' : ∀ x ∈ c.support, ∀ i j, ∀ᶠ u in 𝓝 (0 : ℂ),
      vecDet ![1, 0] ((ρ u ((x i)⁻¹ * x j)).1 *ᵥ ![1, 0]) = 0 →
        (x i)⁻¹ * x j ∈ Subgroup.closure {m, l} := fun x _ i j => by
    by_cases hg : (x i)⁻¹ * x j ∈ Subgroup.closure {m, l}
    · exact .of_forall fun _ _ => hg
    · have hc0 := fun a b => (hρ ((x i)⁻¹ * x j) a b 0 h0).continuousAt
      have hcont : ContinuousAt
          (fun u => vecDet ![1, 0] ((ρ u ((x i)⁻¹ * x j)).1 *ᵥ ![1, 0])) 0 := by
        simpa [vecDet, mulVec, dotProduct] using hc0 1 0
      exact (hcont.eventually_ne fun e => hg (hsep _ e)).mono fun u hu e => absurd e hu
  have hq : ∀ᶠ u in 𝓝 (0 : ℂ), ‖q u - q₀‖ ≤ ε := by
    have hcont : ContinuousAt q 0 := (hL.deriv 0 h0).continuousAt.div (hL 0 h0).continuousAt hne
    filter_upwards [hcont (Metric.closedBall_mem_nhds _ hε0)] with u hu
    simpa [dist_eq_norm] using hu
  have hlog : ∀ᶠ u in 𝓝 (0 : ℂ), |Real.log ‖L u‖ - (u * q₀).re| ≤ ε * ‖u‖ := by
    have hd : HasDerivAt (fun u => Complex.log (L u / L 0)) q₀ 0 := by
      have := ((hL 0 h0).differentiableAt.hasDerivAt.div_const (L 0)).clog
        (by simp [div_self hne])
      simpa [div_self hne] using this
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hd).def hε0] with u hu
    refine le_trans ?_ (hu.trans_eq (by simp))
    refine le_trans ?_ (abs_re_le_norm _)
    simp [hne, Complex.log_re, hnorm]
  have hall : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ U ∧ ‖q u - q₀‖ ≤ ε ∧
      |Real.log ‖L u‖ - (u * q₀).re| ≤ ε * ‖u‖ ∧ ∀ x ∈ c.support, ∀ i j,
        vecDet ![1, 0] ((ρ u ((x i)⁻¹ * x j)).1 *ᵥ ![1, 0]) = 0 →
          (x i)⁻¹ * x j ∈ Subgroup.closure {m, l} :=
    (hU.eventually_mem h0).and (hq.and (hlog.and ((eventually_all_finset _).2 fun x hx =>
      eventually_all.2 fun i => eventually_all.2 fun j => hsep' x hx i j)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  set V : ℂ → ℝ := fun u => chainVolume c (ρ u) ![1, 0] with hV
  have key : ∀ u : ℂ, u ≠ 0 → ‖u‖ < δ →
      V u - V 0 ≠ 0 ∧ |V u - V 0| ≤ N * (2 * |q₀.im| * ‖u‖ ^ 2) := fun u hu0 hu => by
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist ((t : ℂ) * u) 0 < δ := fun t ht => by
      rw [dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hu
    have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := fun t => by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u)
    set D : ℝ → ℝ := fun t =>
      N * (2 * ((t * u / 2).re * (q (t * u) * u).im - Real.log ‖L (t * u)‖ * (u / 2).im)) with hD
    have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => V (s * u)) (D t) t :=
        fun t ht => by
      obtain ⟨htU, -, -, htsep⟩ := hball (hmem t ht)
      have hev : ∀ᶠ s : ℝ in 𝓝 t, (s : ℂ) * u ∈ U :=
        (hpath t).continuousAt.eventually_mem (hU.mem_nhds htU)
      have hM : HasDerivAt (fun s : ℝ => exp ((s : ℂ) * u / 2)) (exp (t * u / 2) * (u / 2)) t :=
        ((hpath t).div_const 2).cexp
      have hLt : HasDerivAt (fun s : ℝ => L ((s : ℂ) * u)) (deriv L (t * u) * u) t :=
        (hL _ htU).differentiableAt.hasDerivAt.comp t (hpath t)
      refine (hasDerivAt_chainVolume hc (ρ := fun s : ℝ => ρ (s * u)) (v := ![1, 0]) (by simp)
        (fun g i j => DifferentiableAt.comp (g := fun u => (ρ u g).1 i j) t
          ((hρ g i j _ htU).differentiableAt.restrictScalars ℝ) (hpath t).differentiableAt)
        (hev.mono fun s hsU => ?_)
        (hev.mono fun s hsU => hl _ hsU) hM hLt htsep).congr_deriv ?_
      · rw [hm _ hsU]
        ext i
        fin_cases i <;> simp
      · simp only [peripheralForm, hD, hqdef, norm_exp, Real.log_exp,
          mul_div_cancel_left₀ _ (exp_ne_zero _)]
        rw [div_mul_eq_mul_div (deriv L _) (L _) u]
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => V (s * u)) D zero_lt_one
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => hder t (Set.Ioo_subset_Icc_self ht))
    obtain ⟨-, htq, htl, -⟩ := hball (hmem t (Set.Ioo_subset_Icc_self ht))
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le] at htl
    set X := 2 * ((t * u / 2).re * (q (t * u) * u).im - Real.log ‖L (t * u)‖ * (u / 2).im)
    have hdiff : V u - V 0 = N * X := .trans (by simp) hslope.symm
    have hX : |X - t * q₀.im * ‖u‖ ^ 2| ≤ 2 * ε * t * ‖u‖ ^ 2 :=
      abs_log_arg_sub_le ht.1.le htq htl
    have hmain : |(t : ℝ) * q₀.im * ‖u‖ ^ 2| = t * |q₀.im| * ‖u‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1.le, abs_of_nonneg (sq_nonneg ‖u‖)]
    have hp : 0 < t * |q₀.im| * ‖u‖ ^ 2 := by
      have := ht.1
      positivity
    have hεt : 2 * ε * t * ‖u‖ ^ 2 = t * |q₀.im| * ‖u‖ ^ 2 / 2 := by rw [hε]; ring
    rw [hεt] at hX
    refine ⟨fun e => ?_, ?_⟩
    · rw [hdiff, mul_eq_zero, Nat.cast_eq_zero] at e
      rw [e.resolve_left hN.ne', zero_sub, abs_neg, hmain] at hX
      linarith
    · rw [hdiff, abs_mul, Nat.abs_cast]
      gcongr
      have h1 := abs_sub_abs_le_abs_sub X (t * q₀.im * ‖u‖ ^ 2)
      have h2 : t * |q₀.im| * ‖u‖ ^ 2 ≤ 1 * |q₀.im| * ‖u‖ ^ 2 := by
        gcongr
        exact ht.2.le
      linarith
  have hne' : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 ∧ ‖u‖ < δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
      with u h1 h2
    exact ⟨h1, mem_ball_zero_iff.1 h2⟩
  by_cases hV0 : V 0 = 0
  · filter_upwards [hne'] with u hu e
    exact (key u hu.1 hu.2).1 (sub_eq_zero.2 (e.trans hV0.symm))
  · have hsmall : ∀ᶠ u in 𝓝 (0 : ℂ), (N : ℝ) * (2 * |q₀.im| * ‖u‖ ^ 2) < |V 0| := by
      have : Continuous fun u : ℂ => (N : ℝ) * (2 * |q₀.im| * ‖u‖ ^ 2) := by fun_prop
      exact (this.tendsto 0).eventually (gt_mem_nhds (by simpa using hV0))
    filter_upwards [hne', hsmall.filter_mono nhdsWithin_le_nhds] with u hu hu' e
    have := (key u hu.1 hu.2).2
    simp [hV, e] at this hu'
    linarith

end Canon

end
