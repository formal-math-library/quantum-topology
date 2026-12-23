/-
Sections with the same zeros have nearly the same length.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules
import Canon.Lemmas.EmbeddedContact.ThickCurve.UniqueZeros
import Canon.Lemmas.Order.DiagonalSequence
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros
import Canon.Lemmas.SeibergWitten.VortexPosition.Coordinates
import Canon.Lemmas.SeibergWitten.VortexPosition.NearZero
import Canon.Lemmas.SeibergWitten.VortexPosition.Pullback
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts

/-!
# Sections with the same zeros

Near sheets that are nearly parallel a section that nearly solves the vortex equations is in lengths
`1 / √r` near the pullback of a vortex on the plane. A vortex is determined by its zeros, up to
changes of gauge. So two sections whose zeros are near the same sheets have nearly the same length.

## Main results

* `SeibergWitten.VortexPosition.norm_eq_of_hasWinding`: vortices that turn equally often on small
  circles have the same length.
* `SeibergWitten.VortexPosition.tendsto_norm_sub_norm_of_hasRootsNear`: sections with the same
  zeros.
-/

open Bornology Complex EmbeddedContact EmbeddedContact.Ends Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open PlaneVortex

/-- Multiplication by the exponential of a closed curve does not change the winding number. -/
private theorem hasWinding_exp_mul {f ψ : ℝ → ℂ} {T : ℝ} {k : ℤ} (hf : HasWinding f T k)
    (hψ : Continuous ψ) (hT : ψ T = ψ 0) : HasWinding (fun t => exp (ψ t) * f t) T k := by
  obtain ⟨h0, φ, hφ, hfφ, hk⟩ := hf
  refine ⟨fun t => mul_ne_zero (exp_ne_zero _) (h0 t), fun t => φ t + (ψ t).im / (2 * Real.pi),
    by fun_prop, fun t => ?_, ?_⟩
  · have h1 : (2 * Real.pi * (φ t + (ψ t).im / (2 * Real.pi) : ℝ) : ℂ) * I =
        (ψ t).im * I + 2 * Real.pi * φ t * I := by
      push_cast
      field_simp
      ring
    have h2 : exp (ψ t) = Real.exp (ψ t).re * exp ((ψ t).im * I) := by
      rw [ofReal_exp, ← exp_add, re_add_im]
    calc exp (ψ t) * f t = Real.exp (ψ t).re * exp ((ψ t).im * I) *
          (‖f t‖ * exp (2 * Real.pi * φ t * I)) := by rw [h2, ← hfφ]
      _ = _ := by
          rw [h1, exp_add, norm_mul, norm_exp, ofReal_mul]
          ring
  · simp only [hT]
    linarith

section Vortex

variable {κ : ℝ} {q α q' α' : ℂ → ℂ}

/-- **Vortices that turn equally often** on small circles have the same length. -/
theorem norm_eq_of_hasWinding (hκ : 0 < κ) (h : IsVortex κ q α) (h' : IsVortex κ q' α')
    (hw : ∀ a : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k k' : ℤ,
      HasWinding (fun t => α (a + s * exp (2 * Real.pi * t * I))) 1 k →
        HasWinding (fun t => α' (a + s * exp (2 * Real.pi * t * I))) 1 k' → k = k') (z : ℂ) :
    ‖α' z‖ = ‖α z‖ := by
  obtain ⟨P, u, hP, hu, hα, -⟩ := h.exists_eq_mul_exp hκ
  obtain ⟨P', u', hP', hu', hα', -⟩ := h'.exists_eq_mul_exp hκ
  have hc (a : ℂ) (s : ℝ) : Continuous fun t : ℝ => a + s * exp (2 * Real.pi * t * I) := by
    fun_prop
  have hp (a : ℂ) (s : ℝ) : a + s * exp (2 * Real.pi * (1 : ℝ) * I) =
      a + s * exp (2 * Real.pi * (0 : ℝ) * I) := by simp
  have hord {P : Polynomial ℂ} (hP : P.Monic) (a : ℂ) :
      analyticOrderAt (fun z => P.eval z) a = P.rootMultiplicity a := by
    obtain ⟨Q, hQ, hQ0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP.ne_zero a
    rw [AnalyticAt.analyticOrderAt_eq_natCast (AnalyticOnNhd.eval_polynomial P a (mem_univ a))]
    refine ⟨fun z => Q.eval z, AnalyticOnNhd.eval_polynomial Q a (mem_univ a), fun h =>
      hQ0 (Polynomial.dvd_iff_isRoot.2 h), .of_forall fun z => ?_⟩
    conv_lhs => rw [hQ]
    simp
  have hP0 {P : Polynomial ℂ} (hP : P.Monic) (a : ℂ) : ¬∀ᶠ z in 𝓝 a, P.eval z = 0 := fun h =>
    ENat.top_ne_natCast _ ((analyticOrderAt_eq_top.2 h).symm.trans (hord hP a))
  have hPP : P = P' := by
    rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP,
      (IsAlgClosed.splits P').eq_prod_roots_of_monic hP']
    congr 2
    refine Multiset.ext.2 fun a => ?_
    rw [Polynomial.count_roots, Polynomial.count_roots]
    have h1 := analyticOrderAt_eq_of_hasWinding (a := a)
      (AnalyticOnNhd.eval_polynomial P a (mem_univ a))
        (AnalyticOnNhd.eval_polynomial P' a (mem_univ a)) (hP0 hP a) (hP0 hP' a) <| by
      filter_upwards [hw a] with s hs m m' hm hm'
      refine hs m m' ?_ ?_
      · simp only [hα, mul_comm (P.eval _)]
        exact hasWinding_exp_mul hm (hu.continuous.comp (hc a s)) (congrArg u (hp a s))
      · simp only [hα', mul_comm (P'.eval _)]
        exact hasWinding_exp_mul hm' (hu'.continuous.comp (hc a s)) (congrArg u' (hp a s))
    rw [hord hP, hord hP'] at h1
    exact_mod_cast h1
  obtain ⟨f, -, hf, -⟩ := h.exists_gauge hκ h' hP.ne_zero hu hu' hα (hPP ▸ hα')
  rw [hf, mul_comm I, norm_mul, norm_exp_ofReal_mul_I, one_mul]

end Vortex

/-- A section in lengths `1 / ρ`, with explicit bounds. -/
private theorem isNearPullback_of_le {K K' ε ρ R : ℝ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {q₀ : ℂ × ℂ} (hK : 0 ≤ K) (hρ : 1 ≤ ρ)
    (hJ : ∀ p x, J p x = I • x) (h : IsVortexSection J K (ρ ^ 2) (ball 0 1) w A)
    (h0 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, 0 ≤ 1 - ‖w p‖ ^ 2 + K / ρ ^ 2)
    (ht : ∀ p ∈ ball (0 : ℂ × ℂ) 1, |connectionCurvature A p (1, 0) (I, 0) +
      connectionCurvature A p (0, 1) (0, I) + ρ ^ 2 / 2 * (1 - ‖w p‖ ^ 2)| ≤ K * ρ)
    (hK' : K ≤ K') (hε : K / ρ ≤ ε) (hφ : ∀ p ∈ ball (0 : ℂ × ℂ) R, q₀ + ρ⁻¹ • p ∈ ball 0 1 ∧
      1 - ‖w (q₀ + ρ⁻¹ • p)‖ ^ 2 ≤ K' * Real.exp (-(‖p.2‖ / K')) + ε) :
    IsNearPullback (1 / 2) K' ε R (fun p => w (q₀ + ρ⁻¹ • p))
      fun p => (A (q₀ + ρ⁻¹ • p)).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ _) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  set φ := fun p : ℂ × ℂ => q₀ + ρ⁻¹ • p
  set N : ℂ × ℂ →L[ℝ] ℂ × ℂ := ρ⁻¹ • ContinuousLinearMap.id ℝ _
  have hφd (p : ℂ × ℂ) : HasFDerivAt φ N p := N.hasFDerivAt.const_add q₀
  have hφc : ContDiff ℝ ∞ φ := contDiff_const.add N.contDiff
  have hA' : (fun p => (A (φ p)).comp N) = fun p => (A (φ p)).comp (fderiv ℝ φ p) :=
    funext fun p => by rw [(hφd p).fderiv]
  have hr : √(ρ ^ 2) = ρ := Real.sqrt_sq hρ0.le
  have hD (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
      covariantDeriv (fun p => (A (φ p)).comp N) (fun p => w (φ p)) p x =
        ρ⁻¹ • covariantDeriv A w (φ p) x := by
    rw [hA', covariantDeriv_comp (ψ := φ) ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
      (hφ p hp).1)).differentiableAt (by simp)) (hφd p).differentiableAt, (hφd p).fderiv]
    simp [N, covariantDeriv]
    ring
  have hF (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x y : ℂ × ℂ) :
      connectionCurvature (fun p => (A (φ p)).comp N) p x y =
        (ρ ^ 2)⁻¹ * connectionCurvature A (φ p) x y := by
    rw [hA', connectionCurvature_comp (ψ := φ) ((h.contDiffOn_form.contDiffAt (isOpen_ball.mem_nhds
      (hφ p hp).1)).differentiableAt (by simp))
        (hφc.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), (hφd p).fderiv]
    simp [N, connectionCurvature]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.contDiffOn.comp hφc.contDiffOn fun p hp => (hφ p hp).1
  · exact (h.contDiffOn_form.comp hφc.contDiffOn fun p hp => (hφ p hp).1).clm_comp
      contDiffOn_const
  · intro p hp
    have h1 := h0 _ (hφ p hp).1
    have h2 : K / ρ ^ 2 ≤ ε := (div_le_div_of_nonneg_left hK hρ0 (by nlinarith)).trans hε
    by_contra! h3
    nlinarith [(div_nonneg hK hρ0.le).trans hε]
  · intro p hp x
    rw [hD p hp, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_le_iff₀ hρ0]
    have h1 := h.norm_covariantDeriv_le _ (hφ p hp).1 x
    rw [hr] at h1
    refine h1.trans ?_
    calc K * ρ * ‖x‖ = ρ * (K * ‖x‖) := by ring
      _ ≤ ρ * (K' * ‖x‖) := by gcongr
  · intro p hp x
    rw [hD p hp, hD p hp, mul_smul_comm, ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg hρ0.le]
    have h1 := h.norm_sub_le _ (hφ p hp).1 x
    rw [hJ] at h1
    calc _ ≤ ρ⁻¹ * (K * ‖x‖) := by gcongr
      _ = K / ρ * ‖x‖ := by ring
      _ ≤ ε * ‖x‖ := by gcongr
  · intro p hp x
    rw [hF p hp]
    have h1 := h.curvature_le _ (hφ p hp).1 x
    rw [hJ, hr] at h1
    calc _ ≤ (ρ ^ 2)⁻¹ * (K * ρ * ‖x‖ ^ 2) := by gcongr
      _ = K / ρ * ‖x‖ ^ 2 := by field_simp
      _ ≤ ε * ‖x‖ ^ 2 := by gcongr
  · intro p hp x y
    rw [hF p hp, hF p hp, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h1 := h.abs_curvature_sub_le _ (hφ p hp).1 x y
    rw [hJ, hJ, hr] at h1
    calc _ ≤ (ρ ^ 2)⁻¹ * (K * ρ * ‖x‖ * ‖y‖) := by gcongr
      _ = K / ρ * ‖x‖ * ‖y‖ := by field_simp
      _ ≤ ε * ‖x‖ * ‖y‖ := by gcongr
  · intro p hp
    rw [hF p hp, hF p hp]
    have h1 := ht _ (hφ p hp).1
    have e (a b c : ℝ) : (ρ ^ 2)⁻¹ * a + (ρ ^ 2)⁻¹ * b + 1 / 2 * c =
        (ρ ^ 2)⁻¹ * (a + b + ρ ^ 2 / 2 * c) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (ρ ^ 2)⁻¹ * (K * ρ) := by gcongr
      _ = K / ρ := by field_simp
      _ ≤ ε := hε
  · exact fun p hp => (hφ p hp).2

/-- Away from the sheets near a point the section has length one, up to an exponentially small
error. -/
private theorem one_sub_le_exp {K C B ρ η R : ℝ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {m : ℕ} {y : ℂ → Fin m → ℂ} {z : ℂ} (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hρ : 0 < ρ) (hη : 0 ≤ η) (hz : ‖z‖ ≤ 1 / 4)
    (ht : HasSmallTorsion J K (ρ ^ 2) (ball 0 1) w A)
    (hw : ∀ p ∈ ball (0 : ℂ × ℂ) (1 / 2), ‖w p‖ ^ 2 < 3 / 4 → ∃ q ∈ closedBall p (C / ρ), w q = 0)
    (hy : ∀ ζ ∈ ball (0 : ℂ) 1, (∀ i, ‖y ζ i - y 0 i‖ ≤ η * ‖ζ‖) ∧
      ∀ x ∈ ball (0 : ℂ) 1, w (ζ, x) = 0 → ∃ i, ‖x - y ζ i‖ ≤ η / ρ)
    (hyz : ∀ i, ‖y 0 i - z‖ ≤ B / ρ ∨ (2 * R + C + 2) / ρ ≤ ‖y 0 i - z‖)
    (hηR : η * (2 * R + C + 1) ≤ 1) (hρR : (2 * R + C + 1) / ρ ≤ 1 / 4) {p : ℂ × ℂ} (hp : ‖p‖ ≤ R) :
    let K' := 3 + (B + C + 2) + K * Real.exp ((B + C + 2) / K)
    1 - ‖w ((0, z) + ρ⁻¹ • p)‖ ^ 2 ≤ K' * Real.exp (-(‖p.2‖ / K')) + K / ρ ^ 2 := by
  intro K'
  set b := B + C + 2 with hb
  set q : ℂ × ℂ := (0, z) + ρ⁻¹ • p with hq
  have hK0 : 0 < K := by linarith
  have h1 : K ≤ K * Real.exp (b / K) :=
    le_mul_of_one_le_right hK0.le (Real.one_le_exp (by positivity))
  have hK' : K' = 3 + b + K * Real.exp (b / K) := rfl
  have hK'0 : 0 < K' := by positivity
  rcases le_or_gt ‖p.2‖ b with h2 | h2
  · have h3 : Real.exp (-1) ≤ Real.exp (-(‖p.2‖ / K')) :=
      Real.exp_le_exp.2 (neg_le_neg ((div_le_one hK'0).2 (by linarith)))
    have h4 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
    have h5 : 0 ≤ K / ρ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖w q‖]
  · set s := (‖p.2‖ - b) / ρ with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hρ.le
    have hd : 0 < ρ⁻¹ := inv_pos.2 hρ
    simp only [div_eq_mul_inv] at hs hρR hy hyz hw
    have hp2 := (norm_snd_le p).trans hp
    have hp1 := (norm_fst_le p).trans hp
    have hsmul (x : ℂ) : ‖ρ⁻¹ • x‖ = ‖x‖ * ρ⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg hd.le, mul_comm]
    have hq1 : ‖q.1‖ ≤ R * ρ⁻¹ := by
      simp only [hq, Prod.fst_add, Prod.smul_fst, zero_add, hsmul]
      gcongr
    have hq2 : q.2 - z = ρ⁻¹ • p.2 := by simp [hq]
    have hpb : ‖p.2‖ * ρ⁻¹ ≤ R * ρ⁻¹ := by gcongr
    have hsR : s = ‖p.2‖ * ρ⁻¹ - b * ρ⁻¹ := by rw [hs, sub_mul]
    have hCρ : 0 ≤ C * ρ⁻¹ := by positivity
    have hBρ : 0 ≤ B * ρ⁻¹ := by positivity
    -- points near `q`
    have hx (x : ℂ × ℂ) {t : ℝ} (hx : ‖x - q‖ ≤ t) :
        ‖x.1‖ ≤ R * ρ⁻¹ + t ∧ ‖x.2 - z‖ ≤ ‖p.2‖ * ρ⁻¹ + t ∧ ‖p.2‖ * ρ⁻¹ ≤ ‖x.2 - z‖ + t := by
      have h3 := (norm_fst_le (x - q)).trans hx
      have h4 := (norm_snd_le (x - q)).trans hx
      have h5 := norm_le_norm_add_norm_sub' x.1 q.1
      have h6 := norm_sub_le_norm_sub_add_norm_sub x.2 q.2 z
      have h7 := norm_sub_le_norm_sub_add_norm_sub q.2 x.2 z
      rw [hq2, hsmul] at h6 h7
      rw [norm_sub_rev] at h7
      exact ⟨h5.trans (add_le_add hq1 h3), h6.trans (by rw [add_comm]; gcongr; exact h4),
        h7.trans (by rw [add_comm]; gcongr; exact h4)⟩
    have hball {x : ℂ × ℂ} (h3 : ‖x.1‖ < 1 / 2) (h4 : ‖x.2 - z‖ < 1 / 4) :
        x ∈ ball (0 : ℂ × ℂ) (1 / 2) := by
      refine mem_ball_zero_iff.2 (max_lt h3 ?_)
      have := norm_le_norm_add_norm_sub' x.2 z
      linarith
    have h12 : ball (0 : ℂ × ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have hxs {x : ℂ × ℂ} (h3 : x ∈ closedBall q s) : x ∈ ball (0 : ℂ × ℂ) (1 / 2) := by
      obtain ⟨h4, h5, -⟩ := hx x (mem_closedBall_iff_norm.1 h3)
      exact hball (by linarith) (by linarith)
    refine ((ht.le_exp q s hs0 (fun x h3 => h12 (hxs h3)) fun x h3 => ?_).1).trans ?_
    · by_contra! h4
      obtain ⟨x', h5, h6⟩ := hw x (hxs h3) h4
      obtain ⟨h7, h8, h9⟩ := hx x' (t := s + C * ρ⁻¹) (by
        rw [add_comm]
        exact norm_sub_le_norm_sub_add_norm_sub x' x q |>.trans
          (add_le_add (mem_closedBall_iff_norm.1 h5) (mem_closedBall_iff_norm.1 h3)))
      have h10 := mem_ball_zero_iff.1 (h12 (hball (x := x') (by linarith) (by linarith)))
      obtain ⟨h11, h13⟩ := hy x'.1 (mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt h10))
      obtain ⟨i, h14⟩ := h13 x'.2 (mem_ball_zero_iff.2 ((norm_snd_le _).trans_lt h10)) h6
      have h15 : η * ‖x'.1‖ + η * ρ⁻¹ ≤ ρ⁻¹ := by
        calc η * ‖x'.1‖ + η * ρ⁻¹ ≤ η * ((2 * R + C) * ρ⁻¹) + η * ρ⁻¹ := by
              gcongr
              linarith
          _ = η * (2 * R + C + 1) * ρ⁻¹ := by ring
          _ ≤ 1 * ρ⁻¹ := by gcongr
          _ = ρ⁻¹ := one_mul _
      have h16 : ‖x'.2 - y 0 i‖ ≤ ρ⁻¹ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub x'.2 (y x'.1 i) (y 0 i), h11 i]
      rcases hyz i with h17 | h17
      · linarith [norm_sub_le_norm_sub_add_norm_sub x'.2 (y 0 i) z]
      · linarith [norm_sub_le_norm_sub_add_norm_sub (y 0 i) x'.2 z, norm_sub_rev (y 0 i) x'.2]
    · rw [Real.sqrt_sq hρ.le, mul_add, mul_one_div]
      refine add_le_add_left ?_ _
      have h3 : -(ρ * s / K) = b / K + -(‖p.2‖ / K) := by
        rw [hs]
        field_simp
        ring
      rw [h3, Real.exp_add, ← mul_assoc]
      gcongr <;> linarith

/-- Along a subsequence each of finitely many sequences in the plane converges or tends to infinity.
-/
private theorem exists_subseq_tendsto_or {m : ℕ} (y : ℕ → Fin m → ℂ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, (∃ c, Tendsto (fun n => y (s n) i) atTop (𝓝 c)) ∨
      Tendsto (fun n => ‖y (s n) i‖) atTop atTop := by
  obtain ⟨a, -, s, hs, ha⟩ := (isCompact_closedBall (0 : Fin m → ℝ × ℂ) 1).tendsto_subseq
    (x := fun n i => ((1 + ‖y n i‖)⁻¹, (1 + ‖y n i‖)⁻¹ • y n i)) fun n => by
      refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
      have h1 := norm_nonneg (y n i)
      refine max_le ?_ ?_
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
  refine ⟨s, hs, fun i => ?_⟩
  have h1 := (tendsto_pi_nhds.1 ha i).fst_nhds
  have h2 := (tendsto_pi_nhds.1 ha i).snd_nhds
  have h3 (n : ℕ) : 0 < 1 + ‖y n i‖ := by positivity
  by_cases h0 : (a i).1 = 0
  · refine .inr ?_
    rw [h0] at h1
    have h4 := (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun n => inv_pos.2 (h3 _)⟩ :
      Tendsto _ atTop (𝓝[>] (0 : ℝ))).inv_tendsto_nhdsGT_zero
    refine (tendsto_atTop_add_const_left atTop (-1) h4).congr fun n => ?_
    simp
  · refine .inl ⟨_, ((h1.inv₀ h0).smul h2).congr fun n =>
      inv_smul_smul₀ (inv_pos.2 (h3 (s n))).ne' _⟩

/-- Sections near parallel sheets are near pullbacks of vortices, in lengths `1 / √r`. -/
private theorem exists_isNearPullback_of_hasRootsNear {K : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hJ : ∀ p x, J p x = I • x ∧ L p x = x) {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (h : ∀ n, IsVortexSection J K (r n) (ball 0 1) (w n) (A n) ∧
      HasSmallTorsion J K (r n) (ball 0 1) (w n) (A n) ∧
      HasVortexTrace L K (r n) (ball 0 1) (w n) (A n) ∧
      ∫ p in ball 0 1, ‖windingForm (w n) (A n) p‖ ≤ K) {m : ℕ} {y : ℕ → ℂ → Fin m → ℂ}
    (hy : ∀ η > 0, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) 1, (∀ i, ‖y n ζ i - y n 0 i‖ ≤ η * ‖ζ‖) ∧
      HasRootsNear (fun x => w n (ζ, x)) 1 (η / √(r n)) (y n ζ)) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1 / 4)
    (hyz : ∀ i, (∃ c, Tendsto (fun n => √(r n) * (y n 0 i - z n)) atTop (𝓝 c)) ∨
      Tendsto (fun n => ‖√(r n) * (y n 0 i - z n)‖) atTop atTop) :
    ∃ (K' : ℝ) (δ R : ℕ → ℝ) (A' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ), 0 < K' ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto R atTop atTop ∧ ∀ᶠ n in atTop, IsNearPullback (1 / 2) K' (δ n) (R n)
        (fun p => w n ((0, z n) + (√(r n))⁻¹ • p)) (A' n) := by
  have hK : 1 ≤ K := by
    have h1 := ((h 0).2.2.1 0 (mem_ball_self one_pos)).1 (1, 0)
    have h2 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    rw [(hJ _ _).2, h2, mul_one] at h1
    exact h1.1
  obtain ⟨C, hC⟩ := exists_eq_zero_of_norm_sq_lt K
  obtain ⟨B, hB, hyB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, (∀ᶠ n in atTop, ‖√(r n) * (y n 0 i - z n)‖ ≤ B) ∨
      Tendsto (fun n => ‖√(r n) * (y n 0 i - z n)‖) atTop atTop := by
    have h1 (i : Fin m) : ∃ b : ℝ, 0 ≤ b ∧ ((∀ᶠ n in atTop, ‖√(r n) * (y n 0 i - z n)‖ ≤ b) ∨
        Tendsto (fun n => ‖√(r n) * (y n 0 i - z n)‖) atTop atTop) := by
      rcases hyz i with ⟨c, hc⟩ | h1
      · exact ⟨‖c‖ + 1, by positivity, .inl (hc.norm.eventually_le_const (lt_add_one _))⟩
      · exact ⟨0, le_rfl, .inr h1⟩
    choose b hb hb' using h1
    exact ⟨∑ i, b i, Finset.sum_nonneg fun i _ => hb i, fun i => (hb' i).imp_left fun h =>
      h.mono fun n hn => hn.trans (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ i))⟩
  have hJs : IsNearlyStandard J K (ball 0 1) :=
    { apply_apply p _ x := by rw [(hJ _ _).1, (hJ _ _).1, smul_smul, I_mul_I, neg_one_smul]
      norm_sub_smul_le p _ x := by
        rw [(hJ p x).1, sub_self, norm_zero]
        positivity
      norm_sub_le p q _ _ := by
        rw [ContinuousLinearMap.ext fun x => (hJ p x).1.trans (hJ q x).1.symm, sub_self, norm_zero]
        positivity }
  set K' := 3 + (B + |C| + 2) + K * Real.exp ((B + |C| + 2) / K) with hK'
  have hs : Tendsto (fun n => √(r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hr
  obtain ⟨R, hR, hR'⟩ := exists_tendsto_diagonal (P := fun R n =>
    IsNearPullback (1 / 2) K' (1 / ((R : ℝ) + 1)) R
      (fun p => w n ((0, z n) + (√(r n))⁻¹ • p)) fun p => (A n ((0, z n) + (√(r n))⁻¹ • p)).comp
        ((√(r n))⁻¹ • ContinuousLinearMap.id ℝ _)) fun R => by
    have hε : (0 : ℝ) < 1 / (R + 1) := Nat.one_div_pos_of_nat
    have hη : 0 < 1 / (2 * R + |C| + 1) := by positivity
    have h1 : ∀ᶠ n in atTop, ∀ i, ‖√(r n) * (y n 0 i - z n)‖ ≤ B ∨
        2 * R + |C| + 2 ≤ ‖√(r n) * (y n 0 i - z n)‖ := by
      refine eventually_all.2 fun i => ?_
      rcases hyB i with h2 | h2
      · exact h2.mono fun n hn => .inl hn
      · exact (h2.eventually_ge_atTop _).mono fun n hn => .inr hn
    filter_upwards [hs.eventually_ge_atTop 1, hr.eventually_ge_atTop C, h1, hy _ hη,
      (hs.const_div_atTop (2 * R + |C| + 1)).eventually_le_const (u := 1 / 4) (by norm_num),
      (hs.const_div_atTop K).eventually_le_const hε] with n f1 f2 f3 f4 f5 f6
    have hρ : 0 < √(r n) := one_pos.trans_le f1
    have hrn : r n = √(r n) ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.1 hρ).le).symm
    set ρ := √(r n) with hρdef
    obtain ⟨g1, g2, g3, g4⟩ := h n
    have h2 := hC J (r n) (w n) (A n) f2 hJs g1 g4
    rw [hrn] at g1 g2 g3 
    have h3 : K ≤ K * Real.exp ((B + |C| + 2) / K) :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    have h4 : R / ρ ≤ (2 * R + |C| + 1) / ρ := by
      gcongr
      linarith [abs_nonneg C, (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    refine isNearPullback_of_le (by linarith) f1 (fun p x => (hJ p x).1) g1 g2.le_one_sub
      (fun p hp => ?_) (by linarith [abs_nonneg C]) f6 fun p hp => ⟨?_, ?_⟩
    · have h5 := (g3 p hp).2 p hp
      simp only [(hJ _ _).2, sub_self, norm_zero, mul_zero, add_zero] at h5
      rwa [Real.sqrt_sq hρ.le] at h5
    · have h5 : ‖ρ⁻¹ • p‖ ≤ R / ρ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (mem_ball_zero_iff.1 hp).le hρ.le
      have h6 : ‖((0, z n) : ℂ × ℂ)‖ ≤ 1 / 4 := by simpa [Prod.norm_def] using hz n
      exact mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by linarith))
    · have h5 := one_sub_le_exp (η := 1 / (2 * R + |C| + 1)) hK (abs_nonneg C) hB hρ hη.le (hz n) g2
        (fun p hp hw => ?_) (fun ζ hζ => ⟨(f4 ζ hζ).1, (f4 ζ hζ).2.1⟩) (fun i => ?_)
          (one_div_mul_cancel (by positivity)).le f5 (mem_ball_zero_iff.1 hp).le
      · refine h5.trans (add_le_add_right (le_trans ?_ f6) _)
        exact div_le_div_of_nonneg_left (by linarith) hρ (by nlinarith)
      · obtain ⟨q, hq, h6⟩ := h2 p hp hw
        exact ⟨q, closedBall_subset_closedBall (by gcongr; exact le_abs_self C) hq, h6⟩
      · have h6 := f3 i
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le, mul_comm] at h6
        rwa [le_div_iff₀ hρ, div_le_iff₀ hρ]
  exact ⟨K', fun n => 1 / ((R n : ℝ) + 1), fun n => R n, _, by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hR, tendsto_natCast_atTop_atTop.comp hR, hR'⟩

/-- Sections that converge up to phases turn as often as the limit. -/
private theorem eventually_hasWinding {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {w : ℕ → ℂ × ℂ → ℂ} {θ : ℕ → ℂ × ℂ → ℝ} (hw : ∀ n, ContinuousOn (w n) (ball 0 (R n)))
    (hθ : ∀ n, ContinuousOn (θ n) (ball 0 (R n))) {α : ℂ → ℂ} (hα : Continuous α)
    (h : ∀ B, TendstoUniformlyOn (fun n p => exp (θ n p * I) * w n p) (fun p => α p.2) atTop
      (closedBall 0 B)) {a : ℂ} {s : ℝ} {k : ℤ}
    (hk : HasWinding (fun t => α (a + s * exp (2 * Real.pi * t * I))) 1 k) :
    ∀ᶠ n in atTop, HasWinding (fun t => w n (0, a + s * exp (2 * Real.pi * t * I))) 1 k := by
  set x := fun t : ℝ => a + s * exp (2 * Real.pi * t * I) with hx
  have hxc : Continuous x := by fun_prop
  have hxp : Function.Periodic x 1 := fun t => by
    have h1 : (2 * Real.pi * (t + 1 : ℝ) * I : ℂ) = 2 * Real.pi * t * I + 2 * Real.pi * I := by
      push_cast
      ring
    simp only [hx]
    rw [h1, exp_add, exp_two_pi_mul_I, mul_one]
  have hx1 : x 1 = x 0 := by simpa using hxp 0
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hα.comp hxc).norm.continuousOn (s := Icc (0 : ℝ) 1)
  have hmin (t : ℝ) : ‖α (x t₀)‖ ≤ ‖α (x t)‖ := by
    obtain ⟨t', ht', h1⟩ := hxp.exists_mem_Ico₀ one_pos t
    rw [h1]
    exact ht₀ (Ico_subset_Icc_self ht')
  have hmem (t : ℝ) : ((0, x t) : ℂ × ℂ) ∈ closedBall 0 (‖a‖ + |s|) := by
    have h1 : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ = |s| := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul,
        norm_exp_ofReal_mul_I, mul_one]
    have h2 := norm_add_le a (s * exp (2 * Real.pi * t * I))
    rw [h1] at h2
    simpa [Prod.norm_def] using h2
  filter_upwards [hR.eventually_gt_atTop (‖a‖ + |s|), Metric.tendstoUniformlyOn_iff.1
    (h (‖a‖ + |s|)) _ (norm_pos_iff.2 (hk.1 t₀))] with n h1 h2
  have hmem' (t : ℝ) : ((0, x t) : ℂ × ℂ) ∈ ball 0 (R n) := closedBall_subset_ball h1 (hmem t)
  have hxc' : Continuous fun t => ((0, x t) : ℂ × ℂ) := by fun_prop
  have hθc : Continuous fun t => (θ n (0, x t) : ℂ) :=
    continuous_ofReal.comp ((hθ n).comp_continuous hxc' hmem')
  have h3 : HasWinding (fun t => exp (θ n (0, x t) * I) * w n (0, x t)) 1 k := by
    refine hk.of_norm_sub_lt (hα.comp hxc) (congrArg α hx1) ?_ (by simp only [hx1]) (r := 1)
      fun t => ?_
    · exact (hθc.mul continuous_const).cexp.mul ((hw n).comp_continuous hxc' hmem')
    · have h4 := h2 _ (hmem t)
      rw [dist_eq_norm, norm_sub_rev] at h4
      simpa using h4.trans_le (hmin t)
  have h4 := hasWinding_exp_mul h3 (ψ := fun t => -(θ n (0, x t) * I)) (by fun_prop)
    (by simp only [hx1])
  simpa only [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] using h4

/-- Functions with the same zeros turn equally often on circles that are not near the zeros. -/
private theorem eq_of_hasRootsNear {ρ η s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {f g : ℂ → ℂ} {m : ℕ}
    {y : Fin m → ℂ} (hf : HasRootsNear f 1 (η / ρ) y) (hg : HasRootsNear g 1 (η / ρ) y) {z a : ℂ}
    (hη : ∀ i, η < |‖ρ * (y i - z) - a‖ - s|) (hz : ‖z‖ + (‖a‖ + s) / ρ < 1) {k k' : ℤ}
    (hk : HasWinding (fun t => f (z + ρ⁻¹ * (a + s * exp (2 * Real.pi * t * I)))) 1 k)
    (hk' : HasWinding (fun t => g (z + ρ⁻¹ * (a + s * exp (2 * Real.pi * t * I)))) 1 k') :
    k = k' := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h1 : closedBall (z + ρ⁻¹ * a) (s / ρ) ⊆ ball 0 1 := fun x hx => by
    have h1 := norm_le_norm_add_norm_sub' x (z + ρ⁻¹ * a)
    have h2 := norm_add_le z (ρ⁻¹ * a)
    rw [norm_mul, norm_real, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div] at h2
    rw [add_div] at hz
    exact mem_ball_zero_iff.2 (by linarith [mem_closedBall_iff_norm.1 hx])
  have h2 (i : Fin m) : η / ρ < |‖y i - (z + ρ⁻¹ * a)‖ - s / ρ| := by
    have h1 : ‖ρ * (y i - z) - a‖ - s = ρ * (‖y i - (z + ρ⁻¹ * a)‖ - s / ρ) := by
      have h2 : ρ * (y i - z) - a = ρ * (y i - (z + ρ⁻¹ * a)) := by
        push_cast
        field_simp
        ring
      rw [h2, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      field_simp
    have h3 := hη i
    rwa [h1, abs_mul, abs_of_pos hρ, ← div_lt_iff₀' hρ] at h3
  have h3 (t : ℝ) : z + ρ⁻¹ * (a + s * exp (2 * Real.pi * t * I)) =
      z + ρ⁻¹ * a + (s / ρ : ℝ) * exp (2 * Real.pi * t * I) := by
    push_cast
    ring
  simp only [h3] at hk hk'
  exact (hk.unique (hf.2 _ _ (div_pos hs hρ) h1 h2)).trans
    ((hg.2 _ _ (div_pos hs hρ) h1 h2).unique hk')

/-- **Sections with the same zeros** have the same length. -/
theorem tendsto_norm_sub_norm_of_hasRootsNear {K : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ∀ p x, J p x = I • x ∧ L p x = x)
    {w : Fin 2 → ℕ → ℂ × ℂ → ℂ} {A : Fin 2 → ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (h : ∀ j n, IsVortexSection J K (r n) (ball 0 1) (w j n) (A j n) ∧
      HasSmallTorsion J K (r n) (ball 0 1) (w j n) (A j n) ∧
      HasVortexTrace L K (r n) (ball 0 1) (w j n) (A j n) ∧
      ∫ p in ball 0 1, ‖windingForm (w j n) (A j n) p‖ ≤ K) {m : ℕ} {y : ℕ → ℂ → Fin m → ℂ}
    (hy : ∀ η > 0, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) 1, (∀ i, ‖y n ζ i - y n 0 i‖ ≤ η * ‖ζ‖) ∧
      ∀ j, HasRootsNear (fun x => w j n (ζ, x)) 1 (η / √(r n)) (y n ζ)) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1 / 4) :
    Tendsto (fun n => ‖w 0 n (0, z n)‖ - ‖w 1 n (0, z n)‖) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, hs, hyz⟩ := exists_subseq_tendsto_or
    fun n i => √(r (ns n)) * (y (ns n) 0 i - z (ns n))
  have hσ : Tendsto (fun n => ns (s n)) atTop atTop := hns.comp hs.tendsto_atTop
  have hP (j : Fin 2) := exists_isNearPullback_of_hasRootsNear (hr.comp hσ) hJ
    (fun n => h j (ns (s n))) (fun η hη => (hσ.eventually (hy η hη)).mono fun n hn ζ hζ =>
      ⟨(hn ζ hζ).1, (hn ζ hζ).2 j⟩) (fun n => hz (ns (s n))) hyz
  choose K' δ R A' hK' hδ hR hP using hP
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hP 0).and (hP 1))
  have hT := tendsto_add_atTop_nat N
  obtain ⟨s₀, q, α, θ, hs₀, hα, hθ, hlim⟩ := exists_subseq_tendsto_vortex (by norm_num) (hK' 0)
    ((hδ 0).comp hT) ((hR 0).comp hT) fun n => (hN (n + N) (by omega)).1
  have hT₀ := hT.comp hs₀.tendsto_atTop
  obtain ⟨s₁, q', α', θ', hs₁, hα', hθ', hlim'⟩ := exists_subseq_tendsto_vortex (by norm_num)
    (hK' 1) ((hδ 1).comp hT₀) ((hR 1).comp hT₀) fun n => (hN (s₀ n + N) (by omega)).2
  have hT₁ := hs₁.tendsto_atTop
  have hn {θ : ℕ → ℂ × ℂ → ℝ} {f : ℕ → ℂ × ℂ → ℂ} {α : ℂ → ℂ} (h : TendstoUniformlyOn
      (fun n p => exp (θ n p * I) * f n p) (fun p => α p.2) atTop (closedBall 0 0)) :
      Tendsto (fun n => ‖f n 0‖) atTop (𝓝 ‖α 0‖) := by
    simpa [norm_exp_ofReal_mul_I] using (h.tendsto_at (mem_closedBall_self le_rfl)).norm
  have h1 := ((hn (hlim 0).1).comp hT₁).sub (hn (hlim' 0).1)
  refine ⟨fun n => s (s₀ (s₁ n) + N), ?_⟩
  have hsm (ρ : ℝ) (z x : ℂ) : ((0, z) + ρ⁻¹ • (0, x) : ℂ × ℂ) = (0, z + (ρ⁻¹ : ℝ) * x) := by
    rw [Prod.smul_mk, smul_zero, real_smul, Prod.mk_add_mk, add_zero]
  have h2 : ‖α' 0‖ = ‖α 0‖ := by
    refine norm_eq_of_hasWinding (by norm_num) hα hα' (fun a => ?_) 0
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
        η < |‖√(r (ns (s n))) * (y (ns (s n)) 0 i - z (ns (s n))) - a‖ - t| := by
      refine eventually_all.2 fun i => ?_
      rcases hyz i with ⟨c, hc⟩ | hc
      · have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ ‖c - a‖ := by
          rcases eq_or_ne 0 ‖c - a‖ with h5 | h5
          · exact h5 ▸ eventually_mem_nhdsWithin.mono fun t ht => ne_of_gt ht
          · exact (eventually_ne_nhds h5).filter_mono nhdsWithin_le_nhds
        filter_upwards [h4] with t ht
        filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 ht.symm))] with η hη
        exact ((hc.sub_const a).norm.sub_const t).abs.eventually_const_lt hη.2
      · refine .of_forall fun t => .of_forall fun η => ?_
        filter_upwards [hc.eventually_gt_atTop (η + t + ‖a‖)] with n hn
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        linarith [norm_sub_norm_le (√(r (ns (s n))) * (y (ns (s n)) 0 i - z (ns (s n)))) a]
    filter_upwards [h3, self_mem_nhdsWithin] with t h4 ht k k' hk hk'
    obtain ⟨η, h5, hη⟩ := ((eventually_all.2 h4).and self_mem_nhdsWithin).exists
    have h6 := hT₁.eventually (eventually_hasWinding ((hR 0).comp hT₀)
      (fun n => (hN (s₀ n + N) (by omega)).1.contDiffOn.continuousOn)
        (fun n => (hθ n).continuousOn) hα.contDiff_section.continuous (fun B => (hlim B).1) hk)
    have h7 := eventually_hasWinding ((hR 1).comp (hT₀.comp hT₁))
      (fun n => (hN (s₀ (s₁ n) + N) (by omega)).2.contDiffOn.continuousOn)
        (fun n => (hθ' n).continuousOn) hα'.contDiff_section.continuous (fun B => (hlim' B).1) hk'
    have hτ := hσ.comp (hT₀.comp hT₁)
    have h8 := ((Real.tendsto_sqrt_atTop.comp hr).comp hτ).const_div_atTop (‖a‖ + t)
    obtain ⟨n, g1, g2, g3, g4, g5, g6⟩ := (h6.and (h7.and ((hτ.eventually (hy η hη)).and
      (((hT₀.comp hT₁).eventually (eventually_all.2 h5)).and (((hr.comp hτ).eventually_gt_atTop
        0).and (h8.eventually_lt_const (u := 3 / 4) (by norm_num))))))).exists
    have g7 := (g3 0 (mem_ball_self one_pos)).2
    refine eq_of_hasRootsNear (Real.sqrt_pos.2 g5) ht (g7 0) (g7 1) g4
      ((add_lt_add_of_le_of_lt (hz _) g6).trans_eq (by norm_num)) ?_ ?_
    · simp only [hsm] at g1
      exact g1
    · simp only [hsm] at g2
      exact g2
  rw [h2, sub_self] at h1
  simpa using h1

end SeibergWitten.VortexPosition
