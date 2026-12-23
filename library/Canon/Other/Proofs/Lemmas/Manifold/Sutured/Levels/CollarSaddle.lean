import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildSlab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.MorseLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The collar beside a critical level of the sheet

At a non-degenerate critical point of a function on a sheet each of the two copies of the sheet in
a rounded cut of small width has its critical point on one side of the critical level, the side
being that of the copy. So just above the level the cuts are monotone slabs of positive sign and
just below of negative sign.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_isMonotoneSlab_critical`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {z : N → ℝ}

/-- The coordinates beside a point of the sheet: two along it and the imaginary part. -/
private abbrev V := EuclideanSpace ℝ (Fin 2) × ℝ

omit [IsManifold (𝓡 3) ∞ N] in
/-- The chain rule in coordinates. -/
private theorem mvfderiv_chart {e : V → N} {f : N → ℝ} {p : V}
    (he : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) e p) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e p))
    (v : V) :
    mvfderiv (𝓡 3) f (e p) (mfderiv 𝓘(ℝ, V) (𝓡 3) e p v) = fderiv ℝ (f ∘ e) p v := by
  have h := (hf.hasMFDerivAt.comp p he.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

omit [IsManifold (𝓡 3) ∞ N] in
/-- Near a non-degenerate critical point of `z` on the sheet, every cut rises along some vector
that raises `z` at unit speed, at all points not below the critical level. -/
private theorem eventually_exists_rising (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    {x : N} (hx : 0 < P.height x) (hx1 : φ x = 1) (hzx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hcr : ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x))
    (e : OpenPartialHomeomorph V N) (he0 : (0, 0) ∈ e.source) (hex : e (0, 0) = x)
    (he : ContMDiffOn 𝓘(ℝ, V) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ e.symm e.target)
    (heq : ∀ p ∈ e.source, (φ (e p)).im = p.2)
    (hnd : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ fun y => z (e (y, 0))) 0 u v = 0) → u = 0) :
    ∀ᶠ y in 𝓝 x, z x ≤ z y → 0 < P.height y → 0 < cutGauge φ y → ∀ ε, ∃ w,
      mvfderiv (𝓡 3) z y w = 1 ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ ε) y w := by
  have h0 : ((0, 0) : V) = 0 := rfl
  rw [h0] at he0 hex
  set T := e.source
  have hT : IsOpen T := e.open_source
  have hH := P.isCompactSide.contMDiff
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hed : ∀ p ∈ T, MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) e p := fun p hp =>
    (he.contMDiffAt (hT.mem_nhds hp)).mdifferentiableAt (by simp)
  have hchain : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ p ∈ T, ∀ v : V,
      mvfderiv (𝓡 3) f (e p) (mfderiv 𝓘(ℝ, V) (𝓡 3) e p v) = fderiv ℝ (f ∘ e) p v :=
    fun hf p hp v => mvfderiv_chart (hed p hp) ((hf _).mdifferentiableAt (by simp)) v
  set Z : V → ℝ := z ∘ e
  set H : V → ℝ := P.height ∘ e
  set U : V → ℝ := fun p => (φ (e p)).re
  have hZ : ContDiffOn ℝ ∞ Z T := (hz.comp_contMDiffOn he).contDiffOn
  have hHs : ContDiffOn ℝ ∞ H T := (hH.comp_contMDiffOn he).contDiffOn
  have hUc : ContinuousAt U 0 := Complex.continuous_re.continuousAt.comp
    (hφ.contMDiff.continuous.continuousAt.comp (e.continuousAt he0))
  have hdq : ∀ p ∈ T, ∀ v : V,
      mvfderiv (𝓡 3) (fun y => (φ y).im) (e p) (mfderiv 𝓘(ℝ, V) (𝓡 3) e p v) = v.2 :=
    fun p hp v => by
      have h : ((fun y => (φ y).im) ∘ e) =ᶠ[𝓝 p] Prod.snd :=
        eventually_of_mem (hT.mem_nhds hp) heq
      rw [hchain hq p hp, h.fderiv_eq, fderiv_snd]
      rfl
  -- the differential of `z` and its derivative
  set C : V → V →L[ℝ] ℝ := fderiv ℝ Z
  have hC : ContDiffOn ℝ ∞ C T := hZ.fderiv_of_isOpen hT (by simp)
  have hCd : HasFDerivAt C (fderiv ℝ C 0) 0 :=
    ((hC.differentiableOn (by simp)).differentiableAt (hT.mem_nhds he0)).hasFDerivAt
  set ι := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hC0 : (C 0).comp ι = 0 := ContinuousLinearMap.ext fun u => by
    by_contra hne
    refine hcr (hex ▸ surjective_mfderiv_pair ((hq (e 0)).mdifferentiableAt (by simp))
      ((hz (e 0)).mdifferentiableAt (by simp)) ?_ (v := mfderiv 𝓘(ℝ, V) (𝓡 3) e 0 (ι u)) ?_ ?_)
    · rw [hex]; exact hφ.regular x hx.le hx1
    · exact hdq 0 he0 (ι u)
    · exact fun h => hne ((hchain hz 0 he0 (ι u)).symm.trans h)
  set l := C 0 (0, 1) with hl
  have hC0' : ∀ v : V, C 0 v = v.2 * l := fun v => by
    have : v = ι v.1 + v.2 • ((0, 1) : V) := by ext <;> simp [ι]
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul, show C 0 (ι v.1) = 0 from DFunLike.congr_fun hC0 v.1,
      zero_add]
  have hl0 : l ≠ 0 := fun h => hzx <| ContinuousLinearMap.ext fun v => by
    have hxt : x ∈ e.target := hex ▸ e.map_source he0
    have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) e.symm x :=
      (he'.contMDiffAt (e.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
    have h1 : e.symm x = 0 := hex ▸ e.left_inv he0
    have hZd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) Z (e.symm x) := by
      rw [h1]
      exact ((hZ.differentiableOn (by simp)).differentiableAt
        (hT.mem_nhds he0)).mdifferentiableAt
    have hev : Z ∘ e.symm =ᶠ[𝓝 x] z := eventually_of_mem (e.open_target.mem_nhds hxt)
      fun y hy => congrArg z (e.right_inv hy)
    have h2 := DFunLike.congr_fun (hev.mfderiv_eq.symm.trans (mfderiv_comp x hZd hs)) v
    rw [h1, mfderiv_eq_fderiv] at h2
    refine h2.trans ?_
    exact (hC0' _).trans (by rw [h, mul_zero]; rfl)
  -- the non-degeneracy
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) V ℝ).flip ι).comp
      ((fderiv ℝ C 0).comp ι)
  have hLinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun u hu => hnd u fun v => ?_
    have hg : (fderiv ℝ fun y => z (e (y, 0))) =ᶠ[𝓝 0] fun y => (C (ι y)).comp ι := by
      filter_upwards [ι.continuous.continuousAt.preimage_mem_nhds
        (hT.mem_nhds (show ι 0 ∈ T by rw [map_zero]; exact he0))] with y hy
      exact (((hZ.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hy)).hasFDerivAt.comp
        y ι.hasFDerivAt).fderiv
    have hd : HasFDerivAt (fun y => (C (ι y)).comp ι) L 0 := by
      have h1 : HasFDerivAt (fun y => C (ι y)) ((fderiv ℝ C 0).comp ι) 0 :=
        HasFDerivAt.comp 0 (by rw [map_zero]; exact hCd) ι.hasFDerivAt
      exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) V ℝ).flip ι).hasFDerivAt.comp
        0 h1)
    rw [hg.fderiv_eq, hd.fderiv, hu]
    rfl
  obtain ⟨K, hK0, hK⟩ :=
    L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hLinj)
  have hKu : ∀ u, ‖u‖ ≤ K * ‖L u‖ := fun u => by simpa using hK.le_mul_dist u 0
  -- the bounds near the point
  set D := fderiv ℝ C 0
  set dH : V → V →L[ℝ] ℝ := fderiv ℝ H
  have hdH : ContinuousAt dH 0 :=
    (hHs.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt (hT.mem_nhds he0)
  set ρ : V → ℝ := fun p => 2 * p.2 / (1 + U p)
  set μ : V → ℝ := fun p => ρ p * dH p (0, 1) + 2 * H p / U p
  set M := 2 * (|l| + 1) / P.height x * (‖dH 0‖ + 1)
  have hU0 : U 0 = 1 := by simp [U, hex, hx1]
  have hρc : ContinuousAt ρ 0 :=
    (continuousAt_const.mul continuous_snd.continuousAt).div (continuousAt_const.add hUc)
      (by rw [hU0]; norm_num)
  have hμc : ContinuousAt μ 0 := (hρc.mul (hdH.clm_apply continuousAt_const)).add
    ((continuousAt_const.mul (hHs.continuousOn.continuousAt (hT.mem_nhds he0))).div hUc
      (by rw [hU0]; norm_num))
  have hμ0 : P.height x < μ 0 := by
    simp [μ, ρ, H, hU0, hex]
    linarith
  have hlc : ContinuousAt (fun p => C p (0, 1)) 0 :=
    ((hC.continuousOn.continuousAt (hT.mem_nhds he0))).clm_apply continuousAt_const
  set K' : ℝ := 2 * K * (‖D‖ + M + 1) + 1
  have hK' : 0 < K' := by positivity
  have hr : ∀ᶠ p in 𝓝 (0 : V), ‖C p - C 0 - D (p - 0)‖ ≤ min 1 ((2 * K)⁻¹ : ℝ) * ‖p - 0‖ :=
    hCd.isLittleO.def (lt_min one_pos (by positivity))
  have hr' : ∀ᶠ p in 𝓝 (0 : V), ‖Z p - Z 0 - C 0 (p - 0)‖ ≤ |l| / (2 * K') * ‖p - 0‖ :=
    (((hZ.differentiableOn (by simp)).differentiableAt (hT.mem_nhds he0)).hasFDerivAt).isLittleO.def
      (by positivity)
  have hsign : ∀ᶠ p in 𝓝 (0 : V), 0 < l * C p (0, 1) ∧ |C p (0, 1)| < |l| + 1 := by
    refine ((continuousAt_const.mul hlc).eventually (lt_mem_nhds ?_)).and
      (hlc.abs.eventually (gt_mem_nhds (lt_add_one _)))
    exact mul_self_pos.2 hl0
  have key : ∀ᶠ p in 𝓝 (0 : V), Z 0 ≤ Z p → 0 < P.height (e p) → 0 < cutGauge φ (e p) → ∀ ε, ∃ w,
      mvfderiv (𝓡 3) z (e p) w = 1 ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ ε) (e p) w := by
    filter_upwards [hT.mem_nhds he0, hr, hr', hsign, hμc.eventually (lt_mem_nhds hμ0),
      hUc.eventually (lt_mem_nhds (show 1 / 2 < U 0 by rw [hU0]; norm_num)),
      (hdH.norm).eventually (gt_mem_nhds (lt_add_one _))]
      with p hp hCp hZp ⟨hlp, hlb⟩ hμp hUp hdHp hle hh hg ε
    obtain ⟨u, q⟩ := p
    set p : V := (u, q)
    have hpp : p - 0 = p := sub_zero p
    rw [hpp] at hCp hZp
    have hqp : (φ (e p)).im = q := heq p hp
    have hn : U p * U p + q * q = 1 := by
      rw [← hqp]
      simp only [U]
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one _ hh.le, one_pow]
    have hG : cutGauge φ (e p) = q * ρ p := by
      have h1 : cutGauge φ (e p) = 2 - 2 * U p := by
        simp only [cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, sub_zero, hqp, U] at hn ⊢
        linear_combination hn
      have h2 : 1 + U p ≠ 0 := by linarith
      rw [h1]
      show 2 - 2 * U p = q * (2 * q / (1 + U p))
      field_simp
      linear_combination -hn
    have hq0 : q ≠ 0 := fun h => hg.ne' (by rw [hG, h, zero_mul])
    set lp := C p (0, 1)
    have hlp0 : lp ≠ 0 := fun h => by simp [h] at hlp
    have hF : ∀ v : V, mvfderiv (𝓡 3) (P.cutHeight φ ε) (e p) (mfderiv 𝓘(ℝ, V) (𝓡 3) e p v) =
        q * (ρ p * dH p v + 2 * H p / U p * v.2) := fun v => by
      rw [hφ.mvfderiv_cutHeight, hφ.mvfderiv_cutGauge hh (by linarith : U p ≠ 0),
        hchain hH p hp, hdq p hp, hG, hqp]
      simp only [H, U, dH, comp_apply]
      ring
    -- a vector climbing straight across the sheet, or one turned along it
    have hfin : ∀ v : V, C p v = 1 → 0 < q * (ρ p * dH p v + 2 * H p / U p * v.2) → ∃ w,
        mvfderiv (𝓡 3) z (e p) w = 1 ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ ε) (e p) w :=
      fun v h1 h2 => ⟨mfderiv 𝓘(ℝ, V) (𝓡 3) e p v, (hchain hz p hp v).trans h1, by rwa [hF]⟩
    by_cases hgood : 0 < q * (μ p / lp)
    · refine hfin ((lp⁻¹ : ℝ) • (0, 1)) ?_ ?_
      · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlp0]
      · refine hgood.trans_eq ?_
        simp only [map_smul, smul_eq_mul, Prod.smul_snd, μ]
        ring
    by_cases hd : ∃ v : EuclideanSpace ℝ (Fin 2), ρ p * dH p (ι v) - μ p / lp * C p (ι v) ≠ 0
    · obtain ⟨v, hv⟩ := hd
      set d := ρ p * dH p (ι v) - μ p / lp * C p (ι v)
      set r := (q - μ p / lp) / d
      refine hfin ((lp⁻¹ - r * (C p (ι v) / lp)) • ((0, 1) : V) + r • ι v) ?_ ?_
      · simp only [map_add, map_smul, smul_eq_mul]
        field_simp
        ring
      · refine (mul_self_pos.2 hq0).trans_eq ?_
        have hr : r * d = q - μ p / lp := div_mul_cancel₀ _ hv
        simp only [map_add, map_smul, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
        simp only [d, μ, ι, ContinuousLinearMap.inl_apply] at hr ⊢
        linear_combination (norm := ring_nf) (-q) * hr
    -- neither: the point is below the level
    exfalso
    push Not at hd
    have hμp0 : 0 < μ p := hx.trans hμp
    have hbad : ∀ v, C p (ι v) = lp / μ p * (ρ p * dH p (ι v)) := fun v => by
      have := sub_eq_zero.1 (hd v)
      rw [this]
      field_simp
    have hρq : |ρ p| ≤ 2 * |q| := by
      simp only [ρ, abs_div, abs_mul, p, abs_two]
      exact div_le_self (by positivity) (by rw [abs_of_pos (by linarith)]; linarith)
    have hCι : ‖(C p).comp ι‖ ≤ M * |q| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [ContinuousLinearMap.comp_apply, hbad, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_pos hμp0]
      have h1 : |lp| / μ p ≤ (|l| + 1) / P.height x :=
        div_le_div₀ (by positivity) hlb.le hx hμp.le
      have h2 : |dH p (ι v)| ≤ (‖dH 0‖ + 1) * ‖v‖ :=
        ((dH p).le_opNorm _).trans (mul_le_mul hdHp.le (by simp [ι, Prod.norm_def])
          (norm_nonneg _) (by positivity))
      calc |lp| / μ p * (|ρ p| * |dH p (ι v)|)
          ≤ (|l| + 1) / P.height x * (2 * |q| * ((‖dH 0‖ + 1) * ‖v‖)) := by gcongr
        _ = M * |q| * ‖v‖ := by simp only [M]; ring
    have hpn : ‖p‖ ≤ ‖u‖ + |q| := max_le (le_add_of_nonneg_right (abs_nonneg q))
      (le_add_of_nonneg_left (norm_nonneg u))
    have hLu : ‖L u‖ ≤ min 1 ((2 * K)⁻¹ : ℝ) * ‖p‖ + (‖D‖ + M) * |q| := by
      have e1 : L u = (C p).comp ι - ((C p - C 0 - D p).comp ι) - (D (0, q)).comp ι := by
        rw [show D p = D (ι u) + D (0, q) by rw [← map_add]; simp [ι, p]]
        simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, hC0, sub_zero]
        simp only [L, D]
        abel_nf
        rfl
      have hι : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [ι, Prod.norm_def]
      rw [e1]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      have i1 : ‖(C p - C 0 - D p).comp ι‖ ≤ min 1 ((2 * K)⁻¹ : ℝ) * ‖p‖ :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hι)).trans hCp
      have i2 : ‖(D (0, q)).comp ι‖ ≤ ‖D‖ * |q| :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hι)).trans
          ((D.le_opNorm _).trans_eq (by simp [Prod.norm_def]))
      linarith
    have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 hK0
    have hu : ‖u‖ ≤ (K' - 1) * |q| := by
      have h1 := (hKu u).trans (mul_le_mul_of_nonneg_left hLu hKpos.le)
      have hm : (K : ℝ) * (min 1 ((2 * K)⁻¹ : ℝ) * ‖u‖) ≤ ‖u‖ / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right 1 ((2 * K)⁻¹ : ℝ)) (norm_nonneg u)
        refine (mul_le_mul_of_nonneg_left this hKpos.le).trans_eq ?_
        field_simp
      have hm' : (K : ℝ) * (min 1 ((2 * K)⁻¹ : ℝ) * |q|) ≤ K * |q| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg q) (min_le_left _ _)) hKpos.le
      have h3 : (K : ℝ) * (min 1 ((2 * K)⁻¹ : ℝ) * ‖p‖) ≤
          K * (min 1 ((2 * K)⁻¹ : ℝ) * ‖u‖) + K * (min 1 ((2 * K)⁻¹ : ℝ) * |q|) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpn (le_min zero_le_one (by positivity))) hKpos.le
      have h4 : (K' - 1) * |q| = 2 * (K * |q|) + 2 * (K * ((‖D‖ + M) * |q|)) := by
        simp only [K']; ring
      rw [mul_add] at h1
      linarith
    have hZq : |Z p - Z 0 - q * l| ≤ |l| / 2 * |q| := by
      rw [← hC0' p, ← Real.norm_eq_abs]
      refine hZp.trans ?_
      calc |l| / (2 * K') * ‖p‖ ≤ |l| / (2 * K') * (K' * |q|) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = |l| / 2 * |q| := by field_simp
    have hneg : q * l < 0 := by
      have h1 : q / lp ≤ 0 := by
        have := not_lt.1 hgood
        rw [mul_div_left_comm] at this
        exact nonpos_of_mul_nonpos_right this hμp0
      have h2 : q * l ≤ 0 := by
        rw [show q * l = q / lp * (l * lp) by field_simp]
        exact mul_nonpos_of_nonpos_of_nonneg h1 hlp.le
      exact h2.lt_of_ne (mul_ne_zero hq0 hl0)
    have := (abs_le.1 hZq).2
    have hlq : |l| * |q| = -(q * l) := by rw [← abs_mul, mul_comm l, abs_of_neg hneg]
    linarith
  have hxt : x ∈ e.target := hex ▸ e.map_source he0
  have hs : Tendsto e.symm (𝓝 x) (𝓝 0) := by
    have := e.continuousAt_symm hxt
    rwa [ContinuousAt, show e.symm x = 0 from hex ▸ e.left_inv he0] at this
  filter_upwards [e.open_target.mem_nhds hxt, hs.eventually key] with y hy hy' hle hh hg
  rw [e.right_inv hy] at hy'
  refine hy' ?_ hh hg
  simp only [Z, comp_apply, e.right_inv hy, hex]
  exact hle

/-- About a critical value of `z` on the sheet whose critical points are non-degenerate the cuts
of small width are monotone slabs, of negative sign below and of positive sign above. -/
theorem IsSheet.exists_isMonotoneSlab_critical (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {c : ℝ} (hedge : P.IsRegularLevel z c)
    (hrim : ∀ x ∈ P.rim φ, z x = c → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, z y)) x))
    (hcrit : P.IsMorseLevel φ z c) :
    ∃ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
      IsMonotoneSlab z (P.cutHeight φ ε) (-1) (c - η) c ∧
      IsMonotoneSlab z (P.cutHeight φ ε) 1 c (c + η) := by
  have hH := P.isCompactSide.contMDiff
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  set R : ℝ → Set N := fun σ => {y | 0 ≤ σ * (z y - c) → 0 < P.height y → 0 < cutGauge φ y →
    ∀ ε, ∃ w, mvfderiv (𝓡 3) z y w = 1 ∧ 0 < σ * mvfderiv (𝓡 3) (P.cutHeight φ ε) y w}
  have hpair : ∀ {f g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      ∀ {x}, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) → ∀ a b : ℝ,
      ∃ w, mvfderiv (𝓡 3) f x w = a ∧ mvfderiv (𝓡 3) g x w = b := fun hf hg x hs a b => by
    obtain ⟨w, hw⟩ := hs (a, b)
    have h := (mfderiv_pair_apply ((hf x).mdifferentiableAt (by simp))
      ((hg x).mdifferentiableAt (by simp)) w).symm.trans hw
    exact ⟨w, congrArg Prod.fst h, congrArg Prod.snd h⟩
  have htriple : ∀ {x}, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, z y)) x) → ∀ a : ℝ, ∃ w, mvfderiv (𝓡 3) P.height x w = a ∧
      mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 0 ∧ mvfderiv (𝓡 3) z x w = 1 := fun {x} hs a => by
    obtain ⟨w, hw⟩ := hs (a, 0, 1)
    have h1 := (hq x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h2 := (hz x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h := (mfderiv_pair_apply ((hH x).mdifferentiableAt (by simp)) (h1.prodMk_space h2)
      w).symm.trans hw
    have h' := (mfderiv_pair_apply h1 h2 w).symm.trans (congrArg Prod.snd h)
    exact ⟨w, congrArg Prod.fst h, congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hloc : ∀ x, 0 ≤ P.height x → z x = c → (P.height x = 0 ∨ φ x = 1) →
      ∀ σ : ℝ, σ ^ 2 = 1 → R σ ∈ 𝓝 x := by
    intro x hx hxc h0 σ hσ
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    have hσσ : (0 : ℝ) < σ * σ := mul_self_pos.2 hσ0
    by_cases hon : φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x)
    · refine mem_of_superset (eventually_exists_vector hφ hz hσ0 hx h0 (fun hh => ?_)
        fun h1 => ?_) fun y hy _ => hy
      · obtain ⟨w, hw₁, hw₂⟩ := hpair hH hz (hedge.transverse x hh hxc) σ 1
        exact ⟨w, hw₂, by rwa [hw₁]⟩
      · rcases hx.eq_or_lt with hh | hh
        · obtain ⟨w, hw₁, hw₂, hw₃⟩ := htriple (hrim x ⟨hh.symm, h1⟩ hxc) σ
          exact ⟨w, hw₃, hw₂, fun _ => by rwa [hw₁]⟩
        · obtain ⟨w, hw₁, hw₂⟩ := hpair hq hz (hon h1) 0 1
          exact ⟨w, hw₂, hw₁, fun h => absurd h hh.ne'⟩
    obtain ⟨h1, hns⟩ := Classical.not_imp.1 hon
    have hpos : 0 < P.height x := hx.lt_of_ne fun hh => hns <| by
      rintro ⟨a, b⟩
      obtain ⟨w, hw⟩ := hrim x ⟨hh.symm, h1⟩ hxc (0, a, b)
      have e1 := (hq x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have e2 := (hz x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      exact ⟨w, congrArg Prod.snd ((mfderiv_pair_apply ((hH x).mdifferentiableAt (by simp))
        (e1.prodMk_space e2) w).symm.trans hw)⟩
    obtain ⟨e, he0, hex, he, he', heq, hnd⟩ := (hcrit x ⟨hx, h1⟩ hxc).resolve_left hns
    have hzne := hedge.regular x hxc
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · refine mem_of_superset (eventually_exists_rising hφ hz hpos h1 hzne hns e he0 hex he he' heq
        hnd) fun y hy hle hh hg ε => ?_
      simpa using hy (by linarith) hh hg ε
    have hzd : ∀ y, mvfderiv (𝓡 3) (fun p => -z p) y = -mvfderiv (𝓡 3) z y := fun y =>
      ((hz y).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
    have hns' : ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, -z y)) x) :=
      fun hs => hns fun ⟨a, b⟩ => by
        obtain ⟨w, hw₁, hw₂⟩ := hpair hq hz.neg hs a (-b)
        rw [hzd] at hw₂
        exact ⟨w, (mfderiv_pair_apply ((hq x).mdifferentiableAt (by simp))
          ((hz x).mdifferentiableAt (by simp)) w).trans (Prod.ext hw₁ (neg_injective hw₂))⟩
    refine mem_of_superset (eventually_exists_rising hφ hz.neg hpos h1 (fun h => hzne ?_) hns' e
      he0 hex he he' heq fun u hu => hnd u fun v => ?_) fun y hy hle hh hg ε => ?_
    · exact neg_eq_zero.1 ((hzd x).symm.trans h)
    · have := hu v
      rw [show (fderiv ℝ fun y => -z (e (y, 0))) = fun y => -fderiv ℝ (fun y => z (e (y, 0))) y
        from funext fun y => fderiv_fun_neg, fderiv_fun_neg] at this
      exact neg_eq_zero.1 this
    · obtain ⟨w, hw, hw'⟩ := hy (by linarith) hh hg ε
      rw [hzd] at hw
      exact ⟨-w, by rw [map_neg]; exact hw, by rw [map_neg, neg_one_mul, neg_neg]; exact hw'⟩
  set W := interior (R 1) ∩ interior (R (-1))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ P.side, |z y - c| ≤ |t| →
      cutGauge φ y * P.height y ≤ |t| → y ∈ W := by
    refine P.isCompact_side.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hzc : z y = c
    swap
    · have hc : ContinuousAt (fun p : ℝ × N => |z p.2 - c| - |p.1|) (0, y) :=
        (((hz.continuous.comp continuous_snd).sub continuous_const).abs.sub
          continuous_fst.abs).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds
        (show (0 : ℝ) < |z y - c| - |(0 : ℝ)| by simp [sub_eq_zero, hzc]))] with p hp h
      exact absurd h (by linarith)
    by_cases hF : cutGauge φ y * P.height y = 0
    swap
    · have hc : ContinuousAt (fun p : ℝ × N => cutGauge φ p.2 * P.height p.2 - |p.1|) (0, y) :=
        ((((contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height).comp
          continuous_snd).sub continuous_fst.abs).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds
        (show (0 : ℝ) < cutGauge φ y * P.height y - |(0 : ℝ)| by
          rw [abs_zero, sub_zero]
          exact (mul_nonneg (Complex.normSq_nonneg _) hy).lt_of_ne' hF))] with p hp _ h
      exact absurd h (by linarith)
    have h0 : P.height y = 0 ∨ φ y = 1 := (mul_eq_zero.1 hF).elim
      (fun h => .inr (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h))) .inl
    have hW : W ∈ 𝓝 y := inter_mem (interior_mem_nhds.2 (hloc y hy hzc h0 1 (by norm_num)))
      (interior_mem_nhds.2 (hloc y hy hzc h0 (-1) (by norm_num)))
    filter_upwards [continuous_snd.continuousAt.eventually hW] with p hp _ _ using hp
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨t, ht0, t, ht0, fun ε hε => ?_⟩
  have hmem : ∀ y, P.cutHeight φ ε y = 0 → |z y - c| ≤ t →
      0 < P.height y ∧ 0 < cutGauge φ y ∧ y ∈ W := fun y hy hzy => by
    have hF : cutGauge φ y * P.height y = ε := sub_eq_zero.1 hy
    have hh : 0 < P.height y :=
      (P.cutHeight_nonneg_subset hε.1 (show 0 ≤ P.cutHeight φ ε y from hy.ge)).1
    exact ⟨hh, pos_of_mul_pos_left (hF ▸ hε.1) hh.le, ht y hh.le
      (hzy.trans (le_abs_self t)) (hF.trans_le (hε.2.trans (le_abs_self t)))⟩
  constructor
  · intro y hy hzy
    obtain ⟨hh, hg, hW⟩ := hmem y hy (abs_le.2 ⟨by linarith [hzy.1], by linarith [hzy.2]⟩)
    exact interior_subset hW.2 (by linarith [hzy.2]) hh hg ε
  · intro y hy hzy
    obtain ⟨hh, hg, hW⟩ := hmem y hy (abs_le.2 ⟨by linarith [hzy.1], by linarith [hzy.2]⟩)
    exact interior_subset hW.1 (by linarith [hzy.1]) hh hg ε

end Canon.Sutured.Piece

end
