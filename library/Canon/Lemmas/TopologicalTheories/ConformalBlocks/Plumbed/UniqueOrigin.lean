/-
An isotopy of the plane made to fix a disc about the origin.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Shear
import Canon.Lemmas.CobordismLow.Winding
import Canon.Lemmas.Port.Manifold.Surface.Twists.Displacement
import Canon.Lemmas.TopManifold.MovePoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isotopies of the plane which fix a disc

An isotopy of the plane with compact support ends at a diffeomorphism which is the identity near
the origin and turns no positive ray about it.  The isotopy is changed into one which fixes the
origin, then has the identity as differential there, then fixes a small disc at every time, with
the two ends unchanged.

## Main results

* `FarTopology.ConformalBlocks.exists_isotopy_fixing_origin`: the origin is fixed.
* `FarTopology.ConformalBlocks.exists_isotopy_fderiv_eq_id`: the differential there is fixed.
* `FarTopology.ConformalBlocks.exists_isotopy_fixing_ball`: a disc is fixed.
-/

open Set Filter Function Metric Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {G Gi : ℝ → ℂ → ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

/-- A smooth family of displacements with differential at most one half is inverted by a smooth
family, which fixes the points that are not displaced. -/
theorem exists_displacement_inverse {u : ℝ → ℂ → ℂ} (hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => u p.1 p.2)
    (hd : ∀ s z, ‖fderiv ℝ (u s) z‖ ≤ 1 / 2) :
    ∃ ψ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => ψ p.1 p.2) ∧
      (∀ s z, ψ s (z + u s z) = z) ∧ (∀ s z, ψ s z + u s (ψ s z) = z) ∧
      ∀ s z, u s z = 0 → ψ s z = z := by
  have hus : ∀ s, Differentiable ℝ (u s) := fun s =>
    (hu.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp)
  have hL : ∀ s, LipschitzWith (1 / 2 : NNReal) (u s) := fun s =>
    lipschitzWith_of_nnnorm_fderiv_le (hus s) fun z => by
      rw [← NNReal.coe_le_coe]
      simpa using hd s z
  have hinj : ∀ s z, Injective (fderiv ℝ (fun z => z + u s z) z) := fun s z => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_fun_add differentiableAt_fun_id (hus s z), fderiv_fun_id] at hv
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply] at hv
    have h := ((fderiv ℝ (u s) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd s z) (norm_nonneg v))
    rw [show fderiv ℝ (u s) z v = -v from eq_neg_of_add_eq_zero_right hv, norm_neg] at h
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])
  obtain ⟨ψ, hψ, hl, hr⟩ := Port.exists_inverse_family (φ := fun s z => z + u s z)
    (contDiff_snd.add hu)
    (fun s => TopManifold.bijective_add_of_lipschitzWith (by norm_num) (hL s)) hinj
  exact ⟨ψ, hψ, hl, hr, fun s z h => by simpa [h] using hl s z⟩

/-- A fixed smooth bump about the origin with a bound for its differential. -/
theorem exists_bump : ∃ (b : ℂ → ℝ) (B : ℝ), 0 ≤ B ∧ ContDiff ℝ ∞ b ∧ (∀ z, 0 ≤ b z ∧ b z ≤ 1) ∧
    (∀ z, ‖z‖ ≤ 1 → b z = 1) ∧ (∀ z, 2 ≤ ‖z‖ → b z = 0) ∧ ∀ z, ‖fderiv ℝ b z‖ ≤ B := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨B, hB⟩ :=
    ((b.contDiff (n := 1)).continuous_fderiv (by simp)).bounded_above_of_compact_support
      (b.hasCompactSupport.fderiv ℝ)
  exact ⟨b, B, (norm_nonneg _).trans (hB 0), b.contDiff, fun z => ⟨b.nonneg, b.le_one⟩,
    fun z hz => b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz),
    fun z hz => b.zero_of_le_dist (by simpa using hz), hB⟩

/-- **An isotopy with compact support may be made to fix the origin** when its end does. -/
theorem exists_isotopy_fixing_origin (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2)
    (hGi : ContDiff ℝ ∞ fun p : ℝ × ℂ => Gi p.1 p.2)
    (hinv : ∀ s z, Gi s (G s z) = z ∧ G s (Gi s z) = z)
    (hfix : ∀ s z, R ≤ ‖z‖ → G s z = z) (h0 : ∀ z, G 0 z = z) (h1 : ∀ z, G 1 z = Ψ z)
    (hΨ : Ψ 0 = 0) :
    ∃ (F Fi : ℝ → ℂ → ℂ) (R' : ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Fi p.1 p.2) ∧
      (∀ s z, Fi s (F s z) = z ∧ F s (Fi s z) = z) ∧ (∀ s z, R' ≤ ‖z‖ → F s z = z) ∧
      (∀ z, F 0 z = z) ∧ (∀ z, F 1 z = Ψ z) ∧ ∀ s, F s 0 = 0 := by
  obtain ⟨b, B, hB0, hb, hb01, hb1, hb0, hB⟩ := exists_bump
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let c : ℝ → ℂ := fun s => G (σ s) 0
  have hc : ContDiff ℝ ∞ c := hG.comp (hσ.prodMk contDiff_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hG.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))
  have hcM : ∀ s, ‖c s‖ ≤ M := fun s => hM _ (hσI s)
  obtain ⟨k, hk, hkB⟩ : ∃ k : ℝ, 0 < k ∧ k * B * M ≤ 1 / 2 := by
    refine ⟨1 / (2 * (B * M + 1)), by positivity, ?_⟩
    rw [mul_assoc, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hB0 hM0]
  let u : ℝ → ℂ → ℂ := fun s z => b (k • z) • c s
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => u p.1 p.2 :=
    (hb.comp (contDiff_snd.const_smul k)).smul (hc.comp contDiff_fst)
  have hud : ∀ s z, ‖fderiv ℝ (u s) z‖ ≤ 1 / 2 := fun s z => by
    have hd : HasFDerivAt (fun z => b (k • z))
        (k • fderiv ℝ b (k • z)) z := by
      have h := (hb.differentiable (by simp) (k • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul k)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    rw [(hd.smul_const (c s)).fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
      Real.norm_of_nonneg hk.le]
    refine le_trans ?_ hkB
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hk.le) (hcM s) (norm_nonneg _)
      (by positivity)
  obtain ⟨ψ, hψ, hl, hr, hψfix⟩ := exists_displacement_inverse hu hud
  have hufar : ∀ s z, 2 / k ≤ ‖z‖ → u s z = 0 := fun s z hz => by
    have h : 2 ≤ ‖k • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hk.le]
      rwa [div_le_iff₀' hk] at hz
    simp only [u, hb0 _ h, zero_smul]
  have hψ0 : ∀ s, ψ s (c s) = 0 := fun s => by
    have h := hl s 0
    simpa only [u, hb1 (k • (0 : ℂ)) (by simp), one_smul, zero_add] using h
  refine ⟨fun s z => ψ s (G (σ s) z), fun s z => Gi (σ s) (z + u s z), max R (2 / k),
    hψ.comp (contDiff_fst.prodMk (hG.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd))),
    hGi.comp ((hσ.comp contDiff_fst).prodMk (contDiff_snd.add hu)), fun s z => ⟨?_, ?_⟩,
    fun s z hz => ?_, fun z => ?_, fun z => ?_, hψ0⟩ <;> dsimp only
  · rw [hr, (hinv _ _).1]
  · rw [(hinv _ _).2, hl]
  · rw [hfix _ _ ((le_max_left _ _).trans hz)]
    exact hψfix s z (hufar s z ((le_max_right _ _).trans hz))
  · have hz : c 0 = 0 := by simp [c, σ, Real.smoothTransition.zero, h0]
    have hs : σ 0 = 0 := Real.smoothTransition.zero
    rw [hs, h0]
    exact hψfix 0 z (by simp [u, hz])
  · have hs : σ 1 = 1 := Real.smoothTransition.one
    have hz : c 1 = 0 := by simp [c, hs, h1, hΨ]
    rw [hs, h1]
    exact hψfix 1 _ (by simp [u, hz])

/-- A cut-off function of the distance from the origin which is one near it and changes slowly
on the logarithmic scale. -/
theorem exists_radialCutoff {η : ℝ} (hη : 0 < η) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ᶠ z in 𝓝 0, χ z = 1) ∧
      (∀ z, 1 ≤ ‖z‖ → χ z = 0) ∧ (∀ z z', ‖z‖ = ‖z'‖ → χ z = χ z') ∧
      ∀ z : ℂ, |z.re * fderiv ℝ χ z 1| ≤ η ∧ |z.im * fderiv ℝ χ z 1| ≤ η ∧
        |z.im * fderiv ℝ χ z I| ≤ η := by
  obtain ⟨ε, w, hε, -, hw, hw01, hw1, hw0, hwd⟩ :=
    _root_.exists_logCutoff (η := η / 2) (σ := 1) (by positivity) one_pos
  have hn : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  refine ⟨fun z => w (‖z‖ ^ 2), hw.comp hn, fun z => hw01 _, ?_,
    fun z hz => hw0 _ (one_le_pow₀ hz), fun z z' h => congrArg (fun x => w (x ^ 2)) h, fun z => ?_⟩
  · have h : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ^ 2 < ε :=
      hn.continuous.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    filter_upwards [h] with z hz using hw1 _ hz.le
  · have hd : ∀ v : ℂ, fderiv ℝ (fun z : ℂ => w (‖z‖ ^ 2)) z v =
        deriv w (‖z‖ ^ 2) * (2 * (z.re * v.re + z.im * v.im)) := fun v => by
      have h := (hw.differentiable (by simp) (‖z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt
      rw [show (fun z : ℂ => w (‖z‖ ^ 2)) = w ∘ fun z : ℂ => ‖z‖ ^ 2 from rfl, h.fderiv]
      simp [innerSL_apply_apply, Complex.inner, mul_comm, add_mul]
    have hs : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    obtain ⟨hlo, hhi⟩ := hwd (‖z‖ ^ 2) (by positivity)
    set D := deriv w (‖z‖ ^ 2)
    have hD : |D| * ‖z‖ ^ 2 ≤ η / 2 := by
      rw [← abs_of_nonneg (sq_nonneg ‖z‖), ← abs_mul, mul_comm, abs_le]
      constructor <;> linarith
    have hD0 := abs_nonneg D
    simp only [hd, one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add, abs_mul,
      abs_two]
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im, sq_nonneg |z.re|,
        sq_nonneg |z.im|]

/-- Along a continuous family of isomorphisms of the plane from the identity, the orientation
stays positive. -/
theorem im_conj_mul_pos {A : ℝ → ℂ →L[ℝ] ℂ} (hA : Continuous A) (hinj : ∀ t, Injective (A t))
    (h0 : A 0 = ContinuousLinearMap.id ℝ ℂ) (t : ℝ) : 0 < (conj (A t 1) * A t I).im := by
  set f := fun t => (conj (A t 1) * A t I).im with hf
  have hc : Continuous f := by
    have h1 : Continuous fun t => A t 1 := hA.clm_apply continuous_const
    have hI : Continuous fun t => A t I := hA.clm_apply continuous_const
    exact continuous_im.comp ((continuous_conj.comp h1).mul hI)
  have hne : ∀ t, f t ≠ 0 := fun t h => by
    have ha : A t 1 ≠ 0 := fun e => one_ne_zero ((hinj t) (by rw [e, map_zero]))
    have hN : (Complex.normSq (A t 1) : ℂ) * A t I =
        ((conj (A t 1) * A t I).re : ℂ) * A t 1 := by
      rw [show ((conj (A t 1) * A t I).re : ℂ) = conj (A t 1) * A t I from
        Complex.ext rfl (by simpa [hf] using h.symm), normSq_eq_conj_mul_self]
      ring
    have hv : A t ((Complex.normSq (A t 1)) • I - (conj (A t 1) * A t I).re • (1 : ℂ)) = 0 := by
      rw [map_sub, map_smul, map_smul, real_smul, real_smul, hN, sub_self]
    have := congrArg Complex.im (hinj t (hv.trans (map_zero _).symm))
    simp [ha] at this
  rcases lt_or_ge 0 (f t) with h | h
  · exact h
  · have hf0 : f 0 = 1 := by simp [hf, h0]
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
      hc.continuousOn ⟨h, by rw [hf0]; exact zero_le_one⟩
    exact absurd hu (hne u)

/-- The loop of the first column of the differentials at the origin does not turn, when the end
of the isotopy turns no positive ray. -/
theorem winding_fderiv_eq_zero (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2)
    (hinv : ∀ s z, Gi s (G s z) = z ∧ G s (Gi s z) = z) (hGi : ∀ s, Differentiable ℝ (Gi s))
    (hfix : ∀ s z, R ≤ ‖z‖ → G s z = z) (h0 : ∀ z, G 0 z = z) (h1 : ∀ z, G 1 z = Ψ z)
    (horig : ∀ s, G s 0 = 0) {θ : ℝ → ℝ} (hθ : Continuous θ) (hθ0 : θ 0 = 0) {R₁ : ℝ}
    (hθR : ∀ r, R₁ ≤ r → θ r = 0)
    (hΨθ : ∀ r : ℝ, 0 < r → Ψ r = ‖Ψ r‖ * exp (θ r * I)) (hΨ1 : fderiv ℝ Ψ 0 1 = 1) :
    CobordismLow.winding (fun s => fderiv ℝ (G s) 0 1) 0 1 = 0 := by
  let H : ℝ → ℝ → ℂ := fun s r => ∫ u : ℝ in (0 : ℝ)..1, fderiv ℝ (G s) (u * r : ℝ) 1
  have hGs : ∀ s, ContDiff ℝ ∞ (G s) := fun s =>
    hG.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have hD : ContDiff ℝ 1 fun p : ℝ × ℂ => fderiv ℝ (G p.1) p.2 :=
    ContDiff.fderiv (f := fun p : ℝ × ℂ => G p.1)
      (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (WithTop.coe_le_coe.2 le_top)
  have hF : Continuous fun x : (ℝ × ℝ) × ℝ => fderiv ℝ (G x.1.1) (x.2 * x.1.2 : ℝ) 1 :=
    (hD.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_ofReal.comp
      (continuous_snd.mul (continuous_snd.comp continuous_fst))))).clm_apply continuous_const
  have hHc : Continuous fun x : ℝ × ℝ => H x.1 x.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ℝ × ℝ) (u : ℝ) => fderiv ℝ (G x.1) (u * x.2 : ℝ) 1) hF 0 1
  have hHr : ∀ s (r : ℝ), (r : ℂ) * H s r = G s r := fun s r => by
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => G s (u * r : ℝ))
        ((r : ℂ) * fderiv ℝ (G s) (u * r : ℝ) 1) u := fun u => by
      have h := ((hGs s).differentiable (by simp) (u * r : ℝ)).hasFDerivAt.comp_hasDerivAt u
        (((hasDerivAt_id u).mul_const r).ofReal_comp)
      refine h.congr_deriv ?_
      rw [one_mul, show (r : ℂ) = r • (1 : ℂ) by simp, map_smul]
      simp
    have hint : IntervalIntegrable (fun u => (r : ℂ) * fderiv ℝ (G s) (u * r : ℝ) 1)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hF.comp ((continuous_const (y := (s, r))).prodMk
        continuous_id))).intervalIntegrable _ _
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hint
    rw [intervalIntegral.integral_const_mul] at this
    simpa [H, horig] using this
  have hH0 : ∀ s, H s 0 = fderiv ℝ (G s) 0 1 := fun s => by simp [H]
  have hne : ∀ s r, H s r ≠ 0 := fun s r h => by
    by_cases hr : r = 0
    · subst hr
      rw [hH0] at h
      have hc := ((hGi s (G s 0)).hasFDerivAt.comp 0
        ((hGs s).differentiable (by simp) 0).hasFDerivAt).congr_of_eventuallyEq
        (f₁ := id) (.of_forall fun w => (hinv s w).1.symm)
      have h1' := DFunLike.congr_fun (hc.unique (hasFDerivAt_id _)) 1
      simp [h] at h1'
    · have hz : G s r = G s 0 := by rw [horig, ← hHr, h, mul_zero]
      exact hr (by exact_mod_cast
        LeftInverse.injective (g := Gi s) (f := G s) (fun x => (hinv s x).1) hz)
  set b := max (max R R₁) 1 with hb
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfar : ∀ s, H s b = 1 := fun s => mul_left_cancel₀ (ofReal_ne_zero.2 hb0.ne') <| by
    rw [hHr, mul_one, hfix]
    rw [norm_real, Real.norm_of_nonneg hb0.le]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hzero : H 0 = fun _ => 1 := funext fun r => by
    have hid : G 0 = id := funext h0
    simp [H, hid]
  have hone : CobordismLow.winding (H 1) 0 b = 0 := by
    have hH1 : Continuous (H 1) := hHc.comp (continuous_const.prodMk continuous_id)
    have hγ : Continuous fun r => (‖H 1 r‖ : ℂ) * exp (θ r * I) := by fun_prop
    rw [CobordismLow.winding_congr hH1 (hne 1) hγ
      (fun r => by simp [hne 1 r]) fun r hr => ?_, CobordismLow.winding_polar hH1.norm
      (fun r => norm_pos_iff.2 (hne 1 r)) hθ fun _ => rfl,
      hθR b ((le_max_right _ _).trans (le_max_left _ _)), hθ0, sub_self, zero_div]
    rw [uIcc_of_le hb0.le] at hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · have hGΨ : G 1 = Ψ := funext h1
      simp [hH0, hGΨ, hΨ1, hθ0]
    · refine mul_left_cancel₀ (ofReal_ne_zero.2 hr0.ne') ?_
      have hn : ‖Ψ r‖ = r * ‖H 1 r‖ := by
        rw [← h1, ← hHr, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      rw [hHr, h1, hΨθ r hr0, hn]
      push_cast
      ring
  have h := CobordismLow.winding_square (a := 0) (b := b) hHc hne 0 1
  simp only [hH0, hfar, hone, hzero, CobordismLow.winding_const one_ne_zero, add_zero] at h
  exact h

/-- A smooth curve without zeros which starts at one and turns no whole turn up to time one has a
smooth angle which vanishes at both times. -/
theorem exists_angle {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hne : ∀ t, a t ≠ 0) (ha0 : a 0 = 1)
    (hw : CobordismLow.winding a 0 1 = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ φ 1 = 0 ∧
      ∀ t, a t = ‖a t‖ * exp (φ t * I) := by
  let L : ℝ → ℂ := fun t => ∫ s : ℝ in (0 : ℝ)..t, deriv a s / a s
  have hda : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.1 ha).2
  have hq : ContDiff ℝ ∞ fun s => deriv a s / a s := by
    simp only [div_eq_mul_inv]
    exact hda.mul (ha.fun_inv hne)
  have hL : ∀ t, HasDerivAt L (deriv a t / a t) t := fun t =>
    hq.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hLs : ContDiff ℝ ∞ L := contDiff_infty_iff_deriv.2
    ⟨fun t => (hL t).differentiableAt, (funext fun t => (hL t).deriv) ▸ hq⟩
  have hd : ∀ t, HasDerivAt (fun t => a t * exp (-L t)) 0 t := fun t => by
    have h := (ha.differentiable (by simp) t).hasDerivAt.mul (hL t).neg.cexp
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [hne t]
    ring
  have hexp : ∀ t, exp (L t) = a t := fun t => by
    have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    simp only [L, intervalIntegral.integral_same, neg_zero, exp_zero, ha0, mul_one] at h
    rw [exp_neg, mul_inv_eq_one₀ (exp_ne_zero _)] at h
    exact h.symm
  rw [CobordismLow.winding_eq_of_lift hLs.continuous hexp, div_eq_zero_iff,
    or_iff_left (by positivity)] at hw
  have hL0 : L 0 = 0 := intervalIntegral.integral_same
  refine ⟨fun t => (L t).im, Complex.imCLM.contDiff.comp hLs, by simp [hL0],
    by simpa [hL0] using hw, fun t => ?_⟩
  conv_lhs => rw [← hexp t, ← re_add_im (L t), exp_add, ← ofReal_exp]
  rw [← hexp t, norm_exp]

/-- **An isotopy which fixes the origin may be made to have the identity as differential there**,
when its end turns no positive ray. -/
theorem exists_isotopy_fderiv_eq_id (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2)
    (hGi : ContDiff ℝ ∞ fun p : ℝ × ℂ => Gi p.1 p.2)
    (hinv : ∀ s z, Gi s (G s z) = z ∧ G s (Gi s z) = z)
    (hfix : ∀ s z, R ≤ ‖z‖ → G s z = z) (h0 : ∀ z, G 0 z = z) (h1 : ∀ z, G 1 z = Ψ z)
    (horig : ∀ s, G s 0 = 0) {θ : ℝ → ℝ} (hθ : Continuous θ) (hθ0 : θ 0 = 0) {R₁ : ℝ}
    (hθR : ∀ r, R₁ ≤ r → θ r = 0)
    (hΨθ : ∀ r : ℝ, 0 < r → Ψ r = ‖Ψ r‖ * exp (θ r * I))
    (hΨ1 : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ ℂ) :
    ∃ (F Fi : ℝ → ℂ → ℂ) (R' : ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Fi p.1 p.2) ∧
      (∀ s z, Fi s (F s z) = z ∧ F s (Fi s z) = z) ∧ (∀ s z, R' ≤ ‖z‖ → F s z = z) ∧
      (∀ z, F 0 z = z) ∧ (∀ z, F 1 z = Ψ z) ∧ (∀ s, F s 0 = 0) ∧
      ∀ s, fderiv ℝ (F s) 0 = ContinuousLinearMap.id ℝ ℂ := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hGs : ∀ s, Differentiable ℝ (G s) := fun s =>
    (hG.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp)
  have hGis : ∀ s, Differentiable ℝ (Gi s) := fun s =>
    (hGi.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp)
  let A : ℝ → ℂ →L[ℝ] ℂ := fun t => fderiv ℝ (G t) 0
  have hA : ContDiff ℝ ∞ A :=
    ContDiff.fderiv (f := G) (g := fun _ => (0 : ℂ)) hG contDiff_const le_rfl
  have hinj : ∀ t, Injective (A t) := fun t => by
    have h := ((hGis t (G t 0)).hasFDerivAt.comp 0 (hGs t 0).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (.of_forall fun w => (hinv t w).1.symm)
    exact fun v v' e => by
      simpa [ContinuousLinearMap.comp_apply, A, e] using
        (DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v).symm.trans
          ((congrArg (fderiv ℝ (Gi t) (G t 0)) e).trans
            (DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v'))
  have hA0 : A 0 = ContinuousLinearMap.id ℝ ℂ := by
    simp only [A, show G 0 = id from funext h0, fderiv_id]
  have hA1 : A 1 = ContinuousLinearMap.id ℝ ℂ := by
    simp only [A, show G 1 = Ψ from funext h1, hΨ1]
  have ha : ContDiff ℝ ∞ fun t => A t 1 := hA.clm_apply contDiff_const
  obtain ⟨φ, hφ, hφ0, hφ1, hφa⟩ := exists_angle ha
    (fun t e => one_ne_zero (hinj t (e.trans (map_zero _).symm))) (by simp [hA0])
    (winding_fderiv_eq_zero hG hinv hGis hfix h0 h1 horig hθ hθ0 hθR hΨθ (by simp [hΨ1]))
  -- the differential is a rotation after an upper triangular map
  let x : ℝ → ℝ := fun t => ‖A t 1‖
  let β : ℝ → ℂ := fun t => exp (-(φ t * I)) * A t I
  have hx : ContDiff ℝ ∞ x := ha.norm ℝ fun t e => one_ne_zero (hinj t (e.trans (map_zero _).symm))
  have hβ : ContDiff ℝ ∞ β :=
    ((ofRealCLM.contDiff.comp hφ).mul contDiff_const).neg.cexp.mul (hA.clm_apply contDiff_const)
  have hpos : ∀ t, 0 < x t ∧ 0 < (β t).im := fun t => by
    have hx0 : 0 < x t := norm_pos_iff.2 fun e =>
      one_ne_zero (hinj t (e.trans (map_zero _).symm))
    refine ⟨hx0, pos_of_mul_pos_right ?_ hx0.le⟩
    have h := im_conj_mul_pos hA.continuous hinj hA0 t
    rw [hφa t, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg,
      mul_assoc, im_ofReal_mul] at h
    exact h
  let y : ℝ → ℝ := fun t => (β t).im
  let q : ℝ → ℝ := fun t => (β t).re / (β t).im
  have hy : ContDiff ℝ ∞ y := imCLM.contDiff.comp hβ
  have hq : ContDiff ℝ ∞ q := (reCLM.contDiff.comp hβ).div hy fun t => (hpos t).2.ne'
  obtain ⟨t₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one)
    ((hx.continuous.min hy.continuous).min (continuous_const (y := (1 : ℝ)))).continuousOn
  set μ := min (min (x t₀) (y t₀)) 1 with hμ
  have hμ0 : 0 < μ := lt_min (lt_min (hpos t₀).1 (hpos t₀).2) one_pos
  have hμle : ∀ s, μ ≤ x (σ s) ∧ μ ≤ y (σ s) ∧ μ ≤ 1 := fun s => by
    have h : μ ≤ min (min (x (σ s)) (y (σ s))) 1 := hmin (hσI s)
    simpa [and_assoc] using h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (((hx.continuous.sub (continuous_const (y := (1 : ℝ)))).abs.add
      (hy.continuous.sub (continuous_const (y := (1 : ℝ)))).abs).add hq.continuous.abs).continuousOn
  have hM' : ∀ s, |x (σ s) - 1| + |y (σ s) - 1| + |q (σ s)| ≤ M := fun s =>
    (Real.le_norm_self _).trans (hM _ (hσI s))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨η, hη, hηM⟩ : ∃ η : ℝ, 0 < η ∧ M * η < μ := by
    refine ⟨μ / (M + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0, hχn, hχd⟩ := exists_radialCutoff hη
  -- the two shears
  let uV : ℝ → ℂ → ℝ := fun s z => (y (σ s) - 1) * (χ z * z.im)
  let uH : ℝ → ℂ → ℝ := fun s z => ((x (σ s) - 1) * z.re + q (σ s) * z.im) * χ z
  have hσ1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 := hσ.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  have hχ2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => χ p.2 := hχ.comp contDiff_snd
  have huV : ContDiff ℝ ∞ fun p : ℝ × ℂ => uV p.1 p.2 :=
    ((hy.comp hσ1).sub contDiff_const).mul (hχ2.mul him)
  have huH : ContDiff ℝ ∞ fun p : ℝ × ℂ => uH p.1 p.2 :=
    ((((hx.comp hσ1).sub contDiff_const).mul hre).add ((hq.comp hσ1).mul him)).mul hχ2
  have hnear : ∀ z : ℂ, χ z * |z.re| ≤ 1 ∧ χ z * |z.im| ≤ 1 := fun z => by
    rcases le_or_gt 1 ‖z‖ with h | h
    · simp [hχ0 z h]
    · have := hχ01 z
      constructor <;> nlinarith [abs_re_le_norm z, abs_im_le_norm z, abs_nonneg z.re,
        abs_nonneg z.im]
  have hBV : ∀ s z, |uV s z| ≤ M := fun s z => by
    simp only [uV, abs_mul, abs_of_nonneg (hχ01 z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hnear z).2).trans
      (by linarith [hM' s, abs_nonneg (x (σ s) - 1), abs_nonneg (q (σ s))])
  have hBH : ∀ s z, |uH s z| ≤ M := fun s z => by
    have h1 := abs_add_le ((x (σ s) - 1) * z.re) (q (σ s) * z.im)
    have h2 := (hnear z).1
    have h3 := (hnear z).2
    have h4 := (hχ01 z).1
    have h5 := hM' s
    simp only [uH, abs_mul, abs_of_nonneg h4] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (x (σ s) - 1)),
      mul_le_mul_of_nonneg_left h3 (abs_nonneg (q (σ s))), mul_le_mul_of_nonneg_right h1 h4,
      abs_nonneg (y (σ s) - 1)]
  have hχdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hdV : ∀ s z, -1 < lineDeriv ℝ (uV s) z I := fun s z => by
    have h : HasFDerivAt (uV s) ((y (σ s) - 1) • (χ z • imCLM + z.im • fderiv ℝ χ z)) z :=
      ((hχdiff z).hasFDerivAt.mul imCLM.hasFDerivAt).const_mul _
    rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, imCLM_apply, I_im, smul_eq_mul, mul_one]
    have h1 : |(y (σ s) - 1) * (z.im * fderiv ℝ χ z I)| ≤ M * η := by
      rw [abs_mul]
      exact mul_le_mul (by linarith [hM' s, abs_nonneg (x (σ s) - 1), abs_nonneg (q (σ s))])
        (hχd z).2.2 (abs_nonneg _) hM0
    rcases abs_le.1 h1 with ⟨h1, -⟩
    have h2 := hχ01 z
    have h3 := hμle s
    nlinarith
  have hdH : ∀ s z, -1 < lineDeriv ℝ (uH s) z 1 := fun s z => by
    have h : HasFDerivAt (uH s) (((x (σ s) - 1) * z.re + q (σ s) * z.im) • fderiv ℝ χ z +
        χ z • ((x (σ s) - 1) • reCLM + q (σ s) • imCLM)) z :=
      ((reCLM.hasFDerivAt.const_mul _).add (imCLM.hasFDerivAt.const_mul _)).mul
        (hχdiff z).hasFDerivAt
    rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, imCLM_apply, reCLM_apply, one_re, one_im,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    have h1 : |(x (σ s) - 1) * (z.re * fderiv ℝ χ z 1) +
        q (σ s) * (z.im * fderiv ℝ χ z 1)| ≤ M * η := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (x (σ s) - 1), abs_mul (q (σ s))]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hχd z).1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hχd z).2.1 (abs_nonneg _))) ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by linarith [hM' s, abs_nonneg (y (σ s) - 1)]) hη.le
    rcases abs_le.1 h1 with ⟨h1, -⟩
    have h2 := hχ01 z
    have h3 := hμle s
    nlinarith
  obtain ⟨vi, hvi, hvl, hvr⟩ := BordismPresentation.PlaneSmale.exists_shearInverse huV hBV hdV
  obtain ⟨wi, hwi, hwl, hwr⟩ := BordismPresentation.PlaneSmale.exists_shearInverse huH hBH hdH
  -- the rotation
  let ρ : ℝ → ℝ → ℂ → ℂ := fun e s z => exp ((e * χ z * φ (σ s) : ℝ) * I) * z
  have hρ : ∀ e, ContDiff ℝ ∞ fun p : ℝ × ℂ => ρ e p.1 p.2 := fun e =>
    (((ofRealCLM.contDiff.comp ((contDiff_const.mul hχ2).mul (hφ.comp hσ1))).mul
      contDiff_const).cexp).mul contDiff_snd
  have hρinv : ∀ e s z, ρ (-e) s (ρ e s z) = z := fun e s z => by
    have hn : χ (ρ e s z) = χ z := hχn _ _ (by simp [ρ, norm_exp])
    simp only [ρ] at hn ⊢
    rw [hn, ← mul_assoc, ← exp_add]
    simp
  let L : ℝ → ℂ → ℂ := fun s z =>
    ρ 1 s ((z + uV s z • I) + uH s (z + uV s z • I) • 1)
  let Li : ℝ → ℂ → ℂ := fun s z => vi s (wi s (ρ (-1) s z))
  have hL : ContDiff ℝ ∞ fun p : ℝ × ℂ => L p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 + uV p.1 p.2 • I :=
      contDiff_snd.add (huV.smul contDiff_const)
    exact (hρ 1).comp (contDiff_fst.prodMk
      (h1.add ((huH.comp (contDiff_fst.prodMk h1)).smul contDiff_const)))
  have hLi : ContDiff ℝ ∞ fun p : ℝ × ℂ => Li p.1 p.2 :=
    hvi.comp (contDiff_fst.prodMk (hwi.comp (contDiff_fst.prodMk (hρ (-1)))))
  have hLl : ∀ s z, Li s (L s z) = z := fun s z => by
    simp only [Li, L]
    rw [hρinv, hwl, hvl]
  have hLr : ∀ s z, L s (Li s z) = z := fun s z => by
    simp only [Li, L]
    rw [hvr, hwr]
    simpa using hρinv (-1) s z
  have hLfar : ∀ s z, 1 ≤ ‖z‖ → L s z = z := fun s z hz => by simp [L, uV, uH, ρ, hχ0 z hz]
  have hLid : ∀ s, x (σ s) = 1 → y (σ s) = 1 → q (σ s) = 0 → φ (σ s) = 0 → ∀ z, L s z = z :=
    fun s hx hy hq hφ z => by simp [L, uV, uH, ρ, hx, hy, hq, hφ]
  have hLlin : ∀ s, L s =ᶠ[𝓝 0] A (σ s) := fun s => by
    have hV : ContinuousAt (fun z => z + uV s z • I) 0 :=
      (contDiff_id.add ((huV.comp ((contDiff_const (c := s)).prodMk
        contDiff_id)).smul contDiff_const)).continuous.continuousAt
    have hV0 : (0 : ℂ) + uV s 0 • I = 0 := by simp [uV]
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), χ (z + uV s z • I) = 1 :=
      hV.eventually (p := fun w => χ w = 1) (by dsimp only; rw [hV0]; exact hχ1)
    have h3 : ContinuousAt (fun z => (z + uV s z • I) + uH s (z + uV s z • I) • (1 : ℂ)) 0 := by
      have h : ContDiff ℝ ∞ fun z => z + uV s z • I :=
        contDiff_id.add ((huV.comp ((contDiff_const (c := s)).prodMk
          contDiff_id)).smul contDiff_const)
      exact (h.add ((huH.comp ((contDiff_const (c := s)).prodMk h)).smul
        contDiff_const)).continuous.continuousAt
    have h4 : ∀ᶠ z in 𝓝 (0 : ℂ),
        χ ((z + uV s z • I) + uH s (z + uV s z • I) • (1 : ℂ)) = 1 :=
      h3.eventually (p := fun w => χ w = 1) (by simpa [uV, uH] using hχ1)
    filter_upwards [hχ1, h2, h4] with z hz hz2 hz4
    have hz' : z = z.re • (1 : ℂ) + z.im • I := by simp [re_add_im]
    conv_rhs => rw [hz', map_add, map_smul, map_smul]
    simp only [L, ρ, hz4, one_mul]
    simp only [uH, hz2]
    simp only [uV, hz, mul_one, one_mul, real_smul]
    rw [hφa (σ s), show A (σ s) I = exp (φ (σ s) * I) * β (σ s) by
      rw [← mul_assoc, ← exp_add]; simp]
    have hy0 := (hpos (σ s)).2.ne'
    have hqy : q (σ s) * y (σ s) = (β (σ s)).re := div_mul_cancel₀ _ hy0
    have hβ' : β (σ s) = (β (σ s)).re + (β (σ s)).im * I := (re_add_im _).symm
    rw [hβ', ← hqy]
    simp [x, y]
    linear_combination (-exp (φ (σ s) * I)) * re_add_im z
  refine ⟨fun s z => Li s (G (σ s) z), fun s z => Gi (σ s) (L s z), max R 1,
    hLi.comp (contDiff_fst.prodMk (hG.comp (hσ1.prodMk contDiff_snd))),
    hGi.comp (hσ1.prodMk hL), fun s z => ⟨?_, ?_⟩, fun s z hz => ?_, fun z => ?_, fun z => ?_,
    fun s => ?_, fun s => ?_⟩ <;> dsimp only
  · rw [hLr, (hinv _ _).1]
  · rw [(hinv _ _).2, hLl]
  · rw [hfix _ _ ((le_max_left _ _).trans hz)]
    conv_lhs => rw [← hLfar s z ((le_max_right _ _).trans hz), hLl]
  · have hs : σ 0 = 0 := Real.smoothTransition.zero
    rw [hs, h0]
    conv_lhs => rw [← hLid 0 (by simp [x, hs, hA0]) (by simp [y, β, hs, hA0, hφ0])
      (by simp [q, β, hs, hA0, hφ0]) (by simp [hs, hφ0]) z, hLl]
  · have hs : σ 1 = 1 := Real.smoothTransition.one
    rw [hs, h1]
    conv_lhs => rw [← hLid 1 (by simp [x, hs, hA1]) (by simp [y, β, hs, hA1, hφ1])
      (by simp [q, β, hs, hA1, hφ1]) (by simp [hs, hφ1]) (Ψ z), hLl]
  · conv_lhs => rw [horig, ← show L s 0 = 0 by simp [L, uV, uH, ρ], hLl]
  · have hF : DifferentiableAt ℝ (fun z => Li s (G (σ s) z)) 0 :=
      ((hLi.comp ((contDiff_const (c := s)).prodMk (hG.comp
        ((contDiff_const (c := σ s)).prodMk contDiff_id)))).differentiable (by simp)) 0
    have hF0 : Li s (G (σ s) 0) = 0 := by
      conv_lhs => rw [horig, ← show L s 0 = 0 by simp [L, uV, uH, ρ], hLl]
    have hd : HasFDerivAt (L s) (A (σ s)) (Li s (G (σ s) 0)) := by
      rw [hF0]
      exact (A (σ s)).hasFDerivAt.congr_of_eventuallyEq (hLlin s)
    have h := (hd.comp 0 hF.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := G (σ s)) (.of_forall fun z => (hLr s _).symm)
    have he := h.unique (hGs (σ s) 0).hasFDerivAt
    exact ContinuousLinearMap.ext fun v => hinj (σ s) (DFunLike.congr_fun he v)

/-- **An isotopy with the identity as differential at the origin may be made to fix a disc about
it**, when its end does. -/
theorem exists_isotopy_fixing_ball (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2)
    (hGi : ContDiff ℝ ∞ fun p : ℝ × ℂ => Gi p.1 p.2)
    (hinv : ∀ s z, Gi s (G s z) = z ∧ G s (Gi s z) = z)
    (hfix : ∀ s z, R ≤ ‖z‖ → G s z = z) (h0 : ∀ z, G 0 z = z) (h1 : ∀ z, G 1 z = Ψ z)
    (horig : ∀ s, G s 0 = 0) (hd1 : ∀ s, fderiv ℝ (G s) 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΨ : ∀ᶠ z in 𝓝 0, Ψ z = z) :
    ∃ (F Fi : ℝ → ℂ → ℂ) (R' η : ℝ), 0 < η ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Fi p.1 p.2) ∧
      (∀ s z, Fi s (F s z) = z ∧ F s (Fi s z) = z) ∧ (∀ s z, R' ≤ ‖z‖ → F s z = z) ∧
      (∀ z, F 0 z = z) ∧ (∀ z, F 1 z = Ψ z) ∧ ∀ s z, ‖z‖ ≤ η → F s z = z := by
  obtain ⟨b, B, hB0, hb, hb01, hb1, hb0, hB⟩ := exists_bump
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℂ → ℂ, D = fun t z => G t z - z := ⟨_, rfl⟩
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℂ => D p.1 p.2 := hDdef ▸ hG.sub contDiff_snd
  have hDd : Continuous fun p : ℂ × ℝ => fderiv ℝ (D p.2) p.1 := by
    have h : ContDiff ℝ 1 fun p : ℝ × ℂ => fderiv ℝ (D p.1) p.2 :=
      ContDiff.fderiv (f := fun p : ℝ × ℂ => D p.1)
        (hD.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
        (WithTop.coe_le_coe.2 le_top)
    exact h.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hD0 : ∀ t, fderiv ℝ (D t) 0 = 0 := fun t => by
    have hd : DifferentiableAt ℝ (G t) 0 :=
      (hG.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp) 0
    rw [hDdef]
    show fderiv ℝ (fun z => G t z - z) 0 = 0
    rw [fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id, hd1, sub_self]
  set ε := 1 / (2 * (1 + 2 * B)) with hε
  have hε0 : 0 < ε := by positivity
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (D t) z‖ < ε :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z t => ‖fderiv ℝ (D t) z‖ < ε) fun t _ =>
        hDd.norm.continuousAt.eventually (p := fun r : ℝ => r < ε)
          (gt_mem_nhds (by simpa [hD0] using hε0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hΨ)
  obtain ⟨k, hk, hkr⟩ : ∃ k : ℝ, 0 < k ∧ 2 / k < r :=
    ⟨4 / r, by positivity, by field_simp; linarith⟩
  let u : ℝ → ℂ → ℂ := fun s z => b (k • z) • D (σ s) z
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => u p.1 p.2 :=
    (hb.comp (contDiff_snd.const_smul k)).smul
      (hD.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd))
  have hzero : ∀ s z, 2 / k ≤ ‖z‖ → u s z = 0 := fun s z hz => by
    have h : 2 ≤ ‖k • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hk.le]
      rwa [div_le_iff₀' hk] at hz
    simp only [u, hb0 _ h, zero_smul]
  have hud : ∀ s z, ‖fderiv ℝ (u s) z‖ ≤ 1 / 2 := fun s z => by
    rcases lt_or_ge (2 / k) ‖z‖ with hz | hz
    · have h : u s =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz] with w hw
          using hzero s w hw.le
      rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
    · have hsm : Differentiable ℝ (D (σ s)) :=
        (hD.comp ((contDiff_const (c := σ s)).prodMk contDiff_id)).differentiable (by simp)
      have hcl : ∀ w ∈ closedBall (0 : ℂ) (2 / k), ‖fderiv ℝ (D (σ s)) w‖ ≤ ε := fun w hw =>
        ((hball (lt_of_le_of_lt (mem_closedBall.1 hw) hkr)).1 _ (hσI s)).le
      have hDz : ‖D (σ s) z‖ ≤ ε * (2 / k) := by
        have h := (convex_closedBall (0 : ℂ) (2 / k)).norm_image_sub_le_of_norm_fderiv_le
          (fun w _ => hsm w) hcl (mem_closedBall_self (by positivity))
          (mem_closedBall_zero_iff.2 hz)
        simp only [hDdef, horig, sub_zero] at h ⊢
        exact h.trans (mul_le_mul_of_nonneg_left hz hε0.le)
      have hd : HasFDerivAt (fun z => b (k • z)) (k • fderiv ℝ b (k • z)) z := by
        have h := (hb.differentiable (by simp) (k • z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul k)
        exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
      rw [show u s = (fun z => b (k • z)) • D (σ s) from rfl,
        (hd.smul (hsm z).hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg hk.le, Real.norm_of_nonneg (hb01 _).1]
      have h1 : b (k • z) * ‖fderiv ℝ (D (σ s)) z‖ ≤ ε :=
        (mul_le_of_le_one_left (norm_nonneg _) (hb01 _).2).trans
          (hcl z (mem_closedBall_zero_iff.2 hz))
      have h2 : k * ‖fderiv ℝ b (k • z)‖ * ‖D (σ s) z‖ ≤ k * B * (ε * (2 / k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hk.le) hDz (norm_nonneg _) (by positivity)
      have h3 : k * B * (ε * (2 / k)) + ε = 1 / 2 := by rw [hε]; field_simp; ring
      linarith
  obtain ⟨ψ, hψ, hl, hr', hψfix⟩ := exists_displacement_inverse hu hud
  refine ⟨fun s z => ψ s (G (σ s) z), fun s z => Gi (σ s) (z + u s z), max R (2 / k), 1 / k,
    by positivity,
    hψ.comp (contDiff_fst.prodMk (hG.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd))),
    hGi.comp ((hσ.comp contDiff_fst).prodMk (contDiff_snd.add hu)), fun s z => ⟨?_, ?_⟩,
    fun s z hz => ?_, fun z => ?_, fun z => ?_, fun s z hz => ?_⟩ <;> dsimp only
  · rw [hr', (hinv _ _).1]
  · rw [(hinv _ _).2, hl]
  · rw [hfix _ _ ((le_max_left _ _).trans hz)]
    exact hψfix s z (hzero s z ((le_max_right _ _).trans hz))
  · have hs : σ 0 = 0 := Real.smoothTransition.zero
    rw [hs, h0]
    exact hψfix 0 z (by simp [u, hs, hDdef, h0])
  · have hs : σ 1 = 1 := Real.smoothTransition.one
    rw [hs, h1]
    refine hψfix 1 _ ?_
    rcases le_or_gt (2 / k) ‖Ψ z‖ with h | h
    · exact hzero 1 _ h
    · have hΨz : Ψ (Ψ z) = Ψ z := (hball (by simpa using lt_of_lt_of_le h hkr.le)).2
      simp [u, hs, hDdef, h1, hΨz]
  · have hb' : b (k • z) = 1 := hb1 _ (by
      rw [norm_smul, Real.norm_of_nonneg hk.le]
      rwa [le_div_iff₀' hk] at hz)
    have h : z + u s z = G (σ s) z := by
      simp only [u, hb', one_smul, hDdef, add_sub_cancel]
    rw [← h, hl]

end FarTopology.ConformalBlocks

end
