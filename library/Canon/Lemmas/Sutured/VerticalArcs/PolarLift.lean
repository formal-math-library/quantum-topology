/-
A motion of the plane that fixes the origin is lifted to the cylinder of directions.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Sutured.VerticalArcs.StripMotion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Blowing up a fixed point of a motion

In the coordinates angle and signed radius, a smooth family of diffeomorphisms of the plane with
compact support that fixes the origin becomes, by Hadamard's lemma, a smooth periodic family of
diffeomorphisms of the plane that keeps the axis.  With the radius read on the heights between
`-3` and `1`, the origin on the edge `-1` and infinity on the edge `1`, it is a strip motion.

## Main definitions

* `Sutured.polarPoint`, `Sutured.toRadius`

## Main results

* `Sutured.exists_stripMotion_polar`
-/

open Complex Set Filter Function MeasureTheory
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured

/-- The point with angle `z.re` and signed radius `z.im`. -/
def polarPoint (z : ℂ) : ℂ := (z.im : ℂ) * exp (z.re * I)

/-- The height read as a signed radius: `-1` goes to zero and `1` to infinity. -/
def toRadius (z : ℂ) : ℂ := z.re + Real.tan (π / 4 * (z.im + 1)) * I

/-- The polar point is smooth. -/
theorem contDiff_polarPoint : ContDiff ℝ ∞ polarPoint :=
  (ofRealCLM.contDiff.comp imCLM.contDiff).mul
    (((ofRealCLM.contDiff.comp reCLM.contDiff).mul contDiff_const).cexp)

/-- The change to the radius keeps the angle. -/
theorem re_toRadius (z : ℂ) : (toRadius z).re = z.re := by
  simp only [toRadius, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
    sub_zero, add_zero]

/-- The radius of a height. -/
theorem im_toRadius (z : ℂ) : (toRadius z).im = Real.tan (π / 4 * (z.im + 1)) := by
  simp only [toRadius, add_im, ofReal_im, mul_im, I_im, I_re, ofReal_re, mul_one, mul_zero,
    zero_add, add_zero]

/-- The change to the radius commutes with turns. -/
theorem toRadius_add_turn (z : ℂ) : toRadius (z + (2 * π : ℝ)) = toRadius z + (2 * π : ℝ) := by
  refine Complex.ext ?_ ?_
  · simp only [re_toRadius, add_re, ofReal_re]
  · simp only [im_toRadius, add_im, ofReal_im, add_zero]

/-- The modulus of a polar point. -/
theorem norm_polarPoint (z : ℂ) : ‖polarPoint z‖ = |z.im| := by
  simp [polarPoint, norm_exp_ofReal_mul_I]

/-- The lift to angle and signed radius. -/
private theorem exists_polarLift {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily univ Θ)
    (h00 : ∀ τ, Θ τ 0 = 0) :
    ∃ (L : ℝ → ℂ → ℂ) (R : ℝ), ContDiff ℝ ∞ (uncurry L) ∧ (∀ z, L 0 z = z) ∧
      (∀ τ z, L τ (z + (2 * π : ℝ)) = L τ z + (2 * π : ℝ)) ∧
      (∀ τ z, R ≤ |z.im| → L τ z = z) ∧ (∀ τ z, (L τ z).im = 0 ↔ z.im = 0) ∧
      ∀ τ z, polarPoint (L τ z) = Θ τ (polarPoint z) := by
  obtain ⟨hΘs, hΘ0, -, C, hC, -, hfix⟩ := id hΘ
  -- the quotient of the image by the radius
  set ψ : ℝ × ℂ → ℝ → ℂ := fun q s =>
    fderiv ℝ (Θ q.1) (s • polarPoint q.2) (exp (q.2.re * I)) with hψ_def
  have hψ : ContDiff ℝ ∞ (uncurry ψ) := by
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℂ) × ℝ => fderiv ℝ (Θ q.1.1) (q.2 • polarPoint q.1.2) :=
      (hΘs.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)).fderiv
        (contDiff_snd.smul (contDiff_polarPoint.comp (contDiff_snd.comp contDiff_fst))) (by simp)
    exact h1.clm_apply (((ofRealCLM.contDiff.comp (reCLM.contDiff.comp
      (contDiff_snd.comp contDiff_fst))).mul contDiff_const).cexp)
  set N : ℝ × ℂ → ℂ := fun q => ∫ s in (0 : ℝ)..1, ψ q s with hN_def
  have hN : ContDiff ℝ ∞ N := contDiff_intervalIntegral_of_contDiff hψ
  have hsmul : ∀ τ z, (z.im : ℂ) * N (τ, z) = Θ τ (polarPoint z) := fun τ z => by
    have h := Hadamard.meanFDeriv_apply (hΘ.contDiff τ) (polarPoint z)
    have hc : Continuous fun s : ℝ => fderiv ℝ (Θ τ) (s • polarPoint z) :=
      ((hΘ.contDiff τ).fderiv_right (m := ∞) (by simp)).continuous.comp
        (continuous_id.smul continuous_const)
    rw [h00, sub_zero, Hadamard.meanFDeriv,
      ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)] at h
    rw [← h, hN_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hψ_def]
    rw [show polarPoint z = z.im • exp (z.re * I) by simp [polarPoint], map_smul]
    simp only [real_smul]
  have hN0 : ∀ τ z, N (τ, z) ≠ 0 := fun τ z => by
    rcases eq_or_ne z.im 0 with h | h
    · have hval : N (τ, z) = fderiv ℝ (Θ τ) 0 (exp (z.re * I)) := by
        simp [hN_def, hψ_def, polarPoint, h]
      rw [hval]
      exact fun h0 => exp_ne_zero _ ((hΘ.bijective_fderiv τ 0).1 (h0.trans (map_zero _).symm))
    · intro h0
      have := hsmul τ z
      rw [h0, mul_zero] at this
      have h1 : polarPoint z = 0 := (hΘ.bijective τ).1 (this.symm.trans (h00 τ).symm)
      rw [← norm_eq_zero, norm_polarPoint, abs_eq_zero] at h1
      exact h h1
  have hNzero : ∀ z, N (0, z) = exp (z.re * I) := fun z => by
    have hid : Θ 0 = id := funext hΘ0
    simp [hN_def, hψ_def, hid]
  have hNper : ∀ τ z, N (τ, z + (2 * π : ℝ)) = N (τ, z) := fun τ z => by
    have he : exp ((z + (2 * π : ℝ)).re * I) = exp (z.re * I) := by
      rw [add_re, ofReal_re, ofReal_add, add_mul, exp_add,
        show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I, mul_one]
    have hp : polarPoint (z + (2 * π : ℝ)) = polarPoint z := by
      simp only [polarPoint, he, add_im, ofReal_im, add_zero]
    simp only [hN_def, hψ_def, he, hp]
  -- its logarithm, continued from the time zero
  set D : ℝ × ℂ → ℂ := fun q => fderiv ℝ N q (1, 0) with hD_def
  have hD : ContDiff ℝ ∞ D := (hN.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hNd : ∀ u z, HasDerivAt (fun u => N (u, z)) (D (u, z)) u := fun u z => by
    have h : HasFDerivAt N (fderiv ℝ N (u, z)) (u, z) :=
      (hN.differentiable (by simp) (u, z)).hasFDerivAt
    exact h.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u z))
  set χ : (ℝ × ℂ) → ℝ → ℂ := fun q s => q.1 • (D (s * q.1, q.2) / N (s * q.1, q.2)) with hχ_def
  have hχ : ContDiff ℝ ∞ (uncurry χ) := by
    have hq : ContDiff ℝ ∞ fun q : (ℝ × ℂ) × ℝ => (q.2 * q.1.1, q.1.2) :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
    exact (contDiff_fst.comp contDiff_fst).smul
      ((hD.comp hq).mul ((hN.comp hq).inv fun q => hN0 _ _))
  set Lg : ℝ × ℂ → ℂ := fun q => q.2.re * I + ∫ s in (0 : ℝ)..1, χ q s with hLg_def
  have hLg : ContDiff ℝ ∞ Lg := ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).mul
    contDiff_const).add (contDiff_intervalIntegral_of_contDiff hχ)
  have hLgd : ∀ u z, HasDerivAt (fun u => Lg (u, z)) (D (u, z) / N (u, z)) u := fun u z => by
    have hc : Continuous fun r => D (r, z) / N (r, z) :=
      (hD.continuous.comp (continuous_id.prodMk continuous_const)).div
        (hN.continuous.comp (continuous_id.prodMk continuous_const)) fun r => hN0 r z
    have e : (fun u => Lg (u, z)) =
        fun u : ℝ => (z.re : ℂ) * I + ∫ r in (0 : ℝ)..u, D (r, z) / N (r, z) := by
      funext v
      have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (fun r => D (r, z) / N (r, z)) v
      rw [zero_mul, one_mul] at h
      simp only [hLg_def, hχ_def, intervalIntegral.integral_smul, h]
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hexp : ∀ τ z, N (τ, z) = exp (Lg (τ, z)) := fun τ z => by
    have hk : ∀ u, HasDerivAt (fun u => N (u, z) * exp (-Lg (u, z))) 0 u := fun u => by
      refine ((hNd u z).mul (hLgd u z).neg.cexp).congr_deriv ?_
      have := hN0 u z
      field_simp
      ring
    have h := is_const_of_deriv_eq_zero (fun u => (hk u).differentiableAt)
      (fun u => (hk u).deriv) τ 0
    simp only [hLg_def, hχ_def, hNzero, zero_smul, intervalIntegral.integral_zero, add_zero] at h
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    rw [← mul_one (exp (Lg (τ, z))), ← h, mul_left_comm, ← exp_add]
    simp [hLg_def, hχ_def]
  have hDper : ∀ τ z, D (τ, z + (2 * π : ℝ)) = D (τ, z) := fun τ z => by
    have h := hNd τ (z + (2 * π : ℝ))
    simp only [hNper] at h
    exact h.unique (hNd τ z)
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn continuousOn_id
  have hfar : ∀ τ z, max R 0 + 1 ≤ |z.im| → N (τ, z) = exp (z.re * I) := fun τ z hz => by
    have him : (z.im : ℂ) ≠ 0 := by
      intro h
      rw [ofReal_eq_zero.1 h, abs_zero] at hz
      linarith [le_max_right R 0]
    refine mul_left_cancel₀ him ((hsmul τ z).trans (hfix τ _ fun h => ?_))
    have := hR _ h
    rw [id_eq, norm_polarPoint] at this
    linarith [le_max_left R 0]
  refine ⟨fun τ z => (Lg (τ, z)).im + (z.im * Real.exp (Lg (τ, z)).re : ℝ) * I, max R 0 + 1,
    ?_, fun z => ?_, fun τ z => ?_, fun τ z hz => ?_, fun τ z => ?_, fun τ z => ?_⟩
  · exact (ofRealCLM.contDiff.comp (imCLM.contDiff.comp hLg)).add ((ofRealCLM.contDiff.comp
      ((imCLM.contDiff.comp contDiff_snd).mul (reCLM.contDiff.comp hLg).exp)).mul contDiff_const)
  · apply Complex.ext <;> simp [hLg_def, hχ_def]
  · have h : Lg (τ, z + (2 * π : ℝ)) = Lg (τ, z) + (2 * π : ℝ) * I := by
      simp only [hLg_def, hχ_def, hNper, hDper, add_re, ofReal_re]
      rw [ofReal_add]
      ring
    simp only [h]
    apply Complex.ext <;> simp
  · have h1 : ∀ u, D (u, z) = 0 := fun u => (hNd u z).unique (by
      simp only [hfar _ z hz]
      exact hasDerivAt_const u _)
    have h : Lg (τ, z) = z.re * I := by simp [hLg_def, hχ_def, h1]
    apply Complex.ext <;> simp [h]
  · simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, zero_add,
      add_zero]
    exact mul_eq_zero_iff_right (Real.exp_pos _).ne'
  · rw [← hsmul, hexp]
    simp only [polarPoint, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [ofReal_mul, ofReal_exp, mul_assoc, ← exp_add, re_add_im]

/-- A point over which a continuous path stays, with the polar point constant, does not move. -/
private theorem eq_of_polarPoint_const {γ : ℝ → ℂ} (hγ : Continuous γ) {z : ℂ} (hz : z.im ≠ 0)
    (h0 : γ 0 = z) (h : ∀ s, polarPoint (γ s) = polarPoint z) (τ : ℝ) : γ τ = z := by
  have habs : ∀ s, |(γ s).im| = |z.im| := fun s => by
    rw [← norm_polarPoint, ← norm_polarPoint, h]
  have hne : ∀ s, (γ s).im ≠ 0 := fun s h' => hz (abs_eq_zero.1 (by rw [← habs s, h', abs_zero]))
  have him : ∀ s, (γ s).im = z.im := fun s => by
    refine ((abs_eq_abs).1 (habs s)).resolve_right fun hneg => ?_
    obtain ⟨r, hr⟩ : ∃ r, (γ r).im = 0 := by
      rcases hz.lt_or_gt with hlt | hgt
      · exact mem_range_of_exists_le_of_exists_ge (continuous_im.comp hγ)
          ⟨0, by show (γ 0).im ≤ 0; rw [h0]; exact hlt.le⟩
          ⟨s, by show 0 ≤ (γ s).im; rw [hneg]; linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge (continuous_im.comp hγ)
          ⟨s, by show (γ s).im ≤ 0; rw [hneg]; linarith⟩
          ⟨0, by show 0 ≤ (γ 0).im; rw [h0]; exact hgt.le⟩
    exact hne r hr
  have hk : ∀ s, ∃ k : ℤ, (γ s).re - z.re = k * (2 * π) := fun s => by
    have h' := h s
    simp only [polarPoint, him] at h'
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hz) h')
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hconst : (γ τ).re - z.re = 0 := by
    by_contra hne'
    obtain ⟨k, hk'⟩ := hk τ
    have hkne : k ≠ 0 := fun h' => hne' (by rw [hk', h', Int.cast_zero, zero_mul])
    have hc : Continuous fun s => (γ s).re - z.re := (continuous_re.comp hγ).sub continuous_const
    obtain ⟨v, hv1, hv2⟩ : ∃ v : ℝ, v ∈ range (fun s => (γ s).re - z.re) ∧ |v| = π := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · refine ⟨-π, mem_range_of_exists_le_of_exists_ge hc ⟨τ, ?_⟩ ⟨0, ?_⟩,
          by rw [abs_neg, abs_of_pos Real.pi_pos]⟩
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [hk']
          nlinarith [Real.pi_pos]
        · rw [h0, sub_self]
          linarith [Real.pi_pos]
      · refine ⟨π, mem_range_of_exists_le_of_exists_ge hc ⟨0, ?_⟩ ⟨τ, ?_⟩,
          abs_of_pos Real.pi_pos⟩
        · rw [h0, sub_self]
          exact Real.pi_pos.le
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
          rw [hk']
          nlinarith [Real.pi_pos]
    obtain ⟨r, hr⟩ := hv1
    obtain ⟨m, hm⟩ := hk r
    simp only at hr
    rw [hm] at hr
    rw [← hr, abs_mul, abs_of_pos Real.two_pi_pos] at hv2
    have h2 : |(m : ℝ)| = 1 / 2 := by
      rw [eq_div_iff two_ne_zero]
      nlinarith [Real.pi_pos]
    rw [← Int.cast_abs] at h2
    have h3 : ((2 * |m| : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast [Int.cast_abs] at h2 ⊢; linarith
    have : 2 * |m| = 1 := by exact_mod_cast h3
    omega
  exact Complex.ext (sub_eq_zero.1 hconst) (him τ)

/-- Lifts of inverse families are inverse. -/
private theorem comp_polarLift {L L' Θ Θ' : ℝ → ℂ → ℂ} (hL : ContDiff ℝ ∞ (uncurry L))
    (hL' : ContDiff ℝ ∞ (uncurry L')) (h0 : ∀ z, L' 0 (L 0 z) = z)
    (hinv : ∀ τ z, Θ' τ (Θ τ z) = z) (hp : ∀ τ z, polarPoint (L τ z) = Θ τ (polarPoint z))
    (hp' : ∀ τ z, polarPoint (L' τ z) = Θ' τ (polarPoint z)) (τ : ℝ) (z : ℂ) :
    L' τ (L τ z) = z := by
  have hc : Continuous fun q : ℝ × ℂ => L' q.1 (L q.1 q.2) :=
    hL'.continuous.comp (continuous_fst.prodMk hL.continuous)
  have hd : Dense {w : ℂ | w.im ≠ 0} := fun w => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_ne w.im 0 with h | h
    · refine ⟨w + (ε / 2 : ℝ) * I, by simp [h, hε.ne'], ?_⟩
      simp [dist_eq_norm, abs_of_pos hε]
      linarith
    · exact ⟨w, h, by simpa using hε⟩
  refine congrFun (Continuous.ext_on hd (hc.comp (continuous_const.prodMk continuous_id))
    continuous_id fun w hw => ?_) z
  exact eq_of_polarPoint_const (γ := fun s => L' s (L s w))
    (hc.comp (continuous_id.prodMk continuous_const)) hw (h0 w)
    (fun s => by rw [hp', hp, hinv]) τ

/-- **Blowing up.**  A family of diffeomorphisms of the plane with compact support that fixes the
origin is, in angle and radius, a strip motion; heights outside `(-3, 1)` rest. -/
theorem exists_stripMotion_polar {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily univ Θ)
    (h00 : ∀ τ, Θ τ 0 = 0) :
    ∃ G, IsStripMotion G ∧ (∀ τ z, z.im ∈ Ioo (-3 : ℝ) 1 → (G τ z).im ∈ Ioo (-3 : ℝ) 1 ∧
      polarPoint (toRadius (G τ z)) = Θ τ (polarPoint (toRadius z))) := by
  obtain ⟨Θ', hΘ', hi⟩ := hΘ.exists_inverse
  have h00' : ∀ τ, Θ' τ 0 = 0 := fun τ => by
    conv_lhs => rw [← h00 τ]
    exact (hi τ 0).1
  obtain ⟨L, R, hLs, hL0, hLp, hLR, hLe, hLΘ⟩ := exists_polarLift hΘ h00
  obtain ⟨L', R', hLs', hL0', hLp', hLR', hLe', hLΘ'⟩ := exists_polarLift hΘ' h00'
  have hLL : ∀ τ z, L' τ (L τ z) = z := comp_polarLift hLs hLs' (fun z => by rw [hL0, hL0'])
    (fun τ z => (hi τ z).1) hLΘ hLΘ'
  have hLL' : ∀ τ z, L τ (L' τ z) = z := comp_polarLift hLs' hLs (fun z => by rw [hL0', hL0])
    (fun τ z => (hi τ z).2) hLΘ' hLΘ
  -- the radius read back as a height
  set back : ℂ → ℂ := fun w => w.re + (4 / π * Real.arctan w.im - 1 : ℝ) * I with hback
  have hπ : 0 < π := Real.pi_pos
  have hbs : ContDiff ℝ ∞ back := (ofRealCLM.contDiff.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp ((contDiff_const.mul (Real.contDiff_arctan.comp imCLM.contDiff)).sub
      contDiff_const)).mul contDiff_const)
  have hbmem : ∀ w, (back w).im ∈ Ioo (-3 : ℝ) 1 := fun w => by
    have h1 := Real.neg_pi_div_two_lt_arctan w.im
    have h2 := Real.arctan_lt_pi_div_two w.im
    have e : (back w).im = 4 / π * Real.arctan w.im - 1 := by simp [hback]
    rw [e]
    constructor
    · have : -2 < 4 / π * Real.arctan w.im := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hπ]
        linarith
      linarith
    · have : 4 / π * Real.arctan w.im < 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hπ]
        linarith
      linarith
  have harg : ∀ z : ℂ, z.im ∈ Ioo (-3 : ℝ) 1 → π / 4 * (z.im + 1) ∈ Ioo (-(π / 2)) (π / 2) :=
    fun z hz => ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hbt : ∀ z : ℂ, z.im ∈ Ioo (-3 : ℝ) 1 → back (toRadius z) = z := fun z hz => by
    have h := Real.arctan_tan (harg z hz).1 (harg z hz).2
    have e3 : 4 / π * (π / 4 * (z.im + 1)) - 1 = z.im := by
      field_simp
      ring
    simp only [hback, im_toRadius, re_toRadius, h, e3, re_add_im]
  have htb : ∀ w, toRadius (back w) = w := fun w => by
    have e : π / 4 * (4 / π * Real.arctan w.im - 1 + 1) = Real.arctan w.im := by
      field_simp
      ring
    have e' : (back w).im = 4 / π * Real.arctan w.im - 1 := by simp [hback]
    refine Complex.ext ?_ ?_
    · rw [re_toRadius]
      simp [hback]
    · rw [im_toRadius, e', e, Real.tan_arctan]
  -- a family conjugated back
  have key : ∀ (K : ℝ → ℂ → ℂ) (R : ℝ), ContDiff ℝ ∞ (uncurry K) →
      (∀ τ z, R ≤ |z.im| → K τ z = z) →
      ContDiff ℝ ∞ (uncurry fun τ z =>
        if z.im ∈ Ioo (-3 : ℝ) 1 then back (K τ (toRadius z)) else z) := by
    intro K R hK hKR
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q.2.im ∈ Ioo (-3 : ℝ) 1
    · have hcos : Real.cos (π / 4 * (q.2.im + 1)) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo (harg _ hq)).ne'
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => toRadius q.2) q :=
        ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).contDiffAt).add
          ((ofRealCLM.contDiff.contDiffAt.comp q ((Real.contDiffAt_tan.2 hcos).comp q
            (contDiffAt_const.mul ((imCLM.contDiff.comp contDiff_snd).contDiffAt.add
              contDiffAt_const)))).mul contDiffAt_const)
      refine (hbs.contDiffAt.comp q (hK.contDiffAt.comp q
        (contDiffAt_fst.prodMk h1))).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_Ioo.preimage (continuous_im.comp continuous_snd))).mem_nhds hq]
        with q' hq'
      exact if_pos hq'
    · have hout : q.2.im ∉ Icc ((back ((-max R 1 : ℝ) * I)).im) ((back ((max R 1 : ℝ) * I)).im) :=
        fun h => hq ⟨(hbmem _).1.trans_le h.1, h.2.trans_lt (hbmem _).2⟩
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_Icc.preimage (continuous_im.comp continuous_snd))).isOpen_compl
        |>.mem_nhds hout] with q' hq'
      show (if q'.2.im ∈ Ioo (-3 : ℝ) 1 then back (K q'.1 (toRadius q'.2)) else q'.2) = q'.2
      split_ifs with hin
      · rw [hKR _ _ ?_]
        · exact hbt _ hin
        have hmono : ∀ a b : ℝ, (back (a * I)).im ≤ (back (b * I)).im ↔ a ≤ b := fun a b => by
          simp [hback, mul_le_mul_iff_of_pos_left (div_pos four_pos hπ)]
        by_contra hlt
        obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
        refine hq' ⟨?_, ?_⟩
        · show _ ≤ q'.2.im
          rw [← hbt _ hin]
          have : (back (((toRadius q'.2).im : ℝ) * I)).im = (back (toRadius q'.2)).im := by
            simp [hback]
          show _ ≤ (back (toRadius q'.2)).im
          rw [← this, hmono]
          linarith [le_max_left R 1]
        · have : (back (((toRadius q'.2).im : ℝ) * I)).im = (back (toRadius q'.2)).im := by
            simp [hback]
          show q'.2.im ≤ _
          rw [← hbt _ hin, ← this, hmono]
          linarith [le_max_left R 1]
      · rfl
  refine ⟨fun τ z => if z.im ∈ Ioo (-3 : ℝ) 1 then back (L τ (toRadius z)) else z,
    ⟨key L R hLs hLR, ⟨fun τ z => if z.im ∈ Ioo (-3 : ℝ) 1 then back (L' τ (toRadius z)) else z,
      key L' R' hLs' hLR', fun τ z => ?_⟩, fun z => ?_, fun τ z => ?_, ⟨3, fun τ z hz => ?_⟩,
      fun e he τ z => ?_⟩, fun τ z hz => ?_⟩
  · by_cases hz : z.im ∈ Ioo (-3 : ℝ) 1
    · simp only [if_pos hz, if_pos (hbmem _), htb, hLL, hLL', hbt z hz, and_self]
    · simp only [if_neg hz, and_self]
  · by_cases hz : z.im ∈ Ioo (-3 : ℝ) 1
    · rw [if_pos hz, hL0, hbt z hz]
    · rw [if_neg hz]
  · simp only [add_im, ofReal_im, add_zero]
    by_cases hz : z.im ∈ Ioo (-3 : ℝ) 1
    · rw [if_pos hz, if_pos hz, toRadius_add_turn, hLp]
      apply Complex.ext <;> simp [hback]
    · rw [if_neg hz, if_neg hz]
  · refine if_neg fun h => ?_
    rcases le_abs.1 hz with h' | h'
    · linarith [h.2]
    · linarith [h.1]
  · by_cases hz : z.im ∈ Ioo (-3 : ℝ) 1
    · rw [if_pos hz]
      rcases he with rfl | rfl
      · have hb : ∀ w, (back w).im = -1 ↔ w.im = 0 := fun w => by
          simp [hback, hπ.ne', Real.arctan_eq_zero_iff]
        rw [hb, hLe, ← hb, hbt z hz]
      · exact iff_of_false (ne_of_lt (hbmem _).2) (ne_of_lt hz.2)
    · rw [if_neg hz]
  · simp only [if_pos hz]
    exact ⟨hbmem _, by rw [htb, hLΘ]⟩

end Sutured
