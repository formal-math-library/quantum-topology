/-
Gauge transformations that depend slowly on the time.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.MeanValue
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Gauge transformations that depend slowly on the time

Suppose that two paths of pairs are near each other during each interval of a given length, up to
gauge transformations that do not depend on the time. The gauge transformations of two intervals
that meet differ by a small phase. So they are patched to a gauge transformation that depends
slowly on the time, and after it the paths are near each other at all times.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_isNearWithin`: the gauge transformation.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The mean value inequality on a closed connected manifold with a frame. -/
theorem exists_norm_sub_le_mul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ (g : Y → ℂ) (s : ℝ), MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ) g →
        (∀ k y, ‖frameDeriv e k g y‖ ≤ s) → ∀ x y, ‖g x - g y‖ ≤ D * s := by
  obtain ⟨D, hD, h⟩ := FurtherProofs.InstantonKnot.exists_abs_sub_le_of_nhds
    (S := fun δ => {ψ : Y → ℝ | 0 ≤ δ ∧ MDifferentiable (𝓡 3) 𝓘(ℝ) ψ ∧
      ∀ k y, ‖frameDeriv e k ψ y‖ ≤ δ}) (fun δ ψ hψ => hψ.1) (fun x => by
      obtain ⟨V, K, C, hV, hx, -, -, -, hC, h⟩ := exists_norm_sub_le_of_frameDeriv he isOpen_univ
        (mem_univ x)
      exact ⟨V, hV.mem_nhds hx, C, hC, fun δ ψ hψ => h ψ δ hψ.1 (fun y _ => hψ.2.1 y)
        fun y _ k => hψ.2.2 k y⟩) isCompact_univ
  refine ⟨D + D, add_nonneg hD hD, fun g s hg hs x y => ?_⟩
  have h1 (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) : |L (g x) - L (g y)| ≤ D * s :=
    h s (fun y => L (g y)) ⟨(norm_nonneg _).trans (hs 0 x), L.mdifferentiable.comp hg,
      fun k y => by
        rw [frameDeriv_clm_apply e k L (hg y)]
        exact (hL _).trans (hs k y)⟩ x (mem_univ x) y (mem_univ y)
  rw [add_mul]
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · exact h1 reCLM abs_re_le_norm
  · exact h1 imCLM abs_im_le_norm

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {D c s : ℝ}

omit [CompactSpace Y] [ConnectedSpace Y] in
/-- Two gauge transformations after which a pair is near a given one differ by a small phase. -/
theorem exists_small_phase (hu0 : ∀ x, u x ≠ 0)
    (hD : ∀ (g : Y → ℂ) (s : ℝ), MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ) g →
      (∀ k y, ‖frameDeriv e k g y‖ ≤ s) → ∀ x y, ‖g x - g y‖ ≤ D * s) (hc : 0 < c) (hs : s ≤ c / 2)
    (hDs : 2 * ((4 / c + D) * s) ≤ 1) {x w : MonopoleFloer.Field Y} (hw : ∃ y, c ≤ ‖w.2 y‖)
    {g g' : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hg' : g' ∈ gaugeGroup Y)
    (h : ∀ y, ‖(gaugeField he u g x - w).1 y‖ ≤ s ∧ ‖(gaugeField he u g x - w).2 y‖ ≤ s)
    (h' : ∀ y, ‖(gaugeField he u g' x - w).1 y‖ ≤ s ∧ ‖(gaugeField he u g' x - w).2 y‖ ≤ s) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y, g' y = g y * exp (I * f y) ∧
      |f y| ≤ 2 * ((4 / c + D) * s) ∧ ∀ k, |frameDeriv e k f y| ≤ s := by
  set a := gaugeField he u g x with ha
  have hg0 (y : Y) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  set d : Y → ℂ := fun y => (g y)⁻¹ * g' y
  have hdg : d ∈ gaugeGroup Y := mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hg'
  have hgd (y : Y) : g y * d y = g' y := mul_inv_cancel_left₀ (hg0 y) _
  have hda : gaugeField he u d a = gaugeField he u g' x := by
    rw [ha, gaugeField_gaugeField hu0 hdg hg]
    exact congrArg (fun h => gaugeField he u h x) (funext hgd)
  have h1 (y : Y) : ‖(gaugeField he u d a - a).1 y‖ ≤ 2 * s ∧
      ‖(gaugeField he u d a - a).2 y‖ ≤ 2 * s := by
    have h2 : gaugeField he u d a - a = (gaugeField he u g' x - w) - (a - w) := by
      rw [hda, sub_sub_sub_cancel_right]
    rw [h2, two_mul]
    exact ⟨(norm_sub_le _ _).trans (add_le_add (h' y).1 (h y).1),
      (norm_sub_le _ _).trans (add_le_add (h' y).2 (h y).2)⟩
  -- the derivatives
  have h2 (k : Fin 3) (y : Y) : ‖frameDeriv e k d y‖ ≤ s := by
    have h3 := (norm_le_pi_norm _ k).trans (h1 y).1
    have h4 : (gaugeField he u d a - a).1 y k = -(2 * ((d y)⁻¹ * frameDeriv e k d y).im) :=
      sub_sub_cancel_left _ _
    rw [h4, norm_neg, norm_mul, inv_eq_conj hdg, Real.norm_ofNat] at h3
    rw [frameDeriv_eq_I_mul_im_mul hdg.1 hdg.2, norm_mul, norm_mul, norm_I, hdg.2, one_mul, mul_one,
      norm_real]
    exact le_of_mul_le_mul_left h3 two_pos
  -- the value at a point where the spinor is not small
  have h3 (y : Y) : ‖d y - 1‖ ≤ (4 / c + D) * s := by
    obtain ⟨y₁, hy₁⟩ := hw
    have h4 : ‖d y₁ - 1‖ * ‖a.2 y₁‖ ≤ 2 * s := by
      have h5 : spinorSMul (direction he u y₁) 1 (a.2 y₁) = a.2 y₁ := by simp [spinorSMul]
      rw [← Cylinder.norm_spinorSMul_eq (direction_sq_add_sq_add_sq he u (hu0 y₁)),
        Cylinder.spinorSMul_sub_left, h5]
      exact (h1 y₁).2
    have h5 : c / 2 ≤ ‖a.2 y₁‖ := by
      have h6 := norm_sub_norm_le (w.2 y₁) (a.2 y₁)
      have h7 : ‖w.2 y₁ - a.2 y₁‖ ≤ s := (norm_sub_rev _ _).trans_le (h y₁).2
      linarith
    have h6 : ‖d y₁ - 1‖ ≤ 4 / c * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [mul_le_mul_of_nonneg_left h5 (norm_nonneg (d y₁ - 1))]
    have h7 := norm_sub_le_norm_sub_add_norm_sub (d y) (d y₁) 1
    have h8 := hD d s (hdg.1.mdifferentiable (by simp)) h2 y y₁
    linarith
  have h4 (y : Y) : d y ∈ slitPlane := by
    have h5 : ‖d y - 1‖ < 1 := by linarith [h3 y]
    simpa using mem_slitPlane_of_norm_lt_one h5
  have h5 (y : Y) : exp (I * arg (d y)) = d y := by
    simpa [hdg.2 y, mul_comm] using norm_mul_exp_arg_mul_I (d y)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => arg (d y) := by
    simp only [← log_im]
    exact fun y => (ContDiffAt.contMDiffAt (imCLM.contDiff.contDiffAt.comp (d y)
      ((contDiffAt_log (h4 y)).restrict_scalars ℝ))).comp y (hdg.1 y)
  refine ⟨_, hf, fun y => ⟨by rw [h5, hgd], ?_, fun k => ?_⟩⟩
  · have h6 := angle_le_mul_norm_sub (hdg.2 y) norm_one
    rw [angle_one_right (norm_ne_zero_iff.1 (by simp [hdg.2 y]))] at h6
    have h7 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    exact h6.trans (mul_le_mul h7 (h3 y) (norm_nonneg _) zero_le_two)
  · have h6 := VortexLine.gaugeField_exp_fst_sub (he := he) (u := u) hf a a y k
    have h7 := (norm_le_pi_norm _ k).trans (h1 y).1
    simp only [h5] at h6
    rw [h6, sub_self, zero_sub, norm_neg, norm_mul, Real.norm_ofNat] at h7
    exact le_of_mul_le_mul_left h7 two_pos

/-- **Gauge transformations that depend slowly on the time.** If two paths of pairs are near each
other during each interval of length three, up to gauge transformations that do not depend on the
time, they are near each other at all times in one gauge. -/
theorem exists_forall_isNearWithin (hu0 : ∀ x, u x ≠ 0) {z₀ : ℝ → MonopoleFloer.Field Y} {K r : ℝ}
    (hc : 0 < c) (hφ : ∀ t, ∃ y, c ≤ ‖(z₀ t).2 y‖) (hK : ∀ t y, ‖(z₀ t).2 y‖ ≤ K) (hr : 0 < r) :
    ∃ s > 0, ∀ z : ℝ → MonopoleFloer.Field Y,
      (∀ j : ℤ, ∃ g ∈ gaugeGroup Y, ∀ t ∈ Icc (j - 1 : ℝ) (j + 2), ∀ y,
        ‖(gaugeField he u g (z t) - z₀ t).1 y‖ ≤ s ∧ ‖(gaugeField he u g (z t) - z₀ t).2 y‖ ≤ s) →
      IsNearWithin he u (fun _ _ => r) z z₀ := by
  obtain ⟨D, hD, hD'⟩ := exists_norm_sub_le_mul he
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Classical.arbitrary Y))
  set B := 4 / c + D
  have hB0 : 0 < B := by positivity
  set C := 12 * B + (4 * B * (K + c) + 3)
  have hC0 : 0 < C := by positivity
  refine ⟨min (c / 2) (min (1 / (2 * B)) (r / C)), by positivity, fun z hz => ?_⟩
  set s := min (c / 2) (min (1 / (2 * B)) (r / C))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ c / 2 := min_le_left _ _
  have hs2 : 2 * (B * s) ≤ 1 := by
    have h1 : s ≤ 1 / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hs3 : C * s ≤ r := by
    have h1 : s ≤ r / C := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hC0] at h1
    linarith
  choose g hg hgz using hz
  have h1 (j : ℤ) := exists_small_phase (he := he) hu0 hD' hc hs1 hs2 (x := z (j + 1)) (hφ (j + 1))
    (hg j) (hg (j + 1)) (hgz j (j + 1) ⟨by linarith, by linarith⟩)
    (hgz (j + 1) (j + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩)
  choose f hf h1 using h1
  set β : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hβ0 (t : ℝ) : |β t| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  -- the gauge transformation during an interval
  set G : ℤ → ℝ × Y → ℂ := fun j p => g j p.2 * exp (I * (β (p.1 - j) * f j p.2 : ℝ)) with hG
  have hGs (j : ℤ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (G j) := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => β (t - j) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h3 : ContDiff ℝ ∞ fun t : ℝ => exp (I * t) :=
      (contDiff_const.mul ofRealCLM.contDiff).cexp
    exact contDiff_mul.comp_contMDiff (((hg j).1.comp contMDiff_snd).prodMk_space
      (h3.comp_contMDiff (contDiff_mul.comp_contMDiff ((h2.comp_contMDiff
        contMDiff_fst).prodMk_space ((hf j).comp contMDiff_snd)))))
  have hGG (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (j + 2 / 3 : ℝ) (j + 4 / 3)) (y : Y) :
      G j (t, y) = G (j + 1) (t, y) := by
    have h2 : β (t - j) = 1 := Real.smoothTransition.one_of_one_le (by linarith [ht.1])
    have h3 : β (t - (j + 1 : ℤ)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by push_cast; linarith [ht.2])
    simp only [hG, h2, h3, one_mul, zero_mul, ofReal_zero, mul_zero, exp_zero, mul_one]
    exact (h1 j y).1.symm
  have hGt (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (j - 1 / 3 : ℝ) (j + 4 / 3)) (y : Y) :
      G ⌊t⌋ (t, y) = G j (t, y) := by
    have h2 : j - 1 ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; linarith [ht.1])
    have h3 : ⌊t⌋ < j + 2 := Int.floor_lt.2 (by push_cast; linarith [ht.2])
    obtain h4 | h4 | h4 : ⌊t⌋ = j - 1 ∨ ⌊t⌋ = j ∨ ⌊t⌋ = j + 1 := by lia
    · have h5 := hGG (j - 1) (t := t) ⟨by push_cast; linarith [ht.1], by
        have h6 := Int.lt_floor_add_one t
        rw [h4] at h6
        linarith⟩ y
      rwa [sub_add_cancel, ← h4] at h5
    · rw [h4]
    · have h5 := Int.floor_le t
      rw [h4] at h5 ⊢
      push_cast at h5
      exact (hGG j ⟨by linarith, ht.2⟩ y).symm
  have hnhds (t : ℝ) : Ioo (⌊t⌋ - 1 / 3 : ℝ) (⌊t⌋ + 4 / 3) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [Int.floor_le t]) (by linarith [Int.lt_floor_add_one t])
  refine ⟨fun p => G ⌊p.1⌋ p, fun p => ?_, fun t q => ?_⟩
  · refine (hGs ⌊p.1⌋ p).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hnhds p.1)] with p' hp'
    exact hGt _ hp' p'.2
  set j := ⌊t⌋
  have hf2 (y : Y) : |f j y| ≤ 2 * (B * s) := (h1 j y).2.1
  refine ⟨(norm_mul _ _).trans (by rw [(hg j).2, norm_exp_I_mul_ofReal, one_mul]), ?_, ?_⟩
  · have h2 : (fun s => G ⌊s⌋ (s, q)) =ᶠ[𝓝 t] fun s => G j (s, q) := by
      filter_upwards [hnhds t] with s hs
      exact hGt _ hs q
    have h3 : HasDerivAt β (deriv Real.smoothTransition (3 * (t - j) - 1) * (3 * 1)) (t - j) :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt.comp _
        (((hasDerivAt_id _).const_mul 3).sub_const 1)
    have h4 : HasDerivAt (fun s => G j (s, q)) (g j q * (exp (I * (β (t - j) * f j q : ℝ)) *
        (I * (deriv Real.smoothTransition (3 * (t - j) - 1) * (3 * 1) * f j q : ℝ)))) t :=
      ((((h3.comp_sub_const t j).mul_const (f j q)).ofReal_comp.const_mul I).cexp).const_mul (g j q)
    have h5 : |deriv Real.smoothTransition (3 * (t - j) - 1)| ≤ 2 := abs_le.2
      ⟨by linarith [Real.deriv_smoothTransition_nonneg (3 * (t - j) - 1)],
        Real.deriv_smoothTransition_le_two _⟩
    rw [h2.deriv_eq, h4.deriv, norm_mul, norm_mul, norm_mul, (hg j).2, norm_exp_I_mul_ofReal,
      norm_I, one_mul, one_mul, one_mul, norm_real, norm_mul, norm_mul, mul_one, Real.norm_ofNat]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h5 zero_le_three) (hf2 q) (abs_nonneg _)
      (by norm_num)).trans (le_trans ?_ hs3)
    have h6 : 0 ≤ (4 * B * (K + c) + 3) * s := by positivity
    linarith
  set l : Y → ℝ := fun y => β (t - j) * f j y
  have hls : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l := contMDiff_const.mul (hf j)
  have hlg : (fun y => exp (I * l y)) ∈ gaugeGroup Y := by
    simpa [mul_comm] using exp_mem_gaugeGroup hls 1
  obtain ⟨h2, h3⟩ := hgz j t ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩ q
  have h4 : gaugeField he u (fun y => G j (t, y)) (z t) =
      gaugeField he u (fun y => exp (I * l y)) (gaugeField he u (g j) (z t)) :=
    (gaugeField_gaugeField hu0 hlg (hg j) _).symm
  change ‖(gaugeField he u (fun y => G j (t, y)) (z t) - z₀ t).1 q‖ ≤ r ∧
    ‖(gaugeField he u (fun y => G j (t, y)) (z t) - z₀ t).2 q‖ ≤ r
  rw [h4]
  have h5 : 0 ≤ 12 * B * s := by positivity
  constructor
  · refine (pi_norm_le_iff_of_nonneg hr.le).2 fun k => ?_
    have h6 : frameDeriv e k l q = β (t - j) * frameDeriv e k (f j) q :=
      frameDeriv_clm_apply e k (β (t - j) • ContinuousLinearMap.id ℝ ℝ)
        ((hf j).mdifferentiableAt (by simp))
    have h7 : ‖β (t - j) * frameDeriv e k (f j) q‖ ≤ 1 * s := (norm_mul _ _).trans_le
      (mul_le_mul (hβ0 _) ((h1 j q).2.2 k) (abs_nonneg _) zero_le_one)
    have h8 : 0 ≤ 4 * B * (K + c) * s := by positivity
    rw [VortexLine.gaugeField_exp_fst_sub hls, h6]
    refine (norm_sub_le _ _).trans (le_trans (add_le_add ((norm_le_pi_norm _ k).trans h2)
      ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)))) (le_trans ?_ hs3))
    rw [Real.norm_ofNat]
    linarith
  · have h6 : |l q| ≤ 1 * (2 * (B * s)) := (abs_mul _ _).trans_le
      (mul_le_mul (hβ0 _) (hf2 q) (abs_nonneg _) zero_le_one)
    have h7 : ‖(gaugeField he u (g j) (z t)).2 q‖ ≤ K + c := by
      have h8 := norm_le_norm_add_norm_sub' ((gaugeField he u (g j) (z t)).2 q) ((z₀ t).2 q)
      exact h8.trans (add_le_add (hK t q) (h3.trans (hs1.trans (half_le_self hc.le))))
    refine (VortexLine.norm_gaugeField_exp_snd_sub_le hu0 l _ _ q).trans (le_trans (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left h6 zero_le_two) h7 (norm_nonneg _) (by positivity))
        h3) (le_trans ?_ hs3))
    linarith

end SeibergWitten.VortexSurface
