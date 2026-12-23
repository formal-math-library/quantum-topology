import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The upper half plane as a plane

The cotangent of the angle and the logarithm of the distance, both seen from a point of the real
axis, are coordinates of the upper half plane in which a semicircle about that point is the real
axis. A motion of the plane with compact support in an open set is carried by an embedding of this
set to a motion of the plane.
-/

noncomputable section

open Complex Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- An increasing smooth bijection of the line with positive derivative has a smooth inverse. -/
lemma exists_smooth_inverse {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ x, 0 < deriv h x)
    (htop : Tendsto h atTop atTop) (hbot : Tendsto h atBot atBot) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ LeftInverse k h ∧ RightInverse k h := by
  let e := (StrictMono.orderIsoOfSurjective h (strictMono_of_deriv_pos hd)
    (hh.continuous.surjective htop hbot)).toHomeomorph
  exact ⟨e.symm, e.contDiff_symm_deriv (f' := deriv h) (fun x => (hd x).ne')
    (fun x => (hh.differentiable (by simp) x).hasDerivAt) hh, e.symm_apply_apply,
    e.apply_symm_apply⟩

/-- An embedding of an open set into the plane carries a motion with compact support in the set to
a motion of the plane with compact support in the image. -/
theorem exists_motion_conj {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {e e' : ℂ → ℂ}
    (he : ContDiffOn ℝ ∞ e U) (he' : ContDiffOn ℝ ∞ e' V) (hm : MapsTo e U V) (hm' : MapsTo e' V U)
    (hl : ∀ x ∈ U, e' (e x) = x) (hr : ∀ y ∈ V, e (e' y) = y) (T : LinkMotion 𝓘(ℝ, ℂ) ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) (hfix : ∀ τ, ∀ x ∉ K, T.toFun τ x = x) :
    ∃ T' : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∀ τ, ∀ y ∉ e '' K, T'.toFun τ y = y) ∧
      ∀ τ, ∀ x ∈ U, T'.toFun τ (e x) = e (T.toFun τ x) := by
  classical
  have hfix' : ∀ τ, ∀ x ∉ K, T.invFun τ x = x := fun τ x hx => by
    conv_lhs => rw [← hfix τ x hx]
    exact T.left_inv τ x
  have hmem : ∀ (A B : ℝ → ℂ → ℂ), (∀ τ x, B τ (A τ x) = x) → (∀ τ, ∀ x ∉ K, B τ x = x) →
      ∀ τ, ∀ x ∈ U, A τ x ∈ U := fun A B hBA hB τ x hx => by
    by_contra hn
    have := hBA τ x
    rw [hB τ _ fun h => hn (hKU h)] at this
    exact hn (by rw [this]; exact hx)
  set push : (ℝ → ℂ → ℂ) → ℝ → ℂ → ℂ := fun A τ y => if y ∈ V then e (A τ (e' y)) else y
  have hpfix : ∀ A : ℝ → ℂ → ℂ, (∀ τ, ∀ x ∉ K, A τ x = x) →
      ∀ τ, ∀ y ∉ e '' K, push A τ y = y := fun A hA τ y hy => by
    by_cases hyV : y ∈ V
    · simp only [push, if_pos hyV]
      rw [hA τ _ fun h => hy ⟨e' y, h, hr y hyV⟩, hr y hyV]
    · simp only [push, if_neg hyV]
  have hsmooth : ∀ A : ℝ → ℂ → ℂ, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => A q.1 q.2) → (∀ τ, ∀ x ∈ U, A τ x ∈ U) → (∀ τ, ∀ x ∉ K, A τ x = x) →
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × ℂ => push A q.1 q.2) := by
    intro A hA hAU hAfix
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hA ⊢
    refine (contDiff_iff_contDiffAt.2 fun q => ?_).contMDiff
    by_cases hq : q.2 ∈ V
    · have hA' : ContDiff ℝ ∞ fun q : ℝ × ℂ => A q.1 q.2 := hA.contDiff
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => e (A q.1 (e' q.2))) q :=
        ((he.contDiffAt (hU.mem_nhds (hAU _ _ (hm' hq)))).comp q
          (hA'.contDiffAt.comp q (contDiffAt_fst.prodMk
            ((he'.contDiffAt (hV.mem_nhds hq)).comp q contDiffAt_snd))))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hV.preimage continuous_snd).mem_nhds hq] with q' hq'
      exact if_pos hq'
    · have hout : q.2 ∉ e '' K := by
        rintro ⟨x, hx, hxe⟩
        exact hq (hxe ▸ hm (hKU hx))
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [((hK.image_of_continuousOn (he.continuousOn.mono hKU)).isClosed.isOpen_compl
        |>.preimage continuous_snd).mem_nhds hout] with q' hq'
      exact hpfix A hAfix q'.1 q'.2 hq'
  have hinv : ∀ A B : ℝ → ℂ → ℂ, (∀ τ x, B τ (A τ x) = x) → (∀ τ, ∀ x ∈ U, A τ x ∈ U) →
      ∀ τ y, push B τ (push A τ y) = y := fun A B hBA hAU τ y => by
    by_cases hy : y ∈ V
    · simp only [push, if_pos hy, if_pos (hm (hAU τ _ (hm' hy))), hl _ (hAU τ _ (hm' hy)), hBA,
        hr y hy]
    · simp only [push, if_neg hy]
  have hU₁ := hmem T.toFun T.invFun T.left_inv hfix'
  have hU₂ := hmem T.invFun T.toFun T.right_inv hfix
  refine ⟨⟨push T.toFun, push T.invFun, hsmooth _ T.contMDiff_toFun hU₁ hfix,
    hsmooth _ T.contMDiff_invFun hU₂ hfix', hinv _ _ T.left_inv hU₁, hinv _ _ T.right_inv hU₂,
    fun x => ?_, fun τ x hx => absurd hx (𝓘(ℝ, ℂ).isInteriorPoint_iff_not_isBoundaryPoint x |>.1
      BoundarylessManifold.isInteriorPoint)⟩, hpfix _ hfix, fun τ x hx => ?_⟩
  · by_cases hx : x ∈ V
    · simp only [push, if_pos hx, T.zero, hr x hx]
    · simp only [push, if_neg hx]
  · show push T.toFun τ (e x) = _
    simp only [push, if_pos (hm hx), hl x hx]

/-- The open upper half plane. -/
def upperHalfSet : Set ℂ := {z | 0 < z.im}

lemma isOpen_upperHalfSet : IsOpen upperHalfSet := isOpen_lt continuous_const continuous_im

/-- Coordinates of the upper half plane in which the semicircle of radius `c` about `m` is the
real axis. -/
def semiChart (m c : ℝ) (z : ℂ) : ℂ :=
  ((z.re - m) / z.im : ℝ) + (Real.log (‖z - m‖ / c) : ℝ) * I

/-- The inverse of `semiChart`. -/
def semiChartInv (m c : ℝ) (w : ℂ) : ℂ :=
  m + (c * Real.exp w.im / √(1 + w.re ^ 2) : ℝ) * (w.re + I)

variable {m c : ℝ}

lemma sub_ne_zero_of_mem_upperHalfSet {z : ℂ} (hz : z ∈ upperHalfSet) : z - m ≠ 0 := fun e => by
  have h : 0 < z.im := hz
  rw [sub_eq_zero.1 e, ofReal_im] at h
  exact lt_irrefl _ h

lemma contDiffOn_semiChart (hc : 0 < c) : ContDiffOn ℝ ∞ (semiChart m c) upperHalfSet := by
  intro z hz
  have h0 : z - m ≠ 0 := sub_ne_zero_of_mem_upperHalfSet hz
  exact ((ofRealCLM.contDiff.contDiffAt.comp z
    ((reCLM.contDiff.contDiffAt.sub contDiffAt_const).div imCLM.contDiff.contDiffAt
      (show z.im ≠ 0 from (show 0 < z.im from hz).ne'))).add
    ((ofRealCLM.contDiff.contDiffAt.comp z
      ((((contDiffAt_id.sub contDiffAt_const).norm ℝ h0).div_const c).log
        (div_ne_zero (norm_ne_zero_iff.2 h0) hc.ne'))).mul contDiffAt_const)).contDiffWithinAt

lemma contDiff_semiChartInv : ContDiff ℝ ∞ (semiChartInv m c) :=
  contDiff_const.add ((ofRealCLM.contDiff.comp ((contDiff_const.mul
    (Real.contDiff_exp.comp imCLM.contDiff)).div
      ((contDiff_const.add (reCLM.contDiff.pow 2)).sqrt fun w => by
        have := sq_nonneg w.re
        simp only [reCLM_apply]
        positivity)
      fun w => (Real.sqrt_pos.2 (by simp only [reCLM_apply]; positivity)).ne')).mul
    ((ofRealCLM.contDiff.comp reCLM.contDiff).add contDiff_const))

lemma semiChartInv_mem (hc : 0 < c) (w : ℂ) : semiChartInv m c w ∈ upperHalfSet := by
  show 0 < (semiChartInv m c w).im
  simp [semiChartInv, Complex.exp_ofReal_re]
  positivity

lemma norm_semiChartInv_sub (hc : 0 < c) (w : ℂ) :
    ‖semiChartInv m c w - m‖ = c * Real.exp w.im := by
  rw [semiChartInv, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Complex.norm_eq_sqrt_sq_add_sq]
  simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add, one_pow]
  rw [add_comm (w.re ^ 2) 1, div_mul_cancel₀ _ (by positivity)]

lemma semiChart_semiChartInv (hc : 0 < c) (w : ℂ) : semiChart m c (semiChartInv m c w) = w := by
  rw [semiChart, norm_semiChartInv_sub hc, mul_div_cancel_left₀ _ hc.ne', Real.log_exp]
  have hq : c * Real.exp w.im / √(1 + w.re ^ 2) ≠ 0 := by positivity
  have hre : (semiChartInv m c w).re - m = c * Real.exp w.im / √(1 + w.re ^ 2) * w.re := by
    simp [semiChartInv, Complex.exp_ofReal_re]
  have him : (semiChartInv m c w).im = c * Real.exp w.im / √(1 + w.re ^ 2) := by
    simp [semiChartInv, Complex.exp_ofReal_re]
  rw [hre, him, mul_div_cancel_left₀ _ hq, re_add_im]

lemma semiChartInv_semiChart (hc : 0 < c) {z : ℂ} (hz : z ∈ upperHalfSet) :
    semiChartInv m c (semiChart m c z) = z := by
  have hy : 0 < z.im := hz
  have hn : 0 < ‖z - m‖ := norm_pos_iff.2 (sub_ne_zero_of_mem_upperHalfSet hz)
  have hre : (semiChart m c z).re = (z.re - m) / z.im := by simp [semiChart]
  have him : (semiChart m c z).im = Real.log (‖z - m‖ / c) := by simp [semiChart]
  have hsq : √(1 + ((z.re - m) / z.im) ^ 2) = ‖z - m‖ / z.im := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [semiChartInv, hre, him, Real.exp_log (by positivity), hsq]
  have h : c * (‖z - m‖ / c) / (‖z - m‖ / z.im) = z.im := by field_simp
  rw [h]
  apply Complex.ext
  · simp; field_simp; ring
  · simp

/-- In the coordinates the semicircle is the real axis. -/
lemma semiChart_im_eq_zero_iff (hc : 0 < c) {z : ℂ} (hz : z ∈ upperHalfSet) :
    (semiChart m c z).im = 0 ↔ ‖z - m‖ = c := by
  have hn : 0 < ‖z - m‖ := norm_pos_iff.2 (sub_ne_zero_of_mem_upperHalfSet hz)
  rw [show (semiChart m c z).im = Real.log (‖z - m‖ / c) by simp [semiChart]]
  constructor
  · intro h
    have := Real.exp_log (show 0 < ‖z - m‖ / c by positivity)
    rw [h, Real.exp_zero, eq_div_iff hc.ne', one_mul] at this
    exact this.symm
  · intro h
    rw [h, div_self hc.ne', Real.log_one]

end Canon.PlaneCurves

end
