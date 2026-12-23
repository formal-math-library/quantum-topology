import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.FibreDifferential

/-!
# Turning a sheet near the edge

A sheet multiplied by the exponential of a map which vanishes on the edge and is imaginary on the
side, cut off from some height on, keeps its values on the edge; if the cut-off is narrow it is a
sheet, all along the way.

## Main definitions

* `Canon.Sutured.Piece.edgeTurned`

## Main results

* `Canon.mfderiv_eq_zero_of_zeros`
* `Canon.Sutured.Piece.IsSheet.eventually_isSheet_edgeTurned`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The differential of a function that vanishes on a regular level vanishes along it. -/
theorem mfderiv_eq_zero_of_zeros {h g : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : N} (hg0 : ∀ᶠ y in 𝓝 x, h y = 0 → g y = 0)
    (hx : h x = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {v : TangentSpace (𝓡 3) x}
    (hv : mvfderiv (𝓡 3) h x v = 0) : mvfderiv (𝓡 3) g x v = 0 := by
  refine mfderiv_eq_zero_of_eventually_fibre hh hg ?_ (hg0.mono fun y hy hy0 => ?_) hv
  · set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), A u ≠ 0 := by
      by_contra! h0
      exact hreg (ContinuousLinearMap.ext h0)
    exact fun r : ℝ => ⟨(r / A u) • u, by
      show A ((r / A u) • u) = r
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]⟩
  · rw [hy (hy0.trans hx), hg0.self_of_nhds hx]

namespace Sutured.Piece

variable (P : Piece N) (φ E : N → ℂ) (κ s : ℝ)

/-- One up to half the width, zero from the width on. -/
def edgeCutoff (κ b : ℝ) : ℝ := Real.smoothTransition (2 - 2 * (b / κ))

/-- The map multiplied by `exp (s E)`, cut off from height `κ` on. -/
def edgeTurned (y : N) : ℂ :=
  φ y * Complex.exp ((s * edgeCutoff κ (P.height y) : ℝ) * E y)

theorem contDiff_edgeCutoff : ContDiff ℝ ∞ (edgeCutoff κ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const κ)))

variable {P φ E κ s}

omit [IsManifold (𝓡 3) ∞ N] in
theorem edgeTurned_zero : P.edgeTurned φ E κ 0 = φ := funext fun y => by simp [edgeTurned]

omit [IsManifold (𝓡 3) ∞ N] in
theorem edgeTurned_of_le (hκ : 0 < κ) {y : N} (hy : κ ≤ P.height y) :
    P.edgeTurned φ E κ s y = φ y := by
  rw [edgeTurned, edgeCutoff, Real.smoothTransition.zero_of_nonpos]
  · simp
  · have : 1 ≤ P.height y / κ := by rw [le_div_iff₀ hκ]; linarith
    linarith

omit [IsManifold (𝓡 3) ∞ N] in
theorem edgeTurned_of_le_half (hκ : 0 < κ) {y : N} (hy : P.height y ≤ κ / 2) :
    P.edgeTurned φ E κ s y = φ y * Complex.exp ((s : ℂ) * E y) := by
  rw [edgeTurned, edgeCutoff, Real.smoothTransition.one_of_one_le, mul_one]
  have : P.height y / κ ≤ 1 / 2 := by rw [div_le_iff₀ hκ]; linarith
  linarith

omit [IsManifold (𝓡 3) ∞ N] in
theorem edgeTurned_eq_of_eq_zero {y : N} (hy : E y = 0) : P.edgeTurned φ E κ s y = φ y := by
  simp [edgeTurned, hy]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The turned maps depend smoothly on the point and on the turn. -/
theorem contMDiff_edgeTurned (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (κ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × N => P.edgeTurned φ E κ p.1 p.2 := by
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × N => p.1 * edgeCutoff κ (P.height p.2) :=
    contMDiff_fst.mul (((contDiff_edgeCutoff κ).contMDiff.comp P.isCompactSide.contMDiff).comp
      contMDiff_snd)
  have hF : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℂ => p.1 * Complex.exp ((p.2.1 : ℂ) * p.2.2) :=
    contDiff_fst.mul
      (((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd)).cexp)
  exact hF.contMDiff.comp ((hφ.comp contMDiff_snd).prodMk_space
    (hc.prodMk_space (hE.comp contMDiff_snd)))

omit [IsManifold (𝓡 3) ∞ N] in
theorem contMDiff_edgeTurned_apply (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (κ s : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (P.edgeTurned φ E κ s) :=
  (contMDiff_edgeTurned hφ hE κ).comp (contMDiff_const.prodMk contMDiff_id)

/-- Where the turned map is one, its imaginary part moves along a vector of the level of the
height by the turning speeds of its two factors. -/
private theorem mvfderiv_im_edgeTurned (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) {y : N} (hn : ‖φ y‖ = 1) (hre : (E y).re = 0)
    (h1 : P.edgeTurned φ E κ s y = 1) {v : TangentSpace (𝓡 3) y}
    (hv : mvfderiv (𝓡 3) P.height y v = 0) :
    mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) y v =
      (φ y).re * mvfderiv (𝓡 3) (fun z => (φ z).im) y v -
        (φ y).im * mvfderiv (𝓡 3) (fun z => (φ z).re) y v +
        s * edgeCutoff κ (P.height y) * mvfderiv (𝓡 3) (fun z => (E z).im) y v := by
  obtain ⟨γ, h0, -, hγ₀⟩ := exists_curve_hasDerivAt y v
  have hγ : ∀ f : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y →
      HasDerivAt (f ∘ γ) (mvfderiv (𝓡 3) f y v) 0 := hγ₀
  have hre' : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (f z).re) y := fun hf =>
    ((Complex.reCLM.contDiff.contMDiff.comp hf) y).mdifferentiableAt (by simp)
  have him' : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (f z).im) y := fun hf =>
    ((Complex.imCLM.contDiff.contMDiff.comp hf) y).mdifferentiableAt (by simp)
  have hu := hγ _ (hre' hφ)
  have hw := hγ _ (him' hφ)
  have hp := hγ _ (hre' hE)
  have hq := hγ _ (him' hE)
  have hh := hγ _ ((P.isCompactSide.contMDiff y).mdifferentiableAt (by simp))
  have hc : HasDerivAt (fun t => s * edgeCutoff κ ((P.height ∘ γ) t)) 0 0 := by
    have h := (((contDiff_edgeCutoff κ).differentiable (by simp))
      ((P.height ∘ γ) 0)).hasDerivAt.comp 0 hh
    simpa [hv] using h.const_mul s
  have hL := hγ _ (him' (contMDiff_edgeTurned_apply (P := P) hφ hE κ s))
  have hfun : ((fun z => (P.edgeTurned φ E κ s z).im) ∘ γ) = fun t =>
      Real.exp (s * edgeCutoff κ ((P.height ∘ γ) t) * ((fun z => (E z).re) ∘ γ) t) *
        (((fun z => (φ z).im) ∘ γ) t *
            Real.cos (s * edgeCutoff κ ((P.height ∘ γ) t) * ((fun z => (E z).im) ∘ γ) t) +
          ((fun z => (φ z).re) ∘ γ) t *
            Real.sin (s * edgeCutoff κ ((P.height ∘ γ) t) * ((fun z => (E z).im) ∘ γ) t)) :=
    funext fun t => by
      simp [edgeTurned, Complex.mul_im, Complex.exp_re, Complex.exp_im]
      ring
  have hR := (hc.mul hp).exp.mul ((hw.mul (hc.mul hq).cos).add (hu.mul (hc.mul hq).sin))
  have key := hL.unique (hR.congr_of_eventuallyEq (Eq.eventuallyEq hfun))
  refine key.trans ?_
  have hval : φ y * Complex.exp ((s * edgeCutoff κ (P.height y) : ℝ) * E y) = 1 := h1
  have hsq : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have e1 := congrArg Complex.re hval
  have e2 := congrArg Complex.im hval
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, hre, mul_zero, zero_mul, sub_zero,
    add_zero, Real.exp_zero, one_mul] at e1 e2
  simp only [Pi.mul_apply, Pi.add_apply, comp_apply, h0, hre, mul_zero, Real.exp_zero,
    one_mul, zero_mul,
    zero_add]
  set c := s * edgeCutoff κ (P.height y)
  set a := (φ y).re
  set b := (φ y).im
  set C := Real.cos (c * (E y).im)
  set S := Real.sin (c * (E y).im)
  have hC : C = a := by linear_combination (-C) * hsq + a * e1 + b * e2
  have hS : S = -b := by linear_combination (-S) * hsq + a * e2 - b * e1
  rw [hC, hS]
  linear_combination (c * mvfderiv (𝓡 3) (fun z => (E z).im) y v) * hsq

/-- Near the edge, where a turned map is one on the side, it is regular. -/
private theorem eventually_regular_edgeTurned [T2Space N] (hφ : P.IsSheet φ)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE0 : EqOn E 0 P.edge)
    (hre : ∀ y ∈ P.side, (E y).re = 0) {x : N} (hx : x ∈ P.edge) :
    ∀ᶠ y in 𝓝 x, ∀ κ : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ P.height y →
      P.edgeTurned φ E κ s y = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.edgeTurned φ E κ s z).im) y ≠ 0 := by
  have hcut : ∀ (κ : ℝ) (y : N) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      |s * edgeCutoff κ (P.height y)| ≤ 1 := fun κ y s hs => by
    rw [edgeCutoff, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ hs.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  by_cases hx1 : φ x = 1
  swap
  · -- off the rim the turned maps are not one
    have hpos : 0 < ‖φ x - 1‖ - 4 * ‖E x‖ * ‖φ x‖ := by
      rw [hE0 hx]
      simpa [sub_eq_zero] using hx1
    have hc : ContinuousAt (fun y => ‖φ y - 1‖ - 4 * ‖E y‖ * ‖φ y‖) x :=
      (((hφ.contMDiff.continuous.sub continuous_const).norm).sub
        ((continuous_const.mul hE.continuous.norm).mul hφ.contMDiff.continuous.norm)).continuousAt
    have hsmall : ∀ᶠ y in 𝓝 x, ‖E y‖ < 1 :=
      hE.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simp [hE0 hx]))
    filter_upwards [hc.eventually (lt_mem_nhds hpos), hsmall] with y hy hy' κ s hs _ h1
    set c := s * edgeCutoff κ (P.height y)
    have hcE : ‖(c : ℂ) * E y‖ ≤ ‖E y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hcut κ y s hs)
    have hbd : ‖Complex.exp ((c : ℂ) * E y) - 1‖ ≤ 2 * ‖E y‖ :=
      (Complex.norm_exp_sub_one_le (hcE.trans hy'.le)).trans (by linarith)
    have heq : φ y - 1 = -(φ y * (Complex.exp ((c : ℂ) * E y) - 1)) := by
      rw [mul_sub, mul_one, show φ y * Complex.exp ((c : ℂ) * E y) = 1 from h1]
      ring
    have : ‖φ y - 1‖ ≤ ‖φ y‖ * (2 * ‖E y‖) := by
      rw [heq, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    nlinarith [norm_nonneg (φ y), norm_nonneg (E y), mul_nonneg (norm_nonneg (φ y))
      (norm_nonneg (E y))]
  have hh := P.isCompactSide.contMDiff
  obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
    (hh.prodMk_space hφ.contMDiff_im).contMDiffOn (mem_univ x) (hφ.transverse x hx hx1)
    ((0 : ℝ), (1 : ℝ))
  have hYs : ∀ y ∈ U, mvfderiv (𝓡 3) P.height y (Y y) = 0 ∧
      mvfderiv (𝓡 3) (fun z => (φ z).im) y (Y y) = 1 := fun y hy => by
    have h := (mfderiv_pair_apply ((hh y).mdifferentiableAt (by simp))
      ((hφ.contMDiff_im y).mdifferentiableAt (by simp)) (Y y)).symm.trans (hYv y hy)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hEim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (E z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hE
  set A : N → ℝ := fun y => (φ y).re * mvfderiv (𝓡 3) (fun z => (φ z).im) y (Y y) -
    (φ y).im * mvfderiv (𝓡 3) (fun z => (φ z).re) y (Y y) -
    |mvfderiv (𝓡 3) (fun z => (E z).im) y (Y y)|
  have hA : ContinuousAt A x := by
    have hc : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        ContinuousAt (fun y => mvfderiv (𝓡 3) f y (Y y)) x := fun hf =>
      (continuousOn_mfderiv_apply hU hf.contMDiffOn hY).continuousAt (hU.mem_nhds hxU)
    exact (((Complex.continuous_re.continuousAt.comp hφ.contMDiff.continuous.continuousAt).mul
      (hc hφ.contMDiff_im)).sub
      ((Complex.continuous_im.continuousAt.comp hφ.contMDiff.continuous.continuousAt).mul
        (hc (Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff)))).sub (hc hEim).abs
  have hA0 : 0 < A x := by
    have h0 : mvfderiv (𝓡 3) (fun z => (E z).im) x (Y x) = 0 :=
      mfderiv_eq_zero_of_zeros hh hEim
        (Eventually.of_forall fun y hy => by simp [hE0 (show y ∈ P.edge from hy)]) hx
        (P.isCompactSide.regular x hx) (hYs x hxU).1
    simp only [A, hx1, h0, Complex.one_re, Complex.one_im, (hYs x hxU).2]
    norm_num
  filter_upwards [hU.mem_nhds hxU, hA.eventually (lt_mem_nhds hA0)] with y hyU hAy κ s hs hy0 h1 h
  have hd := mvfderiv_im_edgeTurned hφ.contMDiff hE (hφ.norm_eq_one y hy0) (hre y hy0) h1
    (hYs y hyU).1
  rw [show mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) y (Y y) = 0 from
    DFunLike.congr_fun h (Y y)] at hd
  have hle : |s * edgeCutoff κ (P.height y) * mvfderiv (𝓡 3) (fun z => (E z).im) y (Y y)| ≤
      |mvfderiv (𝓡 3) (fun z => (E z).im) y (Y y)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hcut κ y s hs)
  have := neg_abs_le (s * edgeCutoff κ (P.height y) *
    mvfderiv (𝓡 3) (fun z => (E z).im) y (Y y))
  simp only [A] at hAy
  linarith

/-- With a narrow cut-off all the turned maps are sheets. -/
theorem IsSheet.eventually_isSheet_edgeTurned [T2Space N] (hφ : P.IsSheet φ)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE0 : EqOn E 0 P.edge)
    (hre : ∀ y ∈ P.side, (E y).re = 0) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, P.IsSheet (P.edgeTurned φ E κ s) := by
  have hh := P.isCompactSide.contMDiff
  set R := {y | ∀ κ : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ P.height y →
    P.edgeTurned φ E κ s y = 1 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.edgeTurned φ E κ s z).im) y ≠ 0}
  have hcomp : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ y ∈ P.side, P.height y ≤ |κ| → y ∈ R := by
    refine P.isCompact_side.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hy0 : P.height y = 0
    · filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_regular_edgeTurned hφ hE hE0 hre hy0)] with p hp _ using hp
    · have hc : ContinuousAt (fun p : ℝ × N => P.height p.2 - |p.1|) (0, y) :=
        ((hh.continuous.comp continuous_snd).sub continuous_fst.abs).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < P.height y - |(0 : ℝ)| by
        rw [abs_zero, sub_zero]; exact lt_of_le_of_ne hy (Ne.symm hy0)))] with p hp h
      exact absurd h (by linarith)
  filter_upwards [nhdsWithin_le_nhds hcomp, self_mem_nhdsWithin] with κ hκ (hκ0 : 0 < κ) s hs
  have hval : ∀ x ∈ P.edge, P.edgeTurned φ E κ s x = φ x := fun x hx =>
    edgeTurned_eq_of_eq_zero (hE0 hx)
  have hsm := contMDiff_edgeTurned_apply (P := P) hφ.contMDiff hE κ s
  have hi : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.edgeTurned φ E κ s z).im) x :=
    fun x => ((Complex.imCLM.contDiff.contMDiff.comp hsm) x).mdifferentiableAt (by simp)
  have hφi : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) x :=
    fun x => (hφ.contMDiff_im x).mdifferentiableAt (by simp)
  have hhd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
    fun x => (hh x).mdifferentiableAt (by simp)
  have htan : ∀ x ∈ P.edge, ∀ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) P.height x v = 0 →
      mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) x v =
        mvfderiv (𝓡 3) (fun z => (φ z).im) x v := fun x hx v hv => by
    have h := mfderiv_eq_zero_of_zeros (g := fun z => (P.edgeTurned φ E κ s z).im - (φ z).im) hh
      ((Complex.imCLM.contDiff.contMDiff.comp hsm).sub hφ.contMDiff_im)
      (Eventually.of_forall fun y hy => by simp [hval y hy]) hx (P.isCompactSide.regular x hx) hv
    have hd := DFunLike.congr_fun ((hi x).hasMFDerivAt.sub (hφi x).hasMFDerivAt).mfderiv v
    exact sub_eq_zero.1 (hd.symm.trans h)
  refine ⟨hsm, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_,
    fun x hx hσ h1 => ?_, fun x hx => ?_⟩
  · rw [edgeTurned, norm_mul, hφ.norm_eq_one x hx, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_im, hre x hx]
    simp
  · rcases lt_or_ge κ (P.height x) with hlt | hle
    · have heq : (fun y => (P.edgeTurned φ E κ s y).im) =ᶠ[𝓝 x] fun y => (φ y).im := by
        filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
        rw [edgeTurned_of_le hκ0 hy.le]
      rw [heq.mfderiv_eq]
      exact hφ.regular x hx ((edgeTurned_of_le hκ0 hlt.le).symm.trans h1)
    · exact hκ x hx (hle.trans (le_abs_self κ)) κ s hs hx h1
  · rintro ⟨a, b⟩
    obtain ⟨u, hu⟩ := hφ.transverse x hx (hval x hx ▸ h1) (a, 0)
    obtain ⟨w, hw⟩ := hφ.transverse x hx (hval x hx ▸ h1)
      ((0 : ℝ), b - mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) x u)
    have hu' := (mfderiv_pair_apply (hhd x) (hφi x) u).symm.trans hu
    have hw' := (mfderiv_pair_apply (hhd x) (hφi x) w).symm.trans hw
    have hu0 : mvfderiv (𝓡 3) P.height x u = a := congrArg Prod.fst hu'
    have hw0 : mvfderiv (𝓡 3) P.height x w = 0 := congrArg Prod.fst hw'
    have hw1 : mvfderiv (𝓡 3) (fun z => (φ z).im) x w = _ := congrArg Prod.snd hw'
    refine ⟨u + w, (mfderiv_pair_apply (hhd x) (hi x) _).trans (Prod.ext ?_ ?_)⟩
    · show mvfderiv (𝓡 3) P.height x (u + w) = a
      rw [map_add, hu0, hw0, add_zero]
    · show mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) x (u + w) = b
      rw [map_add, htan x hx w hw0, hw1, add_sub_cancel]
  · rintro ⟨a, c, b⟩
    have hsd := (P.contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    obtain ⟨u, hu⟩ := hφ.transverse_sutures x hx hσ (hval x hx ▸ h1) (a, c, 0)
    obtain ⟨w, hw⟩ := hφ.transverse_sutures x hx hσ (hval x hx ▸ h1)
      ((0 : ℝ), (0 : ℝ), b - mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) x u)
    have hu' := (mfderiv_pair_apply (hhd x) (hsd.prodMk_space (hφi x)) u).symm.trans hu
    have hw' := (mfderiv_pair_apply (hhd x) (hsd.prodMk_space (hφi x)) w).symm.trans hw
    have hu0 : mvfderiv (𝓡 3) P.height x u = a := congrArg Prod.fst hu'
    have hw0 : mvfderiv (𝓡 3) P.height x w = 0 := congrArg Prod.fst hw'
    have hu2 := (mfderiv_pair_apply hsd (hφi x) u).symm.trans (congrArg Prod.snd hu')
    have hw2 := (mfderiv_pair_apply hsd (hφi x) w).symm.trans (congrArg Prod.snd hw')
    have hu1 : mvfderiv (𝓡 3) P.sign x u = c := congrArg Prod.fst hu2
    have hw1 : mvfderiv (𝓡 3) P.sign x w = 0 := congrArg Prod.fst hw2
    have hw3 : mvfderiv (𝓡 3) (fun z => (φ z).im) x w = _ := congrArg Prod.snd hw2
    refine ⟨u + w, (mfderiv_pair_apply (hhd x) (hsd.prodMk_space (hi x)) _).trans (Prod.ext ?_
      ((mfderiv_pair_apply hsd (hi x) _).trans (Prod.ext ?_ ?_)))⟩
    · show mvfderiv (𝓡 3) P.height x (u + w) = a
      rw [map_add, hu0, hw0, add_zero]
    · show mvfderiv (𝓡 3) P.sign x (u + w) = c
      rw [map_add, hu1, hw1, add_zero]
    · show mvfderiv (𝓡 3) (fun z => (P.edgeTurned φ E κ s z).im) x (u + w) = b
      rw [map_add, htan x hx w hw0, hw3, add_sub_cancel]
  · rw [hval x (P.filled_subset hx).1]
    exact hφ.ne_one_of_filled x hx

end Sutured.Piece

end Canon

end
